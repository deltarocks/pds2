use std::collections::{BTreeMap, HashMap, VecDeque};
use std::fmt;
use std::path::{Path as FsPath, PathBuf};

use anyhow::{Context as _, Result, anyhow, bail, ensure};

use crate::ast::{self, Block, Ident, Item, ItemArgs, Path, Value};
use crate::definition::DefinitionUse;
use crate::hir::{self, link};
use crate::specializer::Registry;

const LIBRARY: &str = "specializer:";
const CONST: &str = "<const>";

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ModuleSpec {
	File(String),
	Library(String),
}

impl fmt::Display for ModuleSpec {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			ModuleSpec::File(path) => f.write_str(path),
			ModuleSpec::Library(name) => write!(f, "{LIBRARY}{name}"),
		}
	}
}

impl ModuleSpec {
	pub fn stem(&self) -> &str {
		match self {
			ModuleSpec::File(path) => {
				let name = path.rsplit('/').next().unwrap_or(path);
				name.split_once('.').map_or(name, |(stem, _)| stem)
			}
			ModuleSpec::Library(name) => name,
		}
	}

	fn relative(&self, path: &str) -> Result<ModuleSpec> {
		let ModuleSpec::File(own) = self else {
			bail!("{self} can't refer to files, got {path:?}");
		};
		let mut dir: Vec<&str> = own.split('/').collect();
		dir.pop();
		Ok(ModuleSpec::File(normalize(dir, path)?))
	}

	pub fn import(&self, spec: &str) -> Result<ModuleSpec> {
		if let Some(name) = spec.strip_prefix(LIBRARY) {
			ensure!(!name.is_empty(), "import {spec:?} names no library");
			return Ok(ModuleSpec::Library(name.to_owned()));
		}
		ensure!(
			spec.starts_with("./") || spec.starts_with("../"),
			"import path {spec:?} should be relative, starting with \"./\" or \"../\", or name a library, starting with {LIBRARY:?}"
		);
		self.relative(spec)
	}

	fn include(&self, file: &str) -> Result<ModuleSpec> {
		ensure!(
			!file.starts_with('/'),
			"include path {file:?} should be relative"
		);
		self.relative(file)
	}
}

fn normalize<'a>(mut parts: Vec<&'a str>, path: &'a str) -> Result<String> {
	ensure!(
		!path.is_empty() && !path.ends_with('/'),
		"path {path:?} does not point to a file"
	);
	for segment in path.split('/') {
		match segment {
			"" | "." => {}
			".." if parts.last().is_none_or(|p| *p == "..") => parts.push(".."),
			".." => {
				parts.pop();
			}
			s => parts.push(s),
		}
	}
	ensure!(
		parts.last().is_some_and(|p| *p != ".."),
		"path {path:?} does not point to a file"
	);
	Ok(parts.join("/"))
}

pub trait SourceLoader {
	fn load(&self, path: &str) -> Result<String>;
	fn load_bytes(&self, path: &str) -> Result<Vec<u8>>;
}

pub struct FsLoader {
	base: PathBuf,
}

impl FsLoader {
	pub fn for_file(path: &FsPath) -> Result<(FsLoader, ModuleSpec)> {
		let name = path
			.file_name()
			.and_then(|n| n.to_str())
			.ok_or_else(|| anyhow!("{} is not a file name", path.display()))?;
		let base = path.parent().unwrap_or(FsPath::new("")).to_path_buf();
		Ok((FsLoader { base }, ModuleSpec::File(name.to_owned())))
	}
}

impl SourceLoader for FsLoader {
	fn load(&self, path: &str) -> Result<String> {
		let file = self.base.join(path);
		std::fs::read_to_string(&file).with_context(|| file.display().to_string())
	}
	fn load_bytes(&self, path: &str) -> Result<Vec<u8>> {
		let file = self.base.join(path);
		std::fs::read(&file).with_context(|| file.display().to_string())
	}
}

impl SourceLoader for BTreeMap<String, String> {
	fn load(&self, path: &str) -> Result<String> {
		self.get(path)
			.cloned()
			.ok_or_else(|| anyhow!("file {path:?} not found"))
	}
	fn load_bytes(&self, path: &str) -> Result<Vec<u8>> {
		Ok(self.load(path)?.into_bytes())
	}
}

pub struct NoFiles;

impl SourceLoader for NoFiles {
	fn load(&self, path: &str) -> Result<String> {
		bail!("{path:?} can't be read: files are only read when the schema is read from a file")
	}
	fn load_bytes(&self, path: &str) -> Result<Vec<u8>> {
		self.load(path).map(String::into_bytes)
	}
}

#[derive(Debug, Clone)]
pub struct ImportName {
	pub path: Path,
	pub local: Ident,
}

#[derive(Debug, Clone)]
pub struct ImportDecl {
	pub spec: ModuleSpec,
	pub names: Vec<ImportName>,
}

pub struct Source {
	pub spec: ModuleSpec,
	pub user: bool,
	pub block: Block,
	pub imports: Vec<ImportDecl>,
	pub definitions: Vec<DefinitionUse>,
}

fn head_named<'s>(statement: &'s ast::Statement, name: &str) -> Option<&'s Item> {
	statement
		.head()
		.filter(|item| item.head_name() == Some(name))
}

fn included_file(item: &Item) -> Result<String> {
	ensure!(item.block.statements.is_empty(), "include has no block");
	let file = match item.args.positional() {
		[Value::String { string, .. }] => string.clone(),
		_ => bail!("include takes one file name string"),
	};
	ensure!(
		item.args.named_values().next().is_none(),
		"include takes no named arguments"
	);
	Ok(file)
}

fn import_decl(item: &Item, from: &ModuleSpec) -> Result<ImportDecl> {
	ensure!(item.block.statements.is_empty(), "import has no block");
	ensure!(
		item.args.named_values().next().is_none(),
		"import takes no named arguments, write `path as name` to rename"
	);
	let [Value::String { string, .. }, names @ ..] = item.args.positional() else {
		bail!("import takes a module string, then the names it imports");
	};
	ensure!(
		!names.is_empty(),
		"import {string:?} names nothing to import"
	);
	let names: Vec<ImportName> = names
		.iter()
		.map(|v| {
			let (path, local) = match v {
				Value::Item(i)
					if i.args.positional_count() == 0
						&& i.args.named_values().next().is_none()
						&& i.block.statements.is_empty() =>
				{
					(i.name.clone(), i.name.item.clone())
				}
				Value::Renamed(path, local) => (path.clone(), local.clone()),
				v => bail!("import names items like `a`, `ns::a` or `ns::a as b`, got {v:?}"),
			};
			ensure!(
				!path.absolute,
				"import names {path:?} without `root::`, paths start at the root of {string:?}"
			);
			Ok(ImportName { path, local })
		})
		.collect::<Result<_>>()?;
	let spec = from.import(string)?;
	if spec == ModuleSpec::Library("generic".to_owned())
		&& names
			.iter()
			.any(|n| n.path.simple_name().is_some_and(|p| p.as_str() == "const"))
	{
		bail!(
			"constants are declared with `const(name) => value`, `const` of {spec} can't be imported"
		);
	}
	Ok(ImportDecl { spec, names })
}

struct Expander<'l> {
	loader: &'l dyn SourceLoader,
	reg: &'l Registry,
	stack: Vec<ModuleSpec>,
}

impl Expander<'_> {
	fn enter(&self, spec: &ModuleSpec) -> Result<()> {
		if self.stack.contains(spec) {
			let chain: Vec<String> = self
				.stack
				.iter()
				.chain([spec])
				.map(|s| s.to_string())
				.collect();
			bail!("include cycle: {}", chain.join(" -> "));
		}
		Ok(())
	}

	fn file(&mut self, spec: &ModuleSpec, imports: &mut Vec<ImportDecl>) -> Result<Block> {
		self.enter(spec)?;
		let ModuleSpec::File(path) = spec else {
			bail!("{spec} can't be included");
		};
		let text = self.loader.load(path)?;
		let mut block = ast::parse(&text).map_err(|e| anyhow!("{spec}: {e}"))?;
		self.stack.push(spec.clone());
		let expanded = self.block(&mut block, spec, imports);
		self.stack.pop();
		expanded.with_context(|| spec.to_string())?;
		Ok(block)
	}

	fn constant(
		&mut self,
		statement: ast::Statement,
		spec: &ModuleSpec,
		imports: &mut Vec<ImportDecl>,
	) -> Result<ast::Statement> {
		let mut items = statement.items.into_iter();
		let Some(Value::Item(head)) = items.next() else {
			unreachable!("a const statement starts with `const(...)`");
		};
		ensure!(head.block.statements.is_empty(), "const has no block");
		let name = match head.args.positional() {
			[name @ Value::Item(i)]
				if i.name.simple_name().is_some() && head.args.named_values().next().is_none() =>
			{
				name.clone()
			}
			_ => bail!("const takes one name: `const(name) => value`"),
		};
		let mut value = items
			.next()
			.ok_or_else(|| anyhow!("const needs a value: `const(name) => value`"))?;
		self.expression(&mut value, spec)?;
		if !imports
			.iter()
			.any(|i| i.names.iter().any(|n| n.local.as_str() == CONST))
		{
			imports.push(ImportDecl {
				spec: ModuleSpec::Library("generic".to_owned()),
				names: vec![ImportName {
					path: Path::new_simple(Ident::new("const")),
					local: Ident::new(CONST),
				}],
			});
		}
		let def = Item::simple_builder("def").argsb(ItemArgs::builder().arg(name));
		let reference =
			Item::simple_builder(CONST).argsb(ItemArgs::builder().named("value", value));
		Ok(ast::Statement {
			attributes: statement.attributes,
			items: [def.build().into(), reference.build().into()]
				.into_iter()
				.chain(items)
				.collect(),
		})
	}

	fn expression(&mut self, value: &mut Value, spec: &ModuleSpec) -> Result<()> {
		if let Value::Item(item) = value
			&& item
				.name
				.simple_name()
				.is_some_and(|n| n.as_str() == "include")
		{
			let parser: Option<String> = match item
				.args
				.named_values()
				.find(|(n, _)| n.as_str() == "parser")
			{
				None => None,
				Some((_, Value::String { string, .. })) => Some(string.clone()),
				Some((_, v)) => bail!("include parser is a name string like \"bytes\", got {v:?}"),
			};
			ensure!(
				item.args
					.named_values()
					.all(|(n, _)| n.as_str() == "parser"),
				"include takes a file and `parser:`"
			);
			ensure!(item.block.statements.is_empty(), "include has no block");
			let [Value::String { string: file, .. }] = item.args.positional() else {
				bail!("include takes one file name string");
			};
			let inner = spec.include(file)?;
			*value = match parser {
				None => self.included(&inner)?,
				Some(parser) => self.parsed(&inner, &parser)?,
			};
			return Ok(());
		}
		match value {
			Value::List(items) | Value::Concat(items) => {
				for v in items {
					self.expression(v, spec)?;
				}
			}
			Value::Record(fields) => {
				for (_, v) in fields {
					self.expression(v, spec)?;
				}
			}
			Value::Binary(_, a, b) => {
				self.expression(a, spec)?;
				self.expression(b, spec)?;
			}
			Value::Item(Item { args, .. }) | Value::FunctionCall(_, args) => {
				for v in args.values_mut() {
					self.expression(v, spec)?;
				}
			}
			_ => {}
		}
		Ok(())
	}

	fn parsed(&self, spec: &ModuleSpec, parser: &str) -> Result<Value> {
		let ModuleSpec::File(path) = spec else {
			bail!("{spec} can't be included");
		};
		let found = self.reg.parser(parser).ok_or_else(|| {
			let mut known: Vec<&str> = self.reg.parser_names().collect();
			known.sort_unstable();
			anyhow!(
				"no parser {parser:?} is registered (known: {})",
				known.join(", ")
			)
		})?;
		let data = self.loader.load_bytes(path)?;
		found
			.parse(&data)
			.with_context(|| format!("{spec} through parser {parser:?}"))
	}

	fn included(&mut self, spec: &ModuleSpec) -> Result<Value> {
		self.enter(spec)?;
		let ModuleSpec::File(path) = spec else {
			bail!("{spec} can't be included");
		};
		let text = self.loader.load(path)?;
		let mut value = ast::parse_expr(&text).map_err(|e| anyhow!("{spec}: {e}"))?;
		self.stack.push(spec.clone());
		let expanded = self.expression(&mut value, spec);
		self.stack.pop();
		expanded.with_context(|| spec.to_string())?;
		Ok(value)
	}

	fn block(
		&mut self,
		block: &mut Block,
		spec: &ModuleSpec,
		imports: &mut Vec<ImportDecl>,
	) -> Result<()> {
		for mut statement in std::mem::take(&mut block.statements) {
			if let Some(item) = head_named(&statement, "include") {
				ensure!(
					statement.attributes.is_empty() && statement.items.len() == 1,
					"include is a statement of its own"
				);
				let inner_spec = spec.include(&included_file(item)?)?;
				let inner = self
					.file(&inner_spec, imports)
					.with_context(|| format!("included from {spec}"))?;
				for (key, value) in inner.attributes {
					block.attributes.entry(key).or_insert(value);
				}
				block.statements.extend(inner.statements);
				continue;
			}
			if head_named(&statement, "const").is_some() {
				let constant = self.constant(statement, spec, imports)?;
				block.statements.push(constant);
				continue;
			}
			if let Some(item) = head_named(&statement, "import") {
				ensure!(
					statement.attributes.is_empty() && statement.items.len() == 1,
					"import is a statement of its own"
				);
				let mut decl = import_decl(item, spec)?;
				let target = decl.spec.clone();
				decl.names.retain(|n| {
					!imports.iter().filter(|i| i.spec == target).any(|i| {
						i.names
							.iter()
							.any(|m| m.local == n.local && m.path == n.path)
					})
				});
				if !decl.names.is_empty() {
					imports.push(decl);
				}
				continue;
			}
			for value in &mut statement.items {
				self.expression(value, spec)?;
				if let Value::Item(item) = value {
					self.block(&mut item.block, spec, imports)?;
				}
			}
			block.statements.push(statement);
		}
		Ok(())
	}
}

fn read(
	spec: &ModuleSpec,
	root: Option<Block>,
	loader: &dyn SourceLoader,
	reg: &Registry,
) -> Result<Source> {
	let mut imports = Vec::new();
	let mut expander = Expander {
		loader,
		reg,
		stack: Vec::new(),
	};
	let mut block = match (spec, root) {
		(_, Some(mut block)) => {
			expander.stack.push(spec.clone());
			expander
				.block(&mut block, spec, &mut imports)
				.with_context(|| spec.to_string())?;
			block
		}
		(ModuleSpec::File(_), None) => expander.file(spec, &mut imports)?,
		(ModuleSpec::Library(name), None) => {
			ensure!(
				reg.libraries().any(|l| l == name),
				"no specializer library {name:?} is registered"
			);
			let text = reg.prelude(name).unwrap_or("");
			let mut block = ast::parse(text).map_err(|e| anyhow!("{spec}: {e}"))?;
			expander.stack.push(spec.clone());
			expander
				.block(&mut block, spec, &mut imports)
				.with_context(|| spec.to_string())?;
			block
		}
	};
	block = crate::dedup::deduplicate(block).with_context(|| spec.to_string())?;
	expander.stack = vec![spec.clone()];
	let (block, definitions) = crate::definition::lower(block, reg, &mut |inner| {
		expander.block(inner, spec, &mut imports)
	})
	.context("lowering custom definitions")
	.with_context(|| spec.to_string())?;
	let constants = imports
		.iter()
		.any(|i| i.names.iter().any(|n| n.local.as_str() == CONST));
	ensure!(
		!constants || reg.libraries().any(|l| l == "generic"),
		"{spec}: `const(name) => value` needs the `generic` specializer library, which is not registered"
	);
	Ok(Source {
		spec: spec.clone(),
		user: matches!(spec, ModuleSpec::File(_)),
		block,
		imports,
		definitions,
	})
}

pub fn load_sources(
	root: &ModuleSpec,
	root_block: Option<Block>,
	loader: &dyn SourceLoader,
	reg: &Registry,
) -> Result<Vec<Source>> {
	let mut sources = vec![read(root, root_block, loader, reg)?];
	let mut index = HashMap::from([(root.clone(), 0usize)]);
	let mut pending: VecDeque<usize> = VecDeque::from([0]);
	while let Some(at) = pending.pop_front() {
		let wanted: Vec<ModuleSpec> = sources[at].imports.iter().map(|i| i.spec.clone()).collect();
		for spec in wanted {
			if index.contains_key(&spec) {
				continue;
			}
			let source = read(&spec, None, loader, reg)
				.with_context(|| format!("imported from {}", sources[at].spec))?;
			index.insert(spec, sources.len());
			pending.push_back(sources.len());
			sources.push(source);
		}
	}
	Ok(sources)
}

pub struct Program {
	pub sources: Vec<Source>,
	pub ns: hir::Namespace,
	pub definitions: Vec<DefinitionUse>,
}

pub fn parse_program(
	root: &ModuleSpec,
	root_block: Option<Block>,
	loader: &dyn SourceLoader,
	reg: &Registry,
) -> Result<Program> {
	let mut sources = load_sources(root, root_block, loader, reg)?;
	let mut modules = Vec::new();
	for at in 0..sources.len() {
		let definitions = std::mem::take(&mut sources[at].definitions);
		let source = &sources[at];
		let ns = hir::Namespace::from_ast(source.block.clone())
			.context("parsing AST to IR")
			.with_context(|| source.spec.to_string())?;
		let spec_index = |spec: &ModuleSpec| {
			sources
				.iter()
				.position(|s| &s.spec == spec)
				.expect("every import was loaded")
		};
		modules.push(link::Module {
			spec: source.spec.clone(),
			user: source.user,
			ns,
			imports: source
				.imports
				.iter()
				.map(|i| (spec_index(&i.spec), i.names.clone()))
				.collect(),
			definitions,
		});
	}
	let (mut ns, definitions, info) = link::link(modules, reg)?;
	hir::desugar(&mut ns, reg)?;
	info.prune(&mut ns)?;
	Ok(Program {
		sources,
		ns,
		definitions,
	})
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn specs_resolve_relative_to_their_file() {
		let root = ModuleSpec::File("dir/root.pds".to_owned());
		assert_eq!(
			root.import("./a.pds").unwrap(),
			ModuleSpec::File("dir/a.pds".to_owned())
		);
		assert_eq!(
			root.import("../../b.pds").unwrap(),
			ModuleSpec::File("../b.pds".to_owned())
		);
		assert_eq!(
			root.import("specializer:protodef").unwrap(),
			ModuleSpec::Library("protodef".to_owned())
		);
		assert!(root.import("a.pds").is_err());
		assert!(root.import("./").is_err());
		assert_eq!(
			root.include("sub/c.pds").unwrap(),
			ModuleSpec::File("dir/sub/c.pds".to_owned())
		);
		assert_eq!(ModuleSpec::File("x/nested.pds".to_owned()).stem(), "nested");
	}

	fn files(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
		entries
			.iter()
			.map(|(k, v)| (k.to_string(), v.to_string()))
			.collect()
	}

	fn load(entries: &[(&str, &str)]) -> Result<Vec<Source>> {
		let reg = Registry::default();
		load_sources(
			&ModuleSpec::File("root.pds".to_owned()),
			None,
			&files(entries),
			&reg,
		)
	}

	#[test]
	fn includes_splice_and_imports_are_collected() {
		let sources = load(&[
			(
				"root.pds",
				"@!doc \"outer\"\ninclude(\"sub/inner.pds\");\nimport(\"./a.pds\", x as y);\n",
			),
			(
				"sub/inner.pds",
				"@!doc \"inner\"\n@!protocol [5]\nimport(\"../a.pds\", z);\ndef(a) => u8;\n",
			),
			("a.pds", "def(x) => u8; def(z) => u8;"),
		])
		.unwrap();
		assert_eq!(sources.len(), 2);
		let root = &sources[0];
		let text = crate::ast::format(&root.block);
		assert!(text.contains("@!doc \"outer\""), "{text}");
		assert!(text.contains("@!protocol [5]"), "{text}");
		assert!(
			text.contains("def(a)") && !text.contains("import"),
			"{text}"
		);
		let specs: Vec<String> = root.imports.iter().map(|i| i.spec.to_string()).collect();
		assert_eq!(specs, ["a.pds", "a.pds"]);
		assert_eq!(root.imports[1].names[0].local.as_str(), "y");
	}

	#[test]
	fn renamed_imports_format_back() {
		let text = "import(\"./a.pds\", x, ns::y as z);\n";
		let formatted = crate::ast::format(&crate::ast::parse(text).unwrap());
		assert!(formatted.contains("ns::y as z"), "{formatted}");
		let again = crate::ast::format(&crate::ast::parse(&formatted).unwrap());
		assert_eq!(formatted, again);
	}

	#[test]
	fn diamonds_load_once_and_cycles_terminate() {
		let sources = load(&[
			(
				"root.pds",
				"import(\"./a.pds\", a); import(\"./b.pds\", b);",
			),
			("a.pds", "import(\"./c.pds\", c); def(a) => c;"),
			(
				"b.pds",
				"import(\"./c.pds\", c); import(\"./root.pds\", r); def(b) => c;",
			),
			("c.pds", "def(c) => u8;"),
		])
		.unwrap();
		let specs: Vec<String> = sources.iter().map(|s| s.spec.to_string()).collect();
		assert_eq!(specs, ["root.pds", "a.pds", "b.pds", "c.pds"]);
	}

	#[test]
	fn includes_reject_cycles_and_imports_bind_from_any_block() {
		let err = format!(
			"{:#}",
			load(&[
				("root.pds", "include(\"a.pds\");"),
				("a.pds", "include(\"root.pds\");"),
			])
			.err()
			.unwrap()
		);
		assert!(err.contains("include cycle"), "{err}");
		let sources = load(&[
			("root.pds", "package(p) { include(\"a.pds\"); };"),
			("a.pds", "import(\"./b.pds\", x);"),
			("b.pds", "def(x) => u8;"),
		])
		.unwrap();
		assert_eq!(sources[0].imports[0].spec.to_string(), "b.pds");
	}
}
