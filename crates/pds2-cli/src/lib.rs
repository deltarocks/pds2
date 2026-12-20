use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use anyhow::{Result, anyhow, bail};
use clap::{Args, Subcommand};
use pds2_core::generator::GeneratorTypes;
use pds2_core::generator::rust;
use pds2_core::generator::split::Split;
use pds2_core::module::{FsLoader, ModuleSpec, NoFiles, SourceLoader, parse_program};
use pds2_core::specializer::Registry;
use pds2_core::specializer::expr::{Elaborator, source};
use pds2_core::{ast, mir};

pub use clap;

#[derive(Debug, Args)]
pub struct CompileArgs {
	/// .pds source code
	pub from: PathBuf,
	/// Print AST
	#[arg(long, global = true)]
	pub print_ast: bool,
	/// Print generated HIR
	#[arg(long, global = true)]
	pub print_hir: bool,
	/// Print generated MIR
	#[arg(long, global = true)]
	pub print_mir: bool,

	/// Where to write generated files to
	#[arg(long, global = true)]
	pub to: Option<PathBuf>,

	/// Compile and generate, but write nothing
	#[arg(long, global = true)]
	pub check: bool,

	#[command(subcommand)]
	pub codegen: Codegen,
}

#[derive(Debug, Subcommand)]
pub enum Codegen {
	/// Rust modules
	Rust(RustArgs),
	/// TypeScript modules
	Typescript,
	/// Lean model with the proofs of its virtual fields
	Lean,
	/// The definitions of the schema as natives of the code generated for it, in `import.pds`
	ImportLibrary,
}

#[derive(Debug, Args)]
pub struct RustArgs {

	/// Write a crate per top-level namespace (NAME-<namespace>), NAME-root for the rest and an
	/// umbrella crate NAME re-exporting them all. They link each other as workspace
	/// dependencies and take edition and license from [workspace.package], so the workspace has to
	/// declare every one of them and those keys. Crates already in the output directory keep their
	/// version, new ones start at 0.1.0; descriptions come from the `@!doc` of each namespace and
	/// of the root
	#[arg(long, value_name = "NAME")]
	pub crates: Option<String>,

	/// Rust items put at the top of every generated crate root, it has to provide `pds` and `pds_native`
	#[arg(long, value_name = "FILE", requires = "crates")]
	pub crate_prelude: Option<PathBuf>,

	/// Workspace dependency of every generated crate
	#[arg(long = "crate-dependency", value_name = "NAME", requires = "crates")]
	pub crate_dependencies: Vec<String>,

	/// Write package PACKAGE as a module of an existing crate instead of a crate of its own, rooted
	/// at PATH when it is a .rs file and at PATH/mod.rs otherwise. It reaches the other packages
	/// through the umbrella crate, `crate::` is the crate PATH belongs to, and no other package may
	/// use its types
	#[arg(long = "module", value_name = "PACKAGE=PATH", requires = "crates")]
	pub modules: Vec<String>,
}

#[derive(Debug, Args)]
pub struct FormatArgs {
	pub from: PathBuf,
}

#[derive(Debug, Subcommand)]
pub enum CoreCommand {
	/// Compile .pds definition to code
	Compile(CompileArgs),
	/// Reformat .pds definition code
	Format(FormatArgs),
}

impl CoreCommand {
	pub fn run(self, reg: &Registry) -> Result<()> {
		match self {
			CoreCommand::Compile(args) => compile(args, reg),
			CoreCommand::Format(args) => format(args),
		}
	}
}

pub fn compile(args: CompileArgs, reg: &Registry) -> Result<()> {
	let CompileArgs {
		from,
		print_ast,
		print_hir,
		print_mir,
		to,
		check,
		codegen,
	} = args;
	let (loader, root) = FsLoader::for_file(&from)?;
	let parsed = root_block(&loader, &root)?;
	let split = match &codegen {
		Codegen::Rust(RustArgs {
			crates: Some(name),
			crate_prelude,
			crate_dependencies,
			modules,
			..
		}) => Some(Split {
			name: name.clone(),
			root_doc: None,
			namespace_docs: BTreeMap::new(),
			versions: to.as_deref().map(existing_versions).unwrap_or_default(),
			prelude: match crate_prelude {
				Some(file) => {
					std::fs::read_to_string(file).map_err(|e| anyhow!("{}: {e}", file.display()))?
				}
				None => String::new(),
			},
			dependencies: crate_dependencies.clone(),
			packages: Default::default(),
			modules: modules
				.iter()
				.map(|m| {
					let (package, path) = m
						.split_once('=')
						.ok_or_else(|| anyhow!("--module {m:?} should be PACKAGE=PATH"))?;
					Ok((package.to_owned(), std::path::absolute(path)?))
				})
				.collect::<Result<_>>()?,
		}),
		_ => None,
	};
	if print_ast {
		dbg!(&parsed);
	}

	let program = parse_program(&root, Some(parsed), &loader, reg)?;
	let user: Vec<&ast::Block> = program
		.sources
		.iter()
		.filter(|s| s.user)
		.map(|s| &s.block)
		.collect();
	let split = split.map(|mut split| {
		split.root_doc = user.iter().find_map(|b| doc(&b.attributes));
		split.namespace_docs = BTreeMap::new();
		for block in user.iter().rev() {
			split.namespace_docs.extend(namespace_docs(block));
		}
		split.packages = user.iter().flat_map(|b| packages(b)).collect();
		split
	});
	let (hir, definitions) = (program.ns, program.definitions);

	if print_hir {
		dbg!(&hir);
	}

	let mir = mir::from_hir(&hir, reg)?;
	pds2_core::definition::check(&mir, &definitions, reg)?;

	if print_mir {
		dbg!(&mir);
	}

	let mut out = Default::default();
	match &codegen {
		Codegen::Rust(_) => rust::generate(&mir, &mut out, reg, split.as_ref(), &definitions)?,
		Codegen::Lean => pds2_core::generator::lean::generate(&mir, &mut out, reg)?,
		Codegen::ImportLibrary => {
			out.insert(
				"import.pds".into(),
				pds2_core::definition::import_library(&mir, &definitions, reg)?,
			);
		}
		Codegen::Typescript => {
			GeneratorTypes::Typescript.generator()(&mir, &mut out, reg)?;
			pds2_core::definition::generate_typescript(&mir, &definitions, reg, &mut out)?;
		}
	}

	if check {
		return Ok(());
	}
	if let Some(to) = &to {
		std::fs::create_dir_all(to)?;
	}
	for (_file, value) in out {
		let mut file = to.clone();
		if let Some(file) = &mut file {
			file.push(&_file);
			if let Some(parent) = file.parent() {
				std::fs::create_dir_all(parent)?;
			}
		}
		let out = value; /*dprint_core::formatting::format(
		|| value,
		PrintOptions {
		max_width: 100,
		indent_width: 4,
		use_tabs: true,
		new_line_text: "\n",
		},
		);*/
		let header = match _file.extension().and_then(|e| e.to_str()) {
			Some("toml") => "# This file is automatically generated from PDS descriptor\n",
			Some("lean") => "-- This file is automatically generated from PDS descriptor\n",
			Some("rs") => {
				"// This file is automatically generated from PDS descriptor\n#![cfg_attr(rustfmt, rustfmt::skip)]\n"
			}
			Some("ts" | "js") => {
				"// This file is automatically generated from PDS descriptor\n// deno-fmt-ignore-file\n// deno-lint-ignore-file\n"
			}
			_ => "// This file is automatically generated from PDS descriptor\n",
		};
		let out = format!("{header}{out}");

		if let Some(file) = file {
			std::fs::write(&file, out)?;
		} else {
			println!("{out}");
		}
	}
	Ok(())
}

fn doc(attributes: &ast::Attributes) -> Option<String> {
	attributes
		.get(&ast::Ident::new("doc"))?
		.iter()
		.find_map(|v| match v {
			ast::Value::String { string, .. } => Some(string.clone()),
			_ => None,
		})
}

fn existing_versions(dir: &Path) -> BTreeMap<String, String> {
	let field = |line: &str, key: &str| {
		let value = line
			.strip_prefix(key)?
			.trim_start()
			.strip_prefix('=')?
			.trim();
		Some(value.strip_prefix('"')?.strip_suffix('"')?.to_owned())
	};
	let Ok(entries) = std::fs::read_dir(dir) else {
		return BTreeMap::new();
	};
	entries
		.flatten()
		.filter_map(|entry| {
			let text = std::fs::read_to_string(entry.path().join("Cargo.toml")).ok()?;
			let package = text
				.lines()
				.skip_while(|l| l.trim() != "[package]")
				.skip(1)
				.take_while(|l| !l.trim_start().starts_with('['));
			let (mut name, mut version) = (None, None);
			for line in package {
				name = name.or_else(|| field(line, "name"));
				version = version.or_else(|| field(line, "version"));
			}
			Some((name?, version?))
		})
		.collect()
}

fn packages(block: &ast::Block) -> std::collections::BTreeSet<String> {
	block
		.statements
		.iter()
		.filter_map(|stmt| {
			let head = stmt.head()?;
			if head.head_name() != Some("package") {
				return None;
			}
			let ast::Value::Item(name) = head.args.positional().first()? else {
				return None;
			};
			Some(name.name.item.as_str().to_owned())
		})
		.collect()
}

fn namespace_docs(block: &ast::Block) -> BTreeMap<String, String> {
	block
		.statements
		.iter()
		.filter_map(|stmt| {
			let ast::Value::Item(head) = stmt.items.first()? else {
				return None;
			};
			if !matches!(head.name.item.as_str(), "namespace" | "package") {
				return None;
			}
			let ast::Value::Item(name) = head.args.positional().first()? else {
				return None;
			};
			Some((
				name.name.item.as_str().to_owned(),
				doc(&head.block.attributes)?,
			))
		})
		.collect()
}

const VALUE_DEF: &str = "__pds2_value";

fn root_block(loader: &FsLoader, root: &ModuleSpec) -> Result<ast::Block> {
	let ModuleSpec::File(path) = root else {
		bail!("{root} is not a file");
	};
	ast::parse(&loader.load(path)?).map_err(|e| anyhow!("{root}: {e}"))
}

#[derive(Clone, Copy)]
pub enum Schema<'a> {
	File(&'a Path),
	Text(&'a str),
}

fn parse_type_call(ty: &str, arg: ast::Value) -> Result<ast::Value> {
	let parsed = ast::parse_expr(ty).map_err(|e| anyhow!("parsing the type {ty:?}: {e}"))?;
	let ast::Value::Item(mut item) = parsed else {
		bail!("{ty:?} is not a type path");
	};
	if !item.args.is_empty() || !item.block.is_empty() {
		bail!("{ty:?} is not a plain type path");
	}
	item.args = ast::ItemArgs::builder().arg(arg).build();
	Ok(ast::Value::Item(item))
}

fn compile_value(
	schema: Schema,
	value: ast::Value,
	reg: &Registry,
) -> Result<(mir::TypeMap, mir::Expr)> {
	let (loader, root, mut parsed): (Box<dyn SourceLoader>, _, _) = match schema {
		Schema::File(path) => {
			let (loader, root) = FsLoader::for_file(path)?;
			let parsed = root_block(&loader, &root)?;
			(Box::new(loader), root, parsed)
		}
		Schema::Text(text) => (
			Box::new(NoFiles),
			ModuleSpec::File("schema.pds".to_owned()),
			ast::parse(text).map_err(|e| anyhow!("parsing the schema: {e}"))?,
		),
	};
	parsed.statements.push(ast::Statement::simple(vec![
		ast::Item::simple_builder("import")
			.argsb(
				ast::ItemArgs::builder()
					.arg(ast::Value::String {
						string: "specializer:bytes".to_owned(),
						is_block: false,
					})
					.arg(ast::Value::Renamed(
						ast::Path::new_simple(ast::Ident::new("deserialized")),
						ast::Ident::new("__pds2_deserialized"),
					)),
			)
			.build()
			.into(),
	]));
	parsed.statements.push(ast::Statement::simple(vec![
		ast::Item::simple_builder("const")
			.argsb(ast::ItemArgs::builder().arg(ast::Value::new_simple_item(VALUE_DEF)))
			.build()
			.into(),
		value,
	]));
	let types = mir::from_hir(
		&parse_program(&root, Some(parsed), loader.as_ref(), reg)?.ns,
		reg,
	)?;
	let value = types
		.0
		.values()
		.find(|d| d.name.readable_name() == VALUE_DEF)
		.and_then(|d| match &d.kind {
			mir::TypeKind::Native(n) => n.ref_args.iter().find(|(n, _)| n.as_str() == "value"),
			mir::TypeKind::Alias(_) => None,
		})
		.map(|(_, e)| e.clone())
		.ok_or_else(|| anyhow!("the value was not compiled"))?;
	Ok((types, value))
}

pub fn encode(schema: Schema, ty: Option<&str>, value: &str, reg: &Registry) -> Result<Vec<u8>> {
	let parsed = ast::parse_expr(value).map_err(|e| anyhow!("parsing the value: {e}"))?;
	let value = match ty {
		Some(ty) => parse_type_call(ty, parsed)?,
		None if matches!(&parsed, ast::Value::Item(i) if !i.args.is_empty()) => parsed,
		None => bail!("the value has no type, write it as `root::Type(...)` or pass --type"),
	};
	let (types, value) = compile_value(schema, value, reg)?;
	let elab = Elaborator::new(&types, reg);
	let serialized = mir::Callee {
		library: Some(ast::Ident::new("bytes")),
		name: ast::Ident::new("serialized"),
	};
	match elab.elaborate(mir::Expr::Call(serialized, vec![value]))? {
		mir::Expr::Const(mir::Value::Bytes(bytes)) => Ok(bytes),
		e => bail!("serialized(...) gave {e:?}, not bytes"),
	}
}

pub fn decode(schema: Schema, ty: &str, bytes: &[u8], reg: &Registry) -> Result<String> {
	let deserialized = ast::Item::simple_builder("__pds2_deserialized")
		.argsb(ast::ItemArgs::builder().arg(ast::Value::Bytes(bytes.to_vec())))
		.build()
		.into();
	let (types, value) = compile_value(schema, parse_type_call(ty, deserialized)?, reg)?;
	let elab = Elaborator::new(&types, reg);
	Ok(format!(
		"{}\n",
		ast::format_call(ty, &source(&elab.literal(&value)?)?)
	))
}

pub fn format(args: FormatArgs) -> Result<()> {
	let data = std::fs::read_to_string(args.from)?;
	let parsed = ast::parse(&data)?;
	print!("{}", ast::format(&parsed));
	Ok(())
}

pub fn main(run: impl FnOnce() -> Result<()>) {
	tracing_subscriber::fmt()
		.without_time()
		.with_writer(io::stderr)
		.init();
	if let Err(err) = run() {
		let mut chain = err.chain().rev();
		eprintln!("ERROR {}", chain.next().expect("an error has a cause"));
		for ele in chain {
			eprintln!("   at {ele}");
		}
		std::process::exit(1);
	}
}
