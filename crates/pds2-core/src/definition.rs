use std::any::Any;
use std::collections::BTreeMap;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::rust;

use crate::ast::{self, Attributes, Block, Ident, Item, ParseValue, Path, Statement, Value};
use crate::generator::rust::DefinitionRustCtx;
use crate::generator::typescript::TypescriptFiles;
use crate::mir;
use crate::specializer::Registry;

pub const BUILTIN_STATEMENTS: &[&str] = &[
	"namespace",
	"package",
	"include",
	"import",
	"const",
	"def",
	"def_native",
	"fn",
	"output",
];

const MAX_DEPTH: usize = 32;

pub struct LowerCtx<'a> {
	pub namespace: &'a [Ident],
	pub reg: &'a Registry,
	pub root: &'a Block,
	pub imports: &'a [(Ident, Ident)],
}

pub struct Lowered {
	pub statements: Vec<crate::ast::Statement>,
	pub data: Box<dyn Any>,
	pub paths: Vec<Path>,
}

pub struct DefinitionUse {
	pub definition: Ident,
	pub namespace: Vec<Ident>,
	pub data: Box<dyn Any>,
	pub paths: Vec<Path>,
}

impl DefinitionUse {
	pub fn data<T: 'static>(&self) -> Result<&T> {
		self.data
			.downcast_ref()
			.ok_or_else(|| anyhow!("`{}` carries data of another definition", self.definition))
	}
}

pub struct ExtraModule {
	pub namespace: Vec<Ident>,
	pub tokens: rust::Tokens,
	pub file: Option<ExtraFile>,
}

pub struct ExtraFile {
	pub name: String,
	pub declaration: rust::Tokens,
}

pub trait Definition {
	fn lower(
		&self,
		attributes: Attributes,
		item: Item,
		chain: Vec<Value>,
		ctx: &LowerCtx,
	) -> Result<Lowered>;
	fn check(
		&self,
		_uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		_types: &mir::TypeMap,
		_reg: &Registry,
	) -> Result<()> {
		Ok(())
	}
	fn generate_rust(
		&self,
		uses: &[&DefinitionUse],
		ctx: &DefinitionRustCtx,
	) -> Result<Vec<ExtraModule>>;
	fn import_library(
		&self,
		_uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		_types: &mir::TypeMap,
	) -> Result<Vec<Statement>> {
		Ok(Vec::new())
	}
	fn generate_typescript(
		&self,
		_uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		_types: &mir::TypeMap,
		_reg: &Registry,
		_files: &mut TypescriptFiles,
	) -> Result<()> {
		bail!("this definition has no TypeScript generator")
	}
}

pub type Expand<'e> = dyn FnMut(&mut Block) -> Result<()> + 'e;

pub fn lower(
	mut block: Block,
	reg: &Registry,
	imports: &[(Ident, Ident)],
	expand: &mut Expand,
) -> Result<(Block, Vec<DefinitionUse>)> {
	let mut uses = Vec::new();
	let root = match has_definitions(&block, reg) {
		true => block.clone(),
		false => Block::default(),
	};
	let mut cx = Lowering {
		reg,
		root: &root,
		imports,
		expand,
		uses: &mut uses,
	};
	cx.block(&mut block, &mut Vec::new(), 0)?;
	Ok((block, uses))
}

fn has_definitions(block: &Block, reg: &Registry) -> bool {
	block.statements.iter().any(|s| match s.head() {
		Some(item) => match item.head_name() {
			Some("namespace" | "package") => has_definitions(&item.block, reg),
			Some(name) => reg.definition(name).is_some(),
			None => false,
		},
		None => false,
	})
}

struct Lowering<'l, 'e> {
	reg: &'l Registry,
	root: &'l Block,
	imports: &'l [(Ident, Ident)],
	expand: &'l mut Expand<'e>,
	uses: &'l mut Vec<DefinitionUse>,
}

impl Lowering<'_, '_> {
	fn block(&mut self, block: &mut Block, namespace: &mut Vec<Ident>, depth: usize) -> Result<()> {
		ensure!(depth <= MAX_DEPTH, "definition expansion too deep");
		for mut statement in std::mem::take(&mut block.statements) {
			let Some(head) = statement.head().and_then(Item::head_name).map(Ident::new) else {
				block.statements.push(statement);
				continue;
			};
			match head.as_str() {
				kind @ ("namespace" | "package") => {
					if let Some(Value::Item(item)) = statement.items.first_mut() {
						let name = item.args.positional().first().cloned().map(Ident::parse);
						if let Some(Ok(name)) = name {
							namespace.push(name.clone());
							let lowered = self.block(&mut item.block, namespace, depth);
							namespace.pop();
							lowered.with_context(|| format!("{kind} {name:?}"))?;
						}
					}
					block.statements.push(statement);
				}
				name if BUILTIN_STATEMENTS.contains(&name) => block.statements.push(statement),
				name => {
					let reg = self.reg;
					let Some(definition) = reg.definition(name) else {
						let mut known: Vec<&str> = reg.definition_names().collect();
						known.sort_unstable();
						let known = if known.is_empty() {
							"none".to_owned()
						} else {
							known.join(", ")
						};
						bail!(
							"unknown top level statement `{name}` (registered definitions: {known})"
						);
					};
					let (attributes, item, chain) = statement.pop_item()?;
					let label = match item.args.positional().first().and_then(Value::item) {
						Some(arg) => format!("{name}({})", arg.name.item),
						None => name.to_owned(),
					};
					let lowered = definition
						.lower(
							attributes,
							item,
							chain,
							&LowerCtx {
								namespace,
								reg,
								root: self.root,
								imports: self.imports,
							},
						)
						.with_context(|| format!("in `{label}`"))?;
					self.uses.push(DefinitionUse {
						definition: head.clone(),
						namespace: namespace.clone(),
						data: lowered.data,
						paths: lowered.paths,
					});
					let mut inner = Block {
						statements: lowered.statements,
						..Default::default()
					};
					(self.expand)(&mut inner)
						.and_then(|()| self.block(&mut inner, namespace, depth + 1))
						.with_context(|| format!("expanding `{label}`"))?;
					block.statements.extend(inner.statements);
				}
			}
		}
		Ok(())
	}
}

pub fn group(uses: &[DefinitionUse]) -> BTreeMap<&str, Vec<&DefinitionUse>> {
	let mut out: BTreeMap<&str, Vec<&DefinitionUse>> = BTreeMap::new();
	for u in uses {
		out.entry(u.definition.as_str()).or_default().push(u);
	}
	out
}

pub fn check(types: &mir::TypeMap, uses: &[DefinitionUse], reg: &Registry) -> Result<()> {
	for (name, group) in group(uses) {
		reg.definition(name)
			.ok_or_else(|| anyhow!("definition {name:?} is not registered"))?
			.check(&group, uses, types, reg)?;
	}
	Ok(())
}

/// the schema text declaring what `uses` define as natives of the code generated
/// for them, for other schemas to import
pub fn import_library(types: &mir::TypeMap, uses: &[DefinitionUse], reg: &Registry) -> Result<String> {
	let mut statements = Vec::new();
	for (name, group) in group(uses) {
		statements.extend(
			reg.definition(name)
				.ok_or_else(|| anyhow!("definition {name:?} is not registered"))?
				.import_library(&group, uses, types)
				.with_context(|| format!("declaring `{name}` definitions"))?,
		);
	}
	if statements.is_empty() {
		return Ok(String::new());
	}
	Ok(ast::format(&Block {
		attributes: Default::default(),
		statements,
		root: true,
	}))
}

pub fn generate_typescript(
	types: &mir::TypeMap,
	uses: &[DefinitionUse],
	reg: &Registry,
	files: &mut TypescriptFiles,
) -> Result<()> {
	for (name, group) in group(uses) {
		reg.definition(name)
			.ok_or_else(|| anyhow!("definition {name:?} is not registered"))?
			.generate_typescript(&group, uses, types, reg, files)
			.with_context(|| format!("generating `{name}` definitions"))?;
	}
	Ok(())
}

#[cfg(test)]
mod tests {
	use anyhow::Result;
	use genco::prelude::*;

	use super::{Definition, DefinitionUse, ExtraModule, LowerCtx, Lowered};
	use crate::ast::{self, Attributes, Ident, Item, Value};
	use crate::generator::rust::DefinitionRustCtx;
	use crate::specializer::Registry;
	use crate::{hir, mir};

	struct Pair;
	impl Definition for Pair {
		fn lower(
			&self,
			_attributes: Attributes,
			item: Item,
			chain: Vec<Value>,
			_ctx: &LowerCtx,
		) -> Result<Lowered> {
			let name: Ident = item.args.arg(0, "name")?;
			item.args.verify_unused()?;
			let mut statements = Vec::new();
			for suffix in ["a", "b"] {
				let def = Item::simple_builder("def")
					.argsb(
						ast::ItemArgs::builder()
							.arg(Value::new_simple_item(format!("{name}_{suffix}").as_str())),
					)
					.block(ast::Block {
						statements: vec![ast::Statement::simple(vec![Value::new_simple_item(
							"export",
						)])],
						..Default::default()
					})
					.build();
				statements.push(ast::Statement::simple(
					std::iter::once(Value::Item(def))
						.chain(chain.iter().cloned())
						.collect(),
				));
			}
			Ok(Lowered {
				statements,
				data: Box::new(name),
				paths: Vec::new(),
			})
		}
		fn generate_rust(
			&self,
			uses: &[&DefinitionUse],
			_ctx: &DefinitionRustCtx,
		) -> Result<Vec<ExtraModule>> {
			uses.iter()
				.map(|u| {
					let name: &Ident = u.data()?;
					Ok(ExtraModule {
						namespace: u.namespace.clone(),
						tokens: quote!(pub const $(name.as_str().to_uppercase()): u8 = 1;),
						file: None,
					})
				})
				.collect()
		}
	}

	struct Nest;
	impl Definition for Nest {
		fn lower(
			&self,
			_: Attributes,
			item: Item,
			chain: Vec<Value>,
			_: &LowerCtx,
		) -> Result<Lowered> {
			Ok(Lowered {
				statements: vec![ast::Statement::simple(
					std::iter::once(Value::Item(item)).chain(chain).collect(),
				)],
				data: Box::new(()),
				paths: Vec::new(),
			})
		}
		fn generate_rust(
			&self,
			_: &[&DefinitionUse],
			_: &DefinitionRustCtx,
		) -> Result<Vec<ExtraModule>> {
			Ok(vec![])
		}
	}

	const NATIVES: &str = "@scalar u8 def_native(u8);";

	fn registry() -> Registry {
		let mut reg = Registry::default();
		reg.register_definition("pair", Pair);
		reg
	}

	#[test]
	fn lowers_inside_namespace() {
		let reg = registry();
		let block = ast::parse(&format!("{NATIVES} namespace(ns) {{ pair(x) => u8; }};")).unwrap();
		let (lowered, uses) = super::lower(block, &reg, &[], &mut |_| Ok(())).unwrap();
		assert_eq!(uses.len(), 1);
		assert_eq!(uses[0].namespace, vec![Ident::new("ns")]);
		assert_eq!(uses[0].data::<Ident>().unwrap(), &Ident::new("x"));
		let types = mir::from_hir(&hir::parse_ast(lowered, &reg).unwrap(), &reg).unwrap();
		let names: Vec<String> = types.0.values().map(|d| format!("{:?}", d.name)).collect();
		assert!(names.contains(&"root::ns::x_a".to_owned()), "{names:?}");
		assert!(names.contains(&"root::ns::x_b".to_owned()), "{names:?}");
	}

	#[test]
	fn parse_ast_accepts_definitions() {
		let reg = registry();
		let block = ast::parse(&format!("{NATIVES} pair(y) => u8;")).unwrap();
		hir::parse_ast(block, &reg).unwrap();
	}

	#[test]
	fn unknown_statement() {
		let reg = registry();
		let block = ast::parse("bogus(x);").unwrap();
		let err = format!(
			"{:#}",
			super::lower(block, &reg, &[], &mut |_| Ok(())).err().unwrap()
		);
		insta::assert_snapshot!(err);
	}

	#[test]
	#[should_panic(expected = "shadow")]
	fn builtin_name_is_reserved() {
		Registry::default().register_definition("def", Pair);
	}

	#[test]
	fn expansion_depth_is_capped() {
		let mut reg = Registry::default();
		reg.register_definition("nest", Nest);
		let block = ast::parse("nest(x);").unwrap();
		let err = format!(
			"{:#}",
			super::lower(block, &reg, &[], &mut |_| Ok(())).err().unwrap()
		);
		insta::assert_snapshot!(err);
	}

	#[test]
	fn extra_module_lands_in_namespace_mod() {
		let reg = registry();
		let block = ast::parse(&format!("{NATIVES} namespace(ns) {{ pair(x) => u8; }};")).unwrap();
		let (lowered, uses) = super::lower(block, &reg, &[], &mut |_| Ok(())).unwrap();
		let types = mir::from_hir(&hir::parse_ast(lowered, &reg).unwrap(), &reg).unwrap();
		let mut out = Default::default();
		crate::generator::rust::generate(&types, &mut out, &reg, None, &uses).unwrap();
		insta::assert_snapshot!(out[&std::path::PathBuf::from("ns/mod.rs")]);
	}

	#[test]
	fn extra_module_needs_types_in_namespace() {
		let reg = registry();
		let block = ast::parse(&format!("{NATIVES} pair(x) => u8;")).unwrap();
		let (lowered, mut uses) = super::lower(block, &reg, &[], &mut |_| Ok(())).unwrap();
		uses[0].namespace = vec![Ident::new("missing")];
		let types = mir::from_hir(&hir::parse_ast(lowered, &reg).unwrap(), &reg).unwrap();
		let mut out = Default::default();
		let err = format!(
			"{:#}",
			crate::generator::rust::generate(&types, &mut out, &reg, None, &uses)
				.err()
				.unwrap()
		);
		insta::assert_snapshot!(err);
	}
}
