use std::cell::RefCell;
use std::collections::BTreeSet;

use anyhow::{Result, bail, ensure};

use crate::ast::{Attributes, Block, Ident, Item, ItemArgs, Path, Statement, Value};
use crate::definition::{Definition, DefinitionUse, ExtraModule, LowerCtx, Lowered};
use crate::generator::GeneratorOutput;
use crate::generator::rust::DefinitionRustCtx;
use crate::mir::TypeMap;
use crate::mir::test::{Check, CheckKind, Test as Checks};
use crate::specializer::Registry;

const QUOTE: &str = "<quote>";

pub struct Test;

enum Kind {
	Equals(usize, usize),
	Roundtrips(usize),
	Rejects(usize, Option<String>, Option<usize>),
}

type Labeled = Vec<(Ident, Kind)>;

struct Data {
	path: Vec<Ident>,
	checks: Labeled,
}

fn substitute(value: &mut Value, vals: &[(Ident, Value)], used: &mut BTreeSet<Ident>) {
	if let Value::Item(item) = value
		&& item.args.is_empty()
		&& item.block.is_empty()
		&& let Some(name) = item.name.simple_name()
		&& let Some((_, bound)) = vals.iter().rev().find(|(n, _)| *n == name)
	{
		used.insert(name);
		*value = bound.clone();
		return;
	}
	match value {
		Value::List(items) | Value::Concat(items) => {
			for v in items {
				substitute(v, vals, used);
			}
		}
		Value::Record(fields) => {
			for (_, v) in fields {
				substitute(v, vals, used);
			}
		}
		Value::Binary(_, a, b) => {
			substitute(a, vals, used);
			substitute(b, vals, used);
		}
		Value::Item(Item { args, .. }) | Value::FunctionCall(_, args) => {
			for v in args.values_mut() {
				substitute(v, vals, used);
			}
		}
		_ => {}
	}
}

fn parse(block: Block) -> Result<(Vec<Value>, Labeled)> {
	let mut vals: Vec<(Ident, Value)> = Vec::new();
	let used = RefCell::new(BTreeSet::new());
	let mut operands: Vec<Value> = Vec::new();
	let mut checks: Labeled = Vec::new();
	for statement in block.statements {
		let (_attrs, item, items) = statement.pop_item()?;
		let statement = item.name.expect_simple_name()?;
		let mut operand = |i: usize, what: &str| -> Result<usize> {
			let mut v: Value = item.args.arg(i, what)?;
			substitute(&mut v, &vals, &mut used.borrow_mut());
			operands.push(v);
			Ok(operands.len() - 1)
		};
		if statement.as_str() == "val" {
			let name: Ident = item.args.arg(0, "val name")?;
			item.args.verify_unused()?;
			let [bound] = items.as_slice() else {
				bail!("a val is written `val(name) => value`");
			};
			let mut bound = bound.clone();
			substitute(&mut bound, &vals, &mut used.borrow_mut());
			ensure!(
				!vals.iter().any(|(n, _)| *n == name),
				"val {name:?} declared twice"
			);
			vals.push((name, bound));
			continue;
		}
		ensure!(items.is_empty(), "{statement:?} has no `=>`");
		let label: Ident = item.args.arg(0, "check name")?;
		let kind = match statement.as_str() {
			"equals" => Kind::Equals(operand(1, "first value")?, operand(2, "second value")?),
			"roundtrips" => Kind::Roundtrips(operand(1, "value")?),
			"rejects" => {
				let rejected = operand(1, "value")?;
				match item.args.positional().get(2) {
					None => Kind::Rejects(rejected, None, None),
					Some(Value::String { string, .. }) => {
						let _: Value = item.args.arg(2, "expected error")?;
						Kind::Rejects(rejected, Some(string.clone()), None)
					}
					Some(_) => Kind::Rejects(rejected, None, Some(operand(2, "expected error")?)),
				}
			}
			s => bail!(
				"unknown test statement {s:?}, a test holds `val`, `equals`, `roundtrips` and `rejects`"
			),
		};
		item.args.verify_unused()?;
		ensure!(
			checks.iter().all(|(l, _)| *l != label),
			"check {label:?} declared twice"
		);
		checks.push((label, kind));
	}
	if let Some((name, _)) = vals.iter().find(|(n, _)| !used.borrow().contains(n)) {
		bail!("val {name:?} is never used");
	}
	Ok((operands, checks))
}

fn declared(block: &Block, namespace: &[Ident], name: &Ident) -> usize {
	let named = |item: &Item, name: &Ident| {
		item.args
			.positional()
			.first()
			.and_then(Value::item)
			.is_some_and(|arg| arg.name.item == *name)
	};
	block
		.statements
		.iter()
		.filter_map(Statement::head)
		.map(|item| match (item.head_name(), namespace) {
			(Some("namespace" | "package"), [first, rest @ ..]) if named(item, first) => {
				declared(&item.block, rest, name)
			}
			(Some("test"), []) if named(item, name) => 1,
			_ => 0,
		})
		.sum()
}

fn quote_import() -> Statement {
	let import = Item::simple_builder("import").argsb(
		ItemArgs::builder()
			.arg(Value::new_string("specializer:generic".to_owned()))
			.arg(Value::Renamed(
				Path::new_simple(Ident::new("quote")),
				Ident::new(QUOTE),
			)),
	);
	Statement::simple(vec![import.build().into()])
}

fn deferred(name: &Ident, value: Value) -> Statement {
	let def = Item::simple_builder("def")
		.argsb(ItemArgs::builder().arg(Value::new_simple_item(name.clone())))
		.block(Block {
			statements: vec![Statement::simple(vec![Value::new_simple_item("deferred")])],
			..Default::default()
		});
	let quote = Item::simple_builder(QUOTE).argsb(ItemArgs::builder().named("value", value));
	Statement::simple(vec![def.build().into(), quote.build().into()])
}

fn tests(uses: &[&DefinitionUse], types: &TypeMap) -> Result<Vec<Checks>> {
	uses.iter()
		.map(|u| {
			let data: &Data = u.data()?;
			let operand = |i: usize| types.deferred(&u.paths[i]).cloned();
			let checks = data
				.checks
				.iter()
				.map(|(label, kind)| {
					Ok(Check {
						label: label.clone(),
						kind: match kind {
							Kind::Equals(a, b) => CheckKind::Equals(operand(*a)?, operand(*b)?),
							Kind::Roundtrips(e) => CheckKind::Roundtrips(operand(*e)?),
							Kind::Rejects(e, m, thrown) => CheckKind::Rejects(
								operand(*e)?,
								m.clone(),
								thrown.map(operand).transpose()?,
							),
						},
					})
				})
				.collect::<Result<_>>()?;
			Ok(Checks {
				path: data.path.clone(),
				checks,
			})
		})
		.collect()
}

impl Definition for Test {
	fn lower(
		&self,
		_attributes: Attributes,
		item: Item,
		chain: Vec<Value>,
		ctx: &LowerCtx,
	) -> Result<Lowered> {
		ensure!(chain.is_empty(), "a test is written `test(name) {{ ... }}`");
		let name: Ident = item.args.arg(0, "test name")?;
		item.args.verify_unused()?;
		ensure!(
			declared(ctx.root, ctx.namespace, &name) <= 1,
			"test {name:?} is declared twice"
		);
		let (operands, checks) = parse(item.block)?;
		ensure!(!checks.is_empty(), "a test holds at least one check");
		let mut statements = vec![quote_import()];
		let mut paths = Vec::new();
		for (i, operand) in operands.into_iter().enumerate() {
			let hidden = Ident::new(&format!("<test {} {i}>", name.as_str()));
			statements.push(deferred(&hidden, operand));
			paths.push(Path::new(
				ctx.namespace.iter().cloned().chain([hidden]).collect(),
			));
		}
		let mut path = ctx.namespace.to_vec();
		path.push(name);
		Ok(Lowered {
			statements,
			data: Box::new(Data { path, checks }),
			paths,
		})
	}

	fn check(
		&self,
		uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		types: &TypeMap,
		reg: &Registry,
	) -> Result<()> {
		for test in tests(uses, types)? {
			crate::mir::test::evaluate(types, reg, &test)?;
		}
		Ok(())
	}

	fn generate_rust(
		&self,
		uses: &[&DefinitionUse],
		ctx: &DefinitionRustCtx,
	) -> Result<Vec<ExtraModule>> {
		let tests = tests(uses, ctx.types())?;
		Ok(crate::generator::rust::test_module(ctx, &tests)?
			.into_iter()
			.collect())
	}

	fn generate_typescript(
		&self,
		uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		types: &TypeMap,
		reg: &Registry,
		output: &mut GeneratorOutput,
	) -> Result<()> {
		let tests = tests(uses, types)?;
		let file = std::path::PathBuf::from("tests.test.ts");
		ensure!(
			!output.contains_key(&file),
			"tests.test.ts is taken by a module, rename the type that generates it"
		);
		let tokens = crate::generator::typescript::test_file(types, reg, &tests)?;
		output.insert(file, crate::generator::render(&tokens)?);
		Ok(())
	}
}
