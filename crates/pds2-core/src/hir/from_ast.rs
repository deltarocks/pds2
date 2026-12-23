use std::collections::BTreeMap;

use crate::{
	ast::{
		Attributes, BaseFieldRef, Block, FieldRef, FieldRefSegment, Ident, Item, ItemArgs,
		ParseValue, Path, Statement, Value,
	},
	hir::{
		BodyDecl, BodyField, BodyItemDecl, Expr, Function, NamespaceItem, NativeType, Pattern,
		Reference, ReferenceKind, Value as HirValue,
	},
	specializer::{Registry, expr::CONCAT},
};

use super::{IdGenerator, Namespace, Type, TypeKind};
use anyhow::{Context, Result, anyhow, bail, ensure};

fn repr_name(item: &Item) -> Result<Ident> {
	match item.args.positional() {
		[Value::Item(name)]
			if !name.name.absolute
				&& name.name.path.len() == 1
				&& name.args.is_empty()
				&& name.block.statements.is_empty() =>
		{
			Ok(Ident::new(&format!(
				"{}::{}",
				name.name.path[0].as_str(),
				name.name.item.as_str()
			)))
		}
		_ => bail!("a representation is named with its language: `repr(rust::default)`"),
	}
}

fn library_attr(attrs: &Attributes, name: &str) -> Result<(Option<Ident>, Option<Ident>)> {
	let Some(values) = attrs.get(&Ident::new(name)) else {
		return Ok((None, None));
	};
	let [value] = values.as_slice() else {
		bail!("only one @{name} is allowed");
	};
	match value {
		Value::Item(item)
			if !item.name.absolute
				&& item.name.path.len() == 1
				&& item.args.is_empty()
				&& item.block.statements.is_empty() =>
		{
			Ok((
				Some(item.name.path[0].clone()),
				Some(item.name.item.clone()),
			))
		}
		value => {
			let ident = Ident::parse(value.clone()).with_context(|| format!("@{name}"))?;
			Ok((None, Some(ident)))
		}
	}
}

fn parse_specializer_body(block: &Block) -> Result<Vec<BodyField>> {
	let mut out = Vec::new();
	for stmt in &block.statements {
		let (_attrs, item, mut items) = stmt.clone().pop_item()?;
		let kind = item.name.expect_simple_name()?;
		let name: Option<Ident> = item.args.arg(0, "body field name")?;
		let mut args = BTreeMap::new();
		for n in item.args.named_names().cloned().collect::<Vec<_>>() {
			ensure!(
				!n.is_type_arg(),
				"body item {kind:?} takes its type as `=> type`, not as argument {n:?}"
			);
			let value: Value = item.args.named(n.clone())?;
			args.insert(
				n.clone(),
				arg_value(value).with_context(|| format!("body item {kind:?} argument {n:?}"))?,
			);
		}
		item.args.verify_unused()?;
		ensure!(
			item.block.is_empty(),
			"body item {kind:?} can't have a block"
		);
		let ty = if items.is_empty() {
			None
		} else {
			let type_item = items
				.remove(0)
				.into_item()
				.ok_or_else(|| anyhow!("body field type should be item"))?;
			Some(TypeKind::from_ast(type_item, items)?)
		};
		out.push(BodyField {
			kind,
			name,
			args,
			ty,
		});
	}
	Ok(out)
}

fn const_value(value: Value) -> Result<HirValue> {
	Ok(match value {
		Value::Int(i) => HirValue::Number(i),
		Value::Float(f) => HirValue::Float(f),
		Value::Bytes(b) => HirValue::Bytes(b),
		Value::Bits(b) => HirValue::Bits(b),
		Value::Nibbles(n) => HirValue::Nibbles(n),
		Value::HexBytes(b) => HirValue::Bytes(b),
		Value::String { string, .. } => HirValue::String(string),
		Value::Item(item) => match item.simple_name().as_ref().map(Ident::as_str) {
			Some("true") => HirValue::Bool(true),
			Some("false") => HirValue::Bool(false),
			_ => bail!("expected a constant, got {item:?}"),
		},
		Value::Concat(items) => {
			let items = items
				.into_iter()
				.map(const_value)
				.collect::<Result<Vec<_>>>()?;
			HirValue::concat(&items).ok_or_else(|| anyhow!("`..` joins strings, got {items:?}"))?
		}
		other => bail!("expected a constant, got {other:?}"),
	})
}

fn has_pattern_syntax(v: &Value) -> bool {
	match v {
		Value::Bind(_) | Value::At(..) | Value::PartialRecord(_) => true,
		Value::Record(fields) => fields.iter().any(|(_, v)| has_pattern_syntax(v)),
		Value::Item(item) => {
			item.block.is_empty()
				&& item.args.is_empty()
				&& item.simple_name().as_ref().map(Ident::as_str) == Some("_")
		}
		_ => false,
	}
}

fn parse_pattern(value: Value) -> Result<Pattern> {
	let pat = parse_pattern_inner(value)?;
	let mut seen = std::collections::BTreeSet::new();
	for b in pat.bindings() {
		ensure!(seen.insert(b.clone()), "duplicate pattern binding `${b}`");
	}
	Ok(pat)
}

fn parse_pattern_inner(value: Value) -> Result<Pattern> {
	Ok(match value {
		Value::Bind(id) => Pattern::Bind(id),
		Value::At(id, inner) => Pattern::At(id, Box::new(parse_pattern_inner(*inner)?)),
		Value::PartialRecord(fields) => Pattern::Record {
			fields: fields
				.into_iter()
				.map(|(k, v)| Ok((k, parse_pattern_inner(v)?)))
				.collect::<Result<_>>()?,
			rest: true,
		},
		Value::Record(fields) => Pattern::Record {
			fields: fields
				.into_iter()
				.map(|(k, v)| Ok((k, parse_pattern_inner(v)?)))
				.collect::<Result<_>>()?,
			rest: false,
		},
		Value::Item(item)
			if item.block.is_empty()
				&& item.args.is_empty()
				&& !item.name.absolute
				&& item.name.path.is_empty() =>
		{
			match item.name.item.as_str() {
				"_" => Pattern::Wildcard,
				"true" => Pattern::Const(HirValue::Bool(true)),
				"false" => Pattern::Const(HirValue::Bool(false)),
				_ => Pattern::Const(HirValue::UnionDescriminator(item.name.item)),
			}
		}
		other => Pattern::Const(const_value(other).context("pattern")?),
	})
}

fn record(fields: Vec<(Ident, Value)>) -> Result<Expr> {
	Ok(Expr::Record(
		fields
			.into_iter()
			.map(|(n, v)| {
				let e = arg_value(v).with_context(|| format!("field {n:?}"))?;
				Ok((n, e))
			})
			.collect::<Result<_>>()?,
	))
}

pub fn match_arms(item: Item) -> Result<(Value, Vec<(Pattern, Value)>)> {
	let scrutinee: Value = item.args.arg(0, "match scrutinee")?;
	item.args.verify_unused()?;
	let mut arms = Vec::new();
	for stmt in item.block.statements {
		ensure!(
			stmt.attributes.is_empty(),
			"match arm does not accept attributes"
		);
		ensure!(
			stmt.items.len() == 2,
			"match arm must be `pattern => expression;`"
		);
		let mut it = stmt.items.into_iter();
		let pat = parse_pattern(it.next().unwrap())?;
		arms.push((pat, it.next().unwrap()));
	}
	ensure!(!arms.is_empty(), "match needs at least one arm");
	Ok((scrutinee, arms))
}

pub fn arg_value(value: Value) -> Result<Expr> {
	if has_pattern_syntax(&value) {
		return Ok(Expr::Pattern(parse_pattern(value)?));
	}
	Ok(match value {
		Value::FieldRef(r) => Expr::Field(r),
		Value::Binary(op, a, b) => {
			Expr::Binary(op, Box::new(arg_value(*a)?), Box::new(arg_value(*b)?))
		}
		Value::List(items) => Expr::List(items.into_iter().map(arg_value).collect::<Result<_>>()?),
		Value::Concat(items) => {
			let items = items
				.into_iter()
				.map(arg_value)
				.collect::<Result<Vec<_>>>()?;
			let constants = items
				.iter()
				.map(|e| match e {
					Expr::Const(v) => Some(v.clone()),
					_ => None,
				})
				.collect::<Option<Vec<_>>>();
			match constants.and_then(|c| HirValue::concat(&c)) {
				Some(v) => Expr::Const(v),
				None => Expr::Call(Path::new_simple(Ident::new(CONCAT)), items),
			}
		}
		Value::Record(fields) => record(fields)?,
		Value::Item(item)
			if !item.block.is_empty() && item.head_name() == Some("match") =>
		{
			let (scrutinee, arms) = match_arms(item)?;
			let scrutinee = arg_value(scrutinee).context("match scrutinee")?;
			let arms = arms
				.into_iter()
				.map(|(pat, rhs)| Ok((pat, arg_value(rhs)?)))
				.collect::<Result<_>>()?;
			Expr::Match(Box::new(scrutinee), arms)
		}
		Value::Item(item) if item.block.is_empty() && !item.args.is_empty() => {
			let operand = match item.args.positional_count() {
				0 => {
					let mut fields = Vec::new();
					for n in item.args.named_names().cloned().collect::<Vec<_>>() {
						let v: Value = item.args.named(n.clone())?;
						fields.push((n, v));
					}
					record(fields)?
				}
				1 => {
					let operand: Value = item.args.arg(0, "cast operand")?;
					arg_value(operand)?
				}
				n => {
					let mut args = Vec::new();
					for i in 0..n {
						let v: Value = item.args.arg(i, "call argument")?;
						args.push(arg_value(v)?);
					}
					item.args.verify_unused()?;
					return Ok(Expr::Call(item.name, args));
				}
			};
			item.args.verify_unused()?;
			let ty = TypeKind::from_ast(
				Item {
					name: item.name,
					args: ItemArgs::default(),
					block: Block::default(),
				},
				vec![],
			)?;
			Expr::Cast(Box::new(operand), Box::new(ty))
		}
		Value::Item(item)
			if item.block.is_empty()
				&& !item.name.absolute
				&& item.name.path.is_empty()
				&& !matches!(item.name.item.as_str(), "true" | "false") =>
		{
			Expr::Const(HirValue::UnionDescriminator(item.name.item))
		}
		v => Expr::Const(const_value(v).context(
			"argument should be a field reference, constant, arithmetic, record, list or `type(value)` cast",
		)?),
	})
}

fn argument_type(name: &Ident, mut items: Vec<Value>) -> Result<Option<TypeKind>> {
	if items.is_empty() {
		return Ok(None);
	}
	let type_item = items
		.remove(0)
		.into_item()
		.ok_or_else(|| anyhow!("argument {name:?} type should be item"))?;
	Ok(Some(TypeKind::from_ast(type_item, items)?))
}

impl BodyDecl {
	fn from_ast(block: Block) -> Result<Self> {
		let mut out = BodyDecl::default();
		for stmt in block.statements {
			let (_attrs, item, items) = stmt.pop_item()?;
			ensure!(
				items.is_empty() && item.name.expect_simple_name()?.as_str() == "item",
				"expected `item(kind) {{ ... }}` in body declaration"
			);
			let kind: Ident = item.args.arg(0, "body item kind")?;
			item.args.verify_unused()?;
			let decl =
				BodyItemDecl::from_ast(item.block).with_context(|| format!("item({kind:?})"))?;
			ensure!(
				out.item(&kind).is_none(),
				"body item {kind:?} declared twice"
			);
			out.0.push((kind, decl));
		}
		Ok(out)
	}
}

impl BodyItemDecl {
	fn from_ast(block: Block) -> Result<Self> {
		let mut out = BodyItemDecl::default();
		for stmt in block.statements {
			let (_attrs, item, mut items) = stmt.pop_item()?;
			match item.name.expect_simple_name()?.as_str() {
				"anonymous" => {
					ensure!(items.is_empty(), "anonymous has no items");
					item.args.verify_unused()?;
					out.anonymous = true;
				}
				"argument" => {
					let name: Ident = item.args.arg(0, "argument name")?;
					item.args.verify_unused()?;
					ensure!(
						!name.is_type_arg(),
						"body item types are declared with `type(Value)`, got argument {name:?}"
					);
					let default = match items.len() {
						0 => None,
						1 => match arg_value(items.remove(0)).context("argument default")? {
							Expr::Const(v) => Some(v),
							v => bail!("argument default should be a constant, got {v:?}"),
						},
						_ => bail!("argument {name:?} takes one default value"),
					};
					ensure!(
						out.args.iter().all(|(n, _)| n != &name),
						"argument {name:?} declared twice"
					);
					out.args.push((name, default));
				}
				"type" => {
					let name: Ident = item.args.arg(0, "type name")?;
					item.args.verify_unused()?;
					ensure!(
						name.as_str() == "Value",
						"body items only take the chained `Value` type, got {name:?}"
					);
					let default = if items.is_empty() {
						None
					} else {
						let type_item = items
							.remove(0)
							.into_item()
							.ok_or_else(|| anyhow!("default type should be item"))?;
						Some(TypeKind::from_ast(type_item, items)?)
					};
					ensure!(out.value.is_none(), "type(Value) declared twice");
					out.value = Some(default);
				}
				n => bail!("unknown body item declaration statement: {n:?}"),
			}
		}
		Ok(out)
	}
}

pub fn parse_ast(ast: Block, reg: &Registry) -> Result<Namespace> {
	let root = crate::module::ModuleSpec::File("schema.pds".to_owned());
	Ok(crate::module::parse_program(&root, Some(ast), &crate::module::NoFiles, reg)?.ns)
}

pub fn desugar(ns: &mut Namespace, reg: &Registry) -> Result<()> {
	super::desugar::inline_functions(ns, reg).context("inlining functions")?;
	let id = IdGenerator::new();
	super::desugar::give_all_types_ids(id.clone(), ns, reg)?;
	let mut names = super::Names::new(ns);

	super::desugar::rewrite_paths_to_absolute(ns);
	super::desugar::forward_aliases(ns, &mut names, reg).context("forwarding aliases")?;
	super::desugar::resolve_paths_to_ids(ns).context("resolving paths")?;
	super::desugar::infer_generics(ns, reg).context("inferring generics")?;

	super::desugar::apply_specializers(ns, reg).context("applying specializers")?;
	super::desugar::check_levels(ns).context("checking reference levels")?;

	// Make monomorphization only see scope-free references in bindings
	super::desugar::extract_nested_types(id.clone(), &mut names, ns, reg)?;
	super::desugar::monomorphize(id.clone(), &mut names, ns, reg)?;
	// After monomorphization we can see new inline kinds (cloned template bodies)
	super::desugar::extract_nested_types(id, &mut names, ns, reg)?;
	super::desugar::replace_aliases(&mut names, ns, reg)?;
	names.apply(ns, reg).context("naming derived types")?;
	Ok(())
}

fn mark_params(e: &mut Expr, params: &[(Ident, Option<TypeKind>)]) -> Result<()> {
	match e {
		Expr::Field(r) => bail!("a function sees only its parameters, got {r:?}"),
		Expr::Const(HirValue::UnionDescriminator(n)) if params.iter().any(|(p, _)| p == n) => {
			*e = Expr::Field(FieldRef {
				up: 0,
				path: BaseFieldRef(vec![FieldRefSegment::Arg(n.clone())]),
			});
		}
		Expr::Const(_) => {}
		Expr::Binary(_, a, b) => {
			mark_params(a, params)?;
			mark_params(b, params)?;
		}
		Expr::Cast(e, _) | Expr::Typed(e, _) => mark_params(e, params)?,
		Expr::Record(fields) => {
			for (_, e) in fields {
				mark_params(e, params)?;
			}
		}
		Expr::List(items) | Expr::Call(_, items) => {
			for e in items {
				mark_params(e, params)?;
			}
		}
		Expr::Match(scrutinee, arms) => {
			mark_params(scrutinee, params)?;
			for (pat, rhs) in arms {
				let bound = pat.bindings();
				mark_params_with_locals(rhs, params, &bound)?;
			}
		}
		Expr::Pattern(_) => {}
	}
	Ok(())
}

fn mark_params_with_locals(
	e: &mut Expr,
	params: &[(Ident, Option<TypeKind>)],
	locals: &[Ident],
) -> Result<()> {
	match e {
		Expr::Field(r)
			if r.up == 0
				&& matches!(
					r.path.0.first(),
					Some(FieldRefSegment::Arg(n)) if locals.contains(n)
				) => {}
		Expr::Field(r) => bail!("a function sees only its parameters, got {r:?}"),
		Expr::Const(HirValue::UnionDescriminator(n))
			if !locals.contains(n) && params.iter().any(|(p, _)| p == n) =>
		{
			*e = Expr::Field(FieldRef {
				up: 0,
				path: BaseFieldRef(vec![FieldRefSegment::Arg(n.clone())]),
			});
		}
		Expr::Const(_) | Expr::Pattern(_) => {}
		Expr::Binary(_, a, b) => {
			mark_params_with_locals(a, params, locals)?;
			mark_params_with_locals(b, params, locals)?;
		}
		Expr::Cast(e, _) | Expr::Typed(e, _) => mark_params_with_locals(e, params, locals)?,
		Expr::Record(fields) => {
			for (_, e) in fields {
				mark_params_with_locals(e, params, locals)?;
			}
		}
		Expr::List(items) | Expr::Call(_, items) => {
			for e in items {
				mark_params_with_locals(e, params, locals)?;
			}
		}
		Expr::Match(scrutinee, arms) => {
			mark_params_with_locals(scrutinee, params, locals)?;
			for (pat, rhs) in arms {
				let mut inner = locals.to_vec();
				inner.extend(pat.bindings());
				mark_params_with_locals(rhs, params, &inner)?;
			}
		}
	}
	Ok(())
}

impl Function {
	fn from_ast(value: Item, mut items: Vec<Value>) -> Result<(Ident, Function)> {
		let mut args = value.args.ordered();
		let name = match args.next() {
			Some((None, v)) => Ident::parse(v.clone()).context("function name")?,
			_ => bail!("expected `fn(name, params...) => expression`"),
		};
		let function = (|| -> Result<Function> {
			ensure!(value.block.is_empty(), "fn takes no block");
			ensure!(
				items.len() == 1,
				"fn takes one body expression: `fn(name, params...) => expression`"
			);
			let mut params: Vec<(Ident, Option<TypeKind>)> = Vec::new();
			for (k, v) in args {
				let (param, ty) = match k {
					None => (Ident::parse(v.clone()).context("parameter name")?, None),
					Some(k) => {
						let ty = v
							.clone()
							.into_item()
							.ok_or_else(|| anyhow!("parameter {k:?} type should be a type"))?;
						(k.clone(), Some(TypeKind::from_ast(ty, vec![])?))
					}
				};
				ensure!(
					!matches!(param.as_str(), "true" | "false"),
					"{param:?} can't name a parameter"
				);
				ensure!(
					params.iter().all(|(p, _)| p != &param),
					"parameter {param:?} declared twice"
				);
				params.push((param, ty));
			}
			ensure!(
				!params.is_empty(),
				"fn takes at least one parameter, write a constant as `const(name) => value`"
			);
			let mut body = arg_value(items.remove(0)).context("body")?;
			mark_params(&mut body, &params).context("body")?;
			Ok(Function { params, body })
		})()
		.with_context(|| format!("fn <{name:?}>"))?;
		Ok((name, function))
	}
}

impl Type {
	pub fn from_ast(value: Item, items: Vec<Value>, block: Block) -> Result<Type> {
		let mut params = Vec::new();
		let mut param_types = BTreeMap::new();
		let mut types = BTreeMap::new();
		let mut export = false;
		let mut names_target = false;
		let mut deferred = false;
		let mut mangle = false;
		let mut ts_bool: Option<Ident> = None;
		let mut nominal = false;
		let mut error = false;
		let mut error_display: Option<String> = None;
		let reprs: BTreeMap<Ident, Vec<Ident>> = BTreeMap::new();
		let mut derives = Vec::new();
		for stmt in block.statements {
			let (_attrs, item, mut items) = stmt.pop_item()?;
			match item.name.expect_simple_name()?.as_str() {
				"argument" => {
					let name: Ident = item.args.arg(0, "argument name")?;
					item.args.verify_unused()?;
					if let Some(ty) = argument_type(&name, items)? {
						param_types.insert(name.clone(), ty);
					}
					params.push(name);
				}
				"export" => {
					ensure!(items.is_empty(), "export has no items");
					item.args.verify_unused()?;
					ensure!(!export, "export set twice");
					export = true;
				}
				"names_target" => {
					ensure!(items.is_empty(), "names_target has no items");
					item.args.verify_unused()?;
					ensure!(!names_target, "names_target set twice");
					names_target = true;
				}
				"deferred" => {
					ensure!(items.is_empty(), "deferred has no items");
					item.args.verify_unused()?;
					ensure!(!deferred, "deferred set twice");
					deferred = true;
				}
				"mangle" => {
					ensure!(items.is_empty(), "mangle has no items");
					item.args.verify_unused()?;
					ensure!(!mangle, "mangle set twice");
					mangle = true;
				}
				"ts_bool" => {
					ensure!(items.is_empty(), "ts_bool has no items");
					ensure!(ts_bool.is_none(), "ts_bool set twice");
					ts_bool = Some(item.args.arg(0, "variant standing for true")?);
					item.args.verify_unused()?;
				}
				"error" => {
					ensure!(items.is_empty(), "error has no items");
					error_display = item.args.arg(0, "error display")?;
					item.args.verify_unused()?;
					error = true;
				}
				"nominal" => {
					ensure!(items.is_empty(), "nominal has no items");
					item.args.verify_unused()?;
					ensure!(!nominal, "nominal set twice");
					nominal = true;
				}
				"derive" => {
					ensure!(items.is_empty(), "derive has no items");
					ensure!(
						item.args.positional_count() > 0,
						"derive needs at least one trait"
					);
					for i in 0..item.args.positional_count() {
						let name: Ident = item.args.arg(i, "derived trait")?;
						ensure!(!derives.contains(&name), "derive {name:?} set twice");
						derives.push(name);
					}
					item.args.verify_unused()?;
				}
				"type" => {
					let name: Ident = item.args.arg(0, "generic name")?;
					item.args.verify_unused()?;
					let default = if items.is_empty() {
						None
					} else {
						let type_item = items
							.remove(0)
							.into_item()
							.ok_or_else(|| anyhow!("missing virtual field type"))?;
						Some(TypeKind::from_ast(type_item, items)?)
					};

					ensure!(
						types.insert(name.clone(), default).is_none(),
						"generic set twice: {name:?}"
					);
				}
				v => bail!("unknown def block statement type: {}", v),
			};
		}

		Ok(Type {
			_id: Default::default(),
			types,
			params,
			param_types,
			kind: TypeKind::from_ast(value, items)?,
			export: export || nominal || !reprs.is_empty(),
			derives,
			names_target,
			deferred,
			mangle,
			ts_bool,
			nominal,
			error,
			error_display,
			reprs,
			memory_factor: None,
		})
	}
}

fn thrown(item: &Item) -> Result<Vec<TypeKind>> {
	ensure!(
		item.args.named_names().next().is_none()
			&& item.block.statements.is_empty()
			&& !item.args.positional().is_empty(),
		"throws lists errors: `throws(Error, ...);`"
	);
	item.args
		.positional()
		.iter()
		.map(|v| match v {
			Value::Item(error) => TypeKind::from_ast(error.clone(), vec![]),
			_ => bail!("throws lists errors: `throws(Error, ...);`"),
		})
		.collect()
}

impl TypeKind {
	fn from_ast(value: Item, mut items: Vec<Value>) -> Result<Self> {
		// ensure!(items.is_empty(), "unexpected values");
		let body = parse_specializer_body(&value.block)?;

		let mut args = Vec::new();
		let mut types = BTreeMap::new();
		let variant = if value.args.positional().len() == 1 {
			match &value.args.positional()[0] {
				Value::Item(flag)
					if !flag.name.absolute
						&& flag.name.path.is_empty()
						&& flag.args.is_empty()
						&& flag.block.statements.is_empty()
						&& !flag.name.item.is_type_arg() =>
				{
					let ident: Ident = value.args.arg(0, "variant")?;
					Some(ident)
				}
				_ => None,
			}
		} else {
			None
		};
		if variant.is_none() && matches!(value.args.positional(), [Value::Item(_)]) {
			let positional: Value = value.args.arg(0, "value")?;
			let lowered = match positional {
				Value::Item(named) if named.args.is_empty() && named.block.statements.is_empty() => {
					let ty = TypeKind::from_ast(named, vec![])?;
					Expr::Cast(Box::new(Expr::Record(vec![])), Box::new(ty))
				}
				positional => arg_value(positional)?,
			};
			args.push((Ident::new("value"), lowered));
		}
		// We don't have reference resolved at this phase, so verify_unused check will only reject unused unnamed arguments
		for name in value.args.named_names() {
			if name.is_type_arg() {
				let ty: Item = value.args.named(name.clone())?;
				let kind = TypeKind::from_ast(ty, vec![])?;
				if types.insert(name.clone(), kind).is_some() {
					bail!("generic set twice: {name:?}")
				}
			} else {
				let value: Value = value
					.args
					.named(name.clone())
					.context("parsing value argument")?;
				args.push((name.clone(), arg_value(value)?));
			}
		}
		value.args.verify_unused()?;

		if !items.is_empty() {
			let item = items
				.remove(0)
				.into_item()
				.ok_or_else(|| anyhow!("plain type value should be item"))?;
			let kind = TypeKind::from_ast(item, items)?;
			if types.insert(Ident::new("Value"), kind).is_some() {
				bail!("generic set twice: Value");
			}
		}

		Ok(TypeKind::Reference(Reference {
			ty: ReferenceKind::Path(value.name),
			variant,
			args,
			types,
			body,
		}))
	}
}

impl super::NativeLayout {
	fn from_ast(args: &ItemArgs) -> Result<Self> {
		let size: i128 = args.named("size")?;
		let align: Option<i128> = args.named("align")?;
		let niche: Option<bool> = args.named("niche")?;
		args.verify_unused()?;
		let layout = Self {
			size: size.try_into()?,
			align: align.unwrap_or(8).try_into()?,
			niche: niche.unwrap_or(false),
		};
		ensure!(
			layout.align.is_power_of_two() && layout.size.is_multiple_of(layout.align),
			"the size of a layout is a multiple of its align, a power of two"
		);
		Ok(layout)
	}
}

impl Namespace {
	pub(crate) fn from_ast(value: Block) -> Result<Self> {
		let mut out = BTreeMap::new();
		let mut functions = BTreeMap::new();
		let mut outputs = super::Outputs::default();
		let root = value.root;
		for statement in value.statements {
			let (attrs, item, mut items) = statement.pop_item()?;

			if item.name.simple_name().is_some_and(|n| n.as_str() == "output") {
				ensure!(items.is_empty(), "output has no items");
				let implied = attrs.contains_key(&Ident::new("implied"));
				let dir = match item.args.positional() {
					[] => ".".to_owned(),
					[Value::Item(target)]
						if !target.name.absolute
							&& target.args.is_empty()
							&& target.block.statements.is_empty() =>
					{
						let mut dir = String::from(".");
						for segment in target.name.path.iter().chain([&target.name.item]) {
							dir.push('/');
							dir.push_str(segment.as_str());
						}
						dir
					}
					_ => bail!(
						"output names its directory as a namespace: `output(view) {{ .. }}`, or none for the root"
					),
				};
				for stmt in item.block.statements {
					let (_attrs, repr, repr_items) = stmt.pop_item()?;
					ensure!(
						repr.name.simple_name().is_some_and(|n| n.as_str() == "repr")
							&& repr_items.is_empty(),
						"an output block lists representations: `repr(rust::default) {{ .. }};`"
					);
					let name = repr_name(&repr)?;
					match outputs.dirs.get(&name) {
						_ if implied => {}
						Some(other) => ensure!(
							*other == dir,
							"repr {name:?} is output to both {other:?} and {dir:?}"
						),
						None => {
							outputs.dirs.insert(name.clone(), dir.clone());
						}
					}
					let mut listed = Vec::new();
					for stmt in repr.block.statements {
						let (_attrs, entry, entry_items) = stmt.pop_item()?;
						if entry.name.simple_name().is_some_and(|n| n.as_str() == "codec") {
							ensure!(
								entry_items.is_empty() && entry.args.positional_count() == 1,
								"a repr block lists codecs, one each: `codec(name) {{ .. }};`"
							);
							let codec: Ident = entry.args.arg(0, "codec name")?;
							entry.args.verify_unused()?;
							for stmt in entry.block.statements {
								let (_attrs, root, root_items) = stmt.pop_item()?;
								listed.push((codec.clone(), root, root_items));
							}
						} else {
							bail!("a repr block lists codecs, one each: `codec(name) {{ .. }};`");
						}
					}
					for (codec, root, root_items) in listed {
						let factor: Option<i128> = match codec.as_str() {
							"memory" => root.args.named("factor")?,
							_ => None,
						};
						let factor = factor.map(u64::try_from).transpose()?;
						let kind = root.name.simple_name();
						let namespace = match kind.as_ref().map(|n| n.as_str()) {
							Some("def") => false,
							Some("namespace") => true,
							_ => bail!(
								"an output lists its roots: `def(Name);` or `namespace(name);`"
							),
						};
						ensure!(root_items.is_empty(), "an output root has no items");
						let path = match root.args.positional() {
							[Value::Item(target)]
								if target.args.is_empty() && target.block.statements.is_empty() =>
							{
								target.name.clone()
							}
							_ => bail!("an output root is a path: `def(Name);`"),
						};
						outputs.roots.push(super::OutputRoot {
							repr: name.clone(),
							codec,
							path,
							namespace,
							scope: Vec::new(),
							implied,
							factor,
						});
					}
				}
				continue;
			}
			if item.name.simple_name().is_some_and(|n| n.as_str() == "fn") {
				let (name, function) = Function::from_ast(item, items)?;
				ensure!(
					functions.insert(name.clone(), function).is_none(),
					"function is already defined: {name:?}"
				);
				continue;
			}

			let (name, item) = match item.name.expect_simple_name()?.as_str() {
				kind @ ("namespace" | "package") => {
					ensure!(items.is_empty(), "{kind} has no items");
					ensure!(
						kind == "namespace" || root,
						"packages can only be declared at the top level"
					);
					let name = item.args.arg(0, "ns name")?;
					let mut ns = Namespace::from_ast(item.block)
						.with_context(|| format!("{kind} {:?}", name))?;
					let inner = std::mem::take(&mut ns.outputs);
					for (repr, dir) in inner.dirs {
						match outputs.dirs.get(&repr) {
							Some(other) => ensure!(
								*other == dir,
								"repr {repr:?} is output to both {other:?} and {dir:?}"
							),
							None => {
								outputs.dirs.insert(repr, dir);
							}
						}
					}
					let scope: Ident = name;
					for mut root in inner.roots {
						root.scope.insert(0, scope.clone());
						outputs.roots.push(root);
					}
					(scope, NamespaceItem::Inner(ns))
				}
				"def_native" => {
					// TODO: Parse @type, arguments
					ensure!(items.is_empty(), "def_native has no items");
					// ensure!(item.args.is_empty(), "args not supported");

					let (spec_library, specializer) = library_attr(&attrs, "specializer")?;
					let (encoding_library, encoding) = library_attr(&attrs, "encoding")?;
					let library = match (spec_library, encoding_library) {
						(Some(a), Some(b)) if a != b => bail!(
							"@specializer names library {a:?} and @encoding names {b:?}, a native uses one library"
						),
						(a, b) => a.or(b),
					};
					let scalar = if let Some(scalars) = attrs.get(&Ident::new("scalar")) {
						ensure!(scalars.len() == 1, "only one scalar is allowed");
						let scalar = Ident::parse(scalars[0].clone())?;
						ensure!(
							crate::specializer::Scalar::parse(scalar.as_str()).is_some(),
							"unknown scalar {scalar:?}"
						);
						Some(scalar)
					} else {
						None
					};
					let mut native_attrs = BTreeMap::new();
					if let Some(encoding) = encoding {
						native_attrs.insert(Ident::new("encoding"), vec![encoding]);
					}
					for (k, vs) in &attrs {
						if matches!(k.as_str(), "specializer" | "scalar" | "encoding") {
							continue;
						}
						let vs = vs
							.iter()
							.map(|v| Ident::parse(v.clone()))
							.collect::<Result<Vec<_>>>()
							.with_context(|| format!("attribute @{k:?}"))?;
						native_attrs.insert(k.clone(), vs);
					}

					#[derive(Default)]
					struct Wire {
						least: BTreeMap<Ident, u64>,
						reads: Vec<TypeKind>,
					}
					enum NativeStmt {
						Param(Ident, Option<TypeKind>),
						VirtualField(Ident, TypeKind),
						Field(Ident, TypeKind),
						Type(Ident, Option<TypeKind>),
						Body(BodyDecl),
						IsVoid,
						IsError(Vec<TypeKind>, bool),
						IsDefaultVariant,
						Requirements(
							Ident,
							Vec<(Ident, super::Requirements, Vec<TypeKind>)>,
							Option<super::NativeLayout>,
							Wire,
						),
						Throws(Vec<TypeKind>),

						Variant(Ident, Vec<NativeStmt>),
					}
					impl NativeStmt {
						fn from_ast(value: Statement) -> Result<Self> {
							let (_attrs, item, mut items) = value.pop_item()?;

							Ok(match item.name.expect_simple_name()?.as_str() {
								"variant" => {
									ensure!(items.is_empty(), "argument has no items");
									let id = item.args.arg(0, "variant name")?;
									item.args.verify_unused()?;

									let mut stmts = vec![];
									for ele in item.block.statements {
										let native = NativeStmt::from_ast(ele)?;
										ensure!(
											!matches!(native, NativeStmt::Variant(..)),
											"variants can't be nested"
										);
										stmts.push(native);
									}

									Self::Variant(id, stmts)
								}
								"argument" => {
									let name: Ident = item.args.arg(0, "argument name")?;
									let ty = argument_type(&name, items)?;
									Self::Param(name, ty)
								}
								"body" => {
									ensure!(items.is_empty(), "body has no items");
									item.args.verify_unused()?;
									Self::Body(BodyDecl::from_ast(item.block).context("body")?)
								}
								"is_void" => {
									ensure!(items.is_empty(), "is_void has no items");
									item.args.verify_unused()?;
									Self::IsVoid
								}
								"error" => {
									ensure!(items.is_empty(), "error has no items");
									item.args.verify_unused()?;
									let mut nested = Vec::new();
									let mut generated = false;
									for stmt in item.block.statements {
										let (_attrs, entry, entry_items) = stmt.pop_item()?;
										ensure!(entry_items.is_empty(), "an error block lists `nested(Error);`");
										match entry.name.simple_name().as_ref().map(|n| n.as_str()) {
											Some("nested") => match entry.args.positional() {
												[Value::Item(error)] => {
													nested.push(TypeKind::from_ast(error.clone(), vec![])?)
												}
												_ => bail!("an error block lists `nested(Error);`"),
											},
											Some("generated") => generated = true,
											_ => bail!("an error block lists `nested(Error);`"),
										}
									}
									Self::IsError(nested, generated)
								}
								"throws" => {
									ensure!(items.is_empty(), "throws has no items");
									Self::Throws(thrown(&item)?)
								}
								"repr" => {
									ensure!(items.is_empty(), "repr has no items");
									let repr = repr_name(&item)?;
									let mut codecs = Vec::new();
									let mut layout = None;
									let mut wire = Wire::default();
									for stmt in item.block.statements {
										let (_attrs, entry, entry_items) = stmt.pop_item()?;
										if entry.name.simple_name().is_some_and(|n| n.as_str() == "layout") {
											ensure!(
												repr.as_str() == "rust::default",
												"only `repr(rust::default)` of a native has a `layout`"
											);
											ensure!(
												entry_items.is_empty() && entry.block.is_empty(),
												"a layout has no items: `layout(size: 16, align: 8);`"
											);
											let stated = super::NativeLayout::from_ast(&entry.args)?;
											ensure!(
												layout.replace(stated).is_none(),
												"a native has one `layout`"
											);
											continue;
										}
										ensure!(
											entry.name.simple_name().is_some_and(|n| n.as_str() == "codec")
												&& entry_items.is_empty()
												&& entry.args.positional_count() == 1,
											"a repr block lists codecs, one each: `codec(name) {{ .. }};`"
										);
										let codec: Ident = entry.args.arg(0, "codec name")?;
										entry.args.verify_unused()?;
										let mut requirements = super::Requirements::default();
										let mut throws = Vec::new();
										for stmt in entry.block.statements {
											let (_attrs, bound, bound_items) = stmt.pop_item()?;
											let direction = bound.name.simple_name();
											if direction.as_ref().is_some_and(|n| n.as_str() == "least") {
												ensure!(
													bound_items.is_empty()
														&& bound.block.is_empty()
														&& bound.args.positional_count() == 1,
													"the least bytes of a native are a number: `least(16);`"
												);
												let least: i128 = bound.args.arg(0, "bytes")?;
												bound.args.verify_unused()?;
												ensure!(
													wire.least
														.insert(codec.clone(), least.try_into()?)
														.is_none(),
													"`least` is stated twice"
												);
												continue;
											}
											if direction.as_ref().is_some_and(|n| n.as_str() == "reads") {
												ensure!(
													repr.as_str() == "lean::model" && codec.as_str() == "work",
													"only `codec(work)` of `repr(lean::model)` models a native"
												);
												match bound.args.positional() {
													[Value::Item(model)]
														if bound_items.is_empty() && bound.block.is_empty() =>
													{
														wire.reads.push(TypeKind::from_ast(model.clone(), vec![])?)
													}
													_ => bail!("a native is modelled by types: `reads(Type);`"),
												}
												continue;
											}
											if direction.as_ref().is_some_and(|n| n.as_str() == "throws") {
												ensure!(bound_items.is_empty(), "throws has no items");
												throws.extend(thrown(&bound)?);
												continue;
											}
											let list = match direction.as_ref().map(|n| n.as_str()) {
												Some("input") => &mut requirements.input,
												Some("output") => &mut requirements.output,
												Some("size") => &mut requirements.size,
												_ => bail!(
													"a codec of a native lists what it requires: `input(\"..\");`, `output(\"..\");` or `size(\"..\");`"
												),
											};
											match bound.args.positional() {
												[Value::String { string, .. }]
													if bound_items.is_empty()
														&& bound.block.statements.is_empty() =>
												{
													list.push(string.clone())
												}
												_ => bail!(
													"a requirement is one string: `input(\"..\");`"
												),
											}
										}
										codecs.push((codec, requirements, throws));
									}
									Self::Requirements(repr, codecs, layout, wire)
								}
								"virtual_field" => {
									ensure!(
										!items.is_empty(),
										"virtual_field needs a type: `virtual_field(name) => type`"
									);
									let type_item = items
										.remove(0)
										.into_item()
										.ok_or_else(|| anyhow!("missing virtual field type"))?;
									// let block = item.block;
									Self::VirtualField(
										item.args.arg(0, "field name")?,
										TypeKind::from_ast(type_item, items)?,
									)
								}
								"field" => {
									ensure!(
										!items.is_empty(),
										"field needs a type: `field(name) => type`"
									);
									let type_item = items
										.remove(0)
										.into_item()
										.ok_or_else(|| anyhow!("missing field type"))?;
									// let block = item.block;
									Self::Field(
										item.args.arg(0, "field name")?,
										TypeKind::from_ast(type_item, items)?,
									)
								}
								"default" => {
									ensure!(items.is_empty(), "default has no items");
									item.args.verify_unused()?;
									ensure!(item.block.statements.is_empty(), "default has no block");
									Self::IsDefaultVariant
								}
								"type" => {
									let default = if items.is_empty() {
										None
									} else {
										let type_item = items
											.remove(0)
											.into_item()
											.ok_or_else(|| anyhow!("missing virtual field type"))?;
										Some(TypeKind::from_ast(type_item, items)?)
									};
									Self::Type(item.args.arg(0, "type name")?, default)
								}
								n => {
									bail!("unknown native statement: {n:?}")
								}
							})
						}
					}

					/// Per-variant accumulator, before lowering to [`NativeType`].
					#[derive(Default)]
					struct NativeParts {
						params: Vec<Ident>,
						param_types: BTreeMap<Ident, TypeKind>,
						virtual_fields: Vec<(Ident, TypeKind)>,
						fields: Vec<(Ident, TypeKind)>,
						types: BTreeMap<Ident, Option<TypeKind>>,
						accepts_body: Option<BodyDecl>,
						is_void: bool,
						is_error: bool,
						nested: Vec<TypeKind>,
						error_generated: bool,
						is_default_variant: bool,
						requirements: BTreeMap<(Ident, Ident), super::Requirements>,
						layout: Option<super::NativeLayout>,
						least: BTreeMap<Ident, u64>,
						reads: Vec<TypeKind>,
						throws: Vec<(Option<(Ident, Ident)>, TypeKind)>,
					}
					impl NativeParts {
						fn state(&mut self, least: &BTreeMap<Ident, u64>, reads: &[TypeKind]) -> Result<()> {
							for (codec, least) in least {
								let stated = *self.least.entry(codec.clone()).or_insert(*least);
								ensure!(
									stated == *least,
									"a native has one `least` for a codec, not {stated} and {least}"
								);
							}
							self.reads.extend(reads.iter().cloned());
							Ok(())
						}
						fn extend(&mut self, from: &Self) -> Result<()> {
							self.params.extend(from.params.iter().cloned());
							self.param_types.extend(
								from.param_types.iter().map(|(k, v)| (k.clone(), v.clone())),
							);
							self.virtual_fields
								.extend(from.virtual_fields.iter().cloned());
							self.fields.extend(from.fields.iter().cloned());
							self.types
								.extend(from.types.iter().map(|(k, v)| (k.clone(), v.clone())));
							if let Some(decl) = &from.accepts_body {
								ensure!(
									self.accepts_body.is_none(),
									"body declared both on the native and its variant"
								);
								self.accepts_body = Some(decl.clone());
							}
							self.is_void |= from.is_void;
							self.is_error |= from.is_error;
							self.nested.extend(from.nested.iter().cloned());
							self.error_generated |= from.error_generated;
							self.throws.extend(from.throws.iter().cloned());
							ensure!(
								self.layout.is_none() || from.layout.is_none(),
								"layout stated both on the native and its variant"
							);
							self.layout = self.layout.or(from.layout);
							self.state(&from.least, &from.reads)?;
							for (key, requirements) in &from.requirements {
								let own = self.requirements.entry(key.clone()).or_default();
								own.input.extend(requirements.input.iter().cloned());
								own.output.extend(requirements.output.iter().cloned());
								own.size.extend(requirements.size.iter().cloned());
							}
							Ok(())
						}
						/// A native's generics/params live on the surrounding [`Type`] like
						/// any generic def, so the generic-type machinery covers natives.
						fn into_type(
							self,
							library: Option<Ident>,
							specializer: Option<Ident>,
							scalar: Option<Ident>,
							attrs: BTreeMap<Ident, Vec<Ident>>,
							variant: Ident,
						) -> Type {
							let specialization = self
								.types
								.iter()
								.map(|(n, t)| {
									(
										n.clone(),
										t.clone().unwrap_or_else(|| {
											TypeKind::Reference(Reference {
												ty: ReferenceKind::Generic(n.clone()),
												variant: None,
												args: vec![],
												types: BTreeMap::new(),
												body: vec![],
											})
										}),
									)
								})
								.collect();
							Type {
								_id: Default::default(),
								kind: TypeKind::Native(NativeType {
									specializer,
									library: library.clone(),
									variant,
									is_default_variant: self.is_default_variant,
									virtual_fields: self.virtual_fields,
									fields: self.fields,
									accepts_body: self.accepts_body,
									specialization,
									body: vec![],
									const_args: vec![],
									ref_args: vec![],
									arg_types: vec![],
									arg_virtuals: vec![],
									is_void: self.is_void,
									is_error: self.is_error,
									nested: self.nested,
									error_generated: self.error_generated,
									throws: self.throws,
									scalar,
									attrs,
									requirements: self.requirements,
									layout: self.layout,
									least: self.least,
									reads: self.reads,
								}),
								types: self.types,
								params: self.params,
								param_types: self.param_types,
								export: false,
								derives: Vec::new(),
								names_target: false,
								deferred: false,
								mangle: false,
								ts_bool: None,
								nominal: false,
								error: false,
								error_display: None,
								reprs: BTreeMap::new(),
								memory_factor: None,
							}
						}
					}

					fn native_type_statements(
						stmts: Vec<NativeStmt>,
					) -> Result<(NativeParts, BTreeMap<Ident, NativeParts>)> {
						let mut parts = NativeParts::default();
						let mut variants = BTreeMap::new();
						for statement in stmts {
							match statement {
								NativeStmt::Param(name, ty) => {
									if let Some(ty) = ty {
										parts.param_types.insert(name.clone(), ty);
									}
									parts.params.push(name);
								}
								NativeStmt::VirtualField(name, ty) => {
									parts.virtual_fields.push((name, ty))
								}
								NativeStmt::Field(name, ty) => parts.fields.push((name, ty)),
								NativeStmt::Type(ty, default) => ensure!(
									parts.types.insert(ty.clone(), default).is_none(),
									"generic set twice: {ty:?}"
								),
								NativeStmt::Body(decl) => {
									ensure!(parts.accepts_body.is_none(), "body declared twice");
									parts.accepts_body = Some(decl);
								}
								NativeStmt::IsVoid => parts.is_void = true,
								NativeStmt::IsError(nested, generated) => {
									parts.is_error = true;
									parts.nested.extend(nested);
									parts.error_generated |= generated;
								}
								NativeStmt::IsDefaultVariant => parts.is_default_variant = true,
								NativeStmt::Throws(errors) => {
									parts.throws.extend(errors.into_iter().map(|e| (None, e)))
								}
								NativeStmt::Requirements(repr, codecs, layout, wire) => {
									parts.state(&wire.least, &wire.reads)?;
									ensure!(
										parts.layout.is_none() || layout.is_none(),
										"a native has one `layout`"
									);
									parts.layout = parts.layout.or(layout);
									for (codec, requirements, throws) in codecs {
										parts.throws.extend(
											throws
												.into_iter()
												.map(|e| (Some((repr.clone(), codec.clone())), e)),
										);
										let own = parts
											.requirements
											.entry((repr.clone(), codec))
											.or_default();
										own.input.extend(requirements.input);
										own.output.extend(requirements.output);
										own.size.extend(requirements.size);
									}
								}
								NativeStmt::Variant(name, v) => {
									let (var, vars) = native_type_statements(v)?;
									assert!(vars.is_empty(), "checked in stmt parsing");
									variants.insert(name.clone(), var);
								}
							}
						}
						Ok((parts, variants))
					}

					let mut native_stmt = Vec::new();
					for statement in item.block.statements {
						let stmt = NativeStmt::from_ast(statement)?;
						native_stmt.push(stmt);
					}
					let (default, variants) = native_type_statements(native_stmt)?;

					let has_types =
						!default.types.is_empty() || variants.values().any(|v| !v.types.is_empty());
					let accepts_body = default.accepts_body.is_some()
						|| variants.values().any(|v| v.accepts_body.is_some());

					let name: Ident = item.args.arg(0, "native name")?;
					ensure!(
						!accepts_body
							|| variants
								.values()
								.chain([&default])
								.all(|v| v.least.is_empty() && v.reads.is_empty()),
						"the specializer of <{name:?}> models it"
					);
					ensure!(
						specializer.is_some() || (!has_types && !accepts_body),
						"specializer should be set when the native has generics or a body in <{name:?}>"
					);

					if variants.is_empty() {
						// No overloads: the native is a single type named directly.
						(
							name,
							NamespaceItem::Type(default.into_type(
								library,
								specializer,
								scalar,
								native_attrs,
								Ident::new("default"),
							)),
						)
					} else {
						// Overloaded native: emit a namespace of per-variant types
						// (`name::variant`). Use-site references to the bare `name` select an
						// overload by shape during path resolution; `name::variant` selects
						// explicitly.
						ensure!(
							!variants.contains_key(&Ident::new("default")),
							"default variant name is reserved"
						);
						let mut items = BTreeMap::new();
						for (vname, mut parts) in variants {
							parts
								.extend(&default)
								.with_context(|| format!("variant {vname:?}"))?;
							items.insert(
								vname.clone(),
								NamespaceItem::Type(parts.into_type(
									library.clone(),
									specializer.clone(),
									scalar.clone(),
									native_attrs.clone(),
									vname,
								)),
							);
						}
						(
							name,
							NamespaceItem::Inner(Namespace {
								items,
								functions: BTreeMap::new(),
								overloads: true,
								outputs: Default::default(),
							}),
						)
					}
				}
				"def" => {
					ensure!(!items.is_empty(), "def has no items");
					let name: Ident = item.args.arg(0, "def name")?;
					let type_item = items
						.remove(0)
						.into_item()
						.ok_or_else(|| anyhow!("type def should be item"))?;
					let block = item.block;
					(
						name.clone(),
						NamespaceItem::Type(
							Type::from_ast(type_item, items, block)
								.with_context(|| format!("def <{:?}>", name))?,
						),
					)
				}
				n => bail!("unknown top level block statement: {:?}", n),
			};
			ensure!(
				out.insert(name.to_owned(), item).is_none(),
				"item is already defined: {:?}",
				name
			);
		}
		for name in functions.keys() {
			ensure!(
				!out.contains_key(name),
				"{name:?} is defined both as a function and an item"
			);
		}
		Ok(Self {
			items: out,
			functions,
			overloads: false,
			outputs,
		})
	}
}
