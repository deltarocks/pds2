use anyhow::{Context as _, Result, anyhow, bail, ensure};

use crate::ast::Ident;
use crate::generator::common::sanitize;
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Value};
use crate::specializer::Scalar;
use crate::specializer::expr::{Elaborator, describe};

use super::ir::{FloatWidth, Prim, SeqLen, StructEnv, StructIr, StructLowering, SumRepr, Type};

/// Helper functions backing `delegate_value_model_ir!` (dispatched directly through `StructLowering`).
pub fn construct_with(
	lowering: &(impl StructLowering + ?Sized),
	cx: &Elaborator,
	id: TypeId,
	native: &mir::NativeType,
	value: &Expr,
) -> Result<Construction> {
	let ir = lowering.lower_struct(&StructEnv::full(cx.types, cx.reg, id, native))?;
	construct_from_struct_ir(cx, id, &ir, value)
}

pub fn unwrap_type_with(
	lowering: &(impl StructLowering + ?Sized),
	cx: &Elaborator,
	id: TypeId,
	native: &mir::NativeType,
) -> Option<TypeId> {
	let ir = lowering
		.lower_struct(&StructEnv::full(cx.types, cx.reg, id, native))
		.ok()?;
	match ir.ty {
		Type::Ref { id, .. } => Some(id),
		_ => None,
	}
}

pub fn construct_from_struct_ir(
	cx: &Elaborator,
	id: TypeId,
	ir: &StructIr,
	value: &Expr,
) -> Result<Construction> {
	construct_type(cx, id, &ir.ty, ir.nominal, value)
}

fn construct_type(
	cx: &Elaborator,
	id: TypeId,
	ty: &Type,
	nominal: bool,
	value: &Expr,
) -> Result<Construction> {
	match ty {
		Type::Prim(Prim::Int { scalar, .. }) => match value {
			Expr::Const(v) if let Some(lit) = scalar.literal(v) => Ok(Construction::Literal(lit)),
			v => bail!("{} can't be written as {}", cx.name(id), describe(v)),
		},
		Type::Prim(Prim::Float(w)) => {
			let scalar = match w {
				FloatWidth::F32 => Scalar::F32,
				FloatWidth::F64 => Scalar::F64,
			};
			match value {
				Expr::Const(v) if let Some(lit) = scalar.literal(v) => {
					Ok(Construction::Literal(lit))
				}
				v => bail!("{} can't be written as {}", cx.name(id), describe(v)),
			}
		}
		Type::Prim(Prim::String) => match value {
			Expr::Const(Value::String(s)) => Ok(Construction::Literal(Value::String(s.clone()))),
			Expr::Const(Value::UnionDescriminator(s)) => {
				Ok(Construction::Literal(Value::String(s.as_str().to_owned())))
			}
			v => bail!(
				"{} is written as a string, got {}",
				cx.name(id),
				describe(v)
			),
		},
		Type::Ref { id: inner, .. } => {
			Ok(Construction::Wrap(Box::new(cx.coerce(value.clone(), *inner)?)))
		}
		Type::Product(fields) if !nominal && fields.is_empty() => {
			ensure!(
				matches!(value, Expr::Record(f) if f.is_empty()),
				"{} carries no data, write it as `()`, got {}",
				cx.name(id),
				describe(value)
			);
			Ok(Construction::Record(vec![]))
		}
		Type::Product(fields) => {
			let Expr::Record(given) = value else {
				bail!(
					"{} is written as a record `(field: value, ...)`",
					cx.name(id)
				);
			};
			let stored: Vec<_> = fields.iter().filter(|f| f.is_stored()).collect();
			for (n, _) in given {
				ensure!(
					stored.iter().any(|f| f.name.as_ref() == Some(n)),
					"{} has no stored field {n:?}",
					cx.name(id)
				);
			}
			let mut out = Vec::with_capacity(stored.len());
			for f in stored {
				let Some(fname) = &f.name else {
					bail!("{} has unnamed product field", cx.name(id));
				};
				let e = match given.iter().find(|(n, _)| n == fname) {
					Some((_, e)) => coerce_to_type(cx, &f.ty, e.clone())
						.with_context(|| format!("field {fname:?}"))?,
					None => bail!("{} needs field {fname:?}", cx.name(id)),
				};
				out.push((fname.clone(), e));
			}
			Ok(Construction::Record(out))
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => match value {
			Expr::Const(v) if let Some(lit) = Scalar::Bool.literal(v) => {
				Ok(Construction::Literal(lit))
			}
			v => bail!("{} can't be written as {}", cx.name(id), describe(v)),
		},
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => {
			if matches!(
				value,
				Expr::Const(Value::UnionDescriminator(n)) if n.as_str() == "none"
			) {
				return Ok(Construction::Variant(Ident::new("none"), vec![]));
			}
			let Some(inner) = ty.as_option() else {
				bail!("{} is a malformed option", cx.name(id));
			};
			let built = coerce_to_type(cx, inner, value.clone())?;
			Ok(Construction::Wrap(Box::new(built)))
		}
		Type::Sum { variants, .. } if variants.is_empty() => {
			bail!("{} has no values", cx.name(id))
		}
		Type::Sum { variants, .. } => {
			let find_variant = |name: &Ident| {
				variants
					.iter()
					.find(|v| sanitize(v.name.as_str()) == sanitize(name.as_str()))
					.ok_or_else(|| {
						let known: Vec<&str> = variants.iter().map(|v| v.name.as_str()).collect();
						anyhow!(
							"{} has no variant {name:?}, expected one of {known:?}",
							cx.name(id)
						)
					})
			};
			match value {
				Expr::Const(Value::UnionDescriminator(name)) => {
					let v = find_variant(name)?;
					ensure!(
						v.payload.is_unit(),
						"variant {name:?} carries a value, write it as `({name:?}: ...)`"
					);
					Ok(Construction::Variant(v.name.clone(), vec![]))
				}
				Expr::Record(fields) => {
					let [(name, payload)] = fields.as_slice() else {
						bail!(
							"a {} value names one variant, `(variant: value)`, got {} fields",
							cx.name(id),
							fields.len()
						);
					};
					let v = find_variant(name)?;
					ensure!(
						!v.payload.is_unit(),
						"variant {name:?} carries no value, write it as `{name:?}`"
					);
					let built = coerce_to_type(cx, &v.payload, payload.clone())
						.with_context(|| format!("variant {name:?}"))?;
					Ok(Construction::Variant(v.name.clone(), vec![built]))
				}
				v => bail!("{} can't be written as {}", cx.name(id), describe(v)),
			}
		}
		Type::Seq { elem, len } => {
			if ty.is_bytes() {
				return match value {
					Expr::Const(v) if let Some(b) = v.bytes() => {
						Ok(Construction::Literal(Value::Bytes(b)))
					}
					v => bail!(
						"{} is written as bytes `b\"...\"`, got {}",
						cx.name(id),
						describe(v)
					),
				};
			}
			let Expr::List(items) = value else {
				bail!("{} is written as a list `[...]`", cx.name(id));
			};
			if let SeqLen::Fixed(n) = len {
				ensure!(
					items.len() == *n,
					"{} needs {n} items, got {}",
					cx.name(id),
					items.len()
				);
			}
			let items = items
				.iter()
				.enumerate()
				.map(|(i, e)| {
					coerce_to_type(cx, elem, e.clone()).with_context(|| format!("item {i}"))
				})
				.collect::<Result<_>>()?;
			Ok(Construction::List(items))
		}
		Type::Map { key, value: val_ty } => {
			let Expr::List(entries) = value else {
				bail!(
					"{} is written as a list `[(key: ..., value: ...), ...]`",
					cx.name(id)
				);
			};
			let entries = entries
				.iter()
				.enumerate()
				.map(|(i, e)| {
					let Expr::Record(fields) = e else {
						bail!("entry {i} is written as `(key: ..., value: ...)`");
					};
					let field = |name: &str| {
						fields
							.iter()
							.find(|(n, _)| n.as_str() == name)
							.map(|(_, e)| e.clone())
							.ok_or_else(|| anyhow!("entry {i} needs {name:?}"))
					};
					ensure!(fields.len() == 2, "entry {i} has only `key` and `value`");
					Ok(Expr::List(vec![
						coerce_to_type(cx, key, field("key")?)
							.with_context(|| format!("entry {i} key"))?,
						coerce_to_type(cx, val_ty, field("value")?)
							.with_context(|| format!("entry {i} value"))?,
					]))
				})
				.collect::<Result<_>>()?;
			Ok(Construction::List(entries))
		}
	}
}

fn coerce_to_type(cx: &Elaborator, ty: &Type, value: Expr) -> Result<Expr> {
	match ty {
		Type::Ref { id, .. } => cx.coerce(value, *id),
		Type::Seq { elem, .. } => {
			let Expr::List(items) = value else {
				bail!("expected a list `[...]`");
			};
			Ok(Expr::List(
				items
					.into_iter()
					.enumerate()
					.map(|(i, e)| coerce_to_type(cx, elem, e).with_context(|| format!("item {i}")))
					.collect::<Result<_>>()?,
			))
		}
		_ => bail!("cannot coerce expression to inline structural type {ty:?}"),
	}
}
