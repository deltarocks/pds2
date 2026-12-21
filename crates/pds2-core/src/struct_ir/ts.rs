use anyhow::{Result, anyhow, bail, ensure};
use genco::prelude::*;

use crate::ast::Ident;
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::{JavaScript, js};
use crate::mir::{self, Construction, Expr};
use crate::specializer::reflect;
use crate::specializer::ts::{array_ty, typed_array};
use crate::specializer::{Embed, LowerCx, Names, Scalar, TsCx, list_items};

use super::ir::{FloatWidth, Prim, StructEnv, StructIr, StructLowering, SumRepr, Type};

fn scalar_ts_ty(s: Scalar) -> &'static str {
	match s {
		Scalar::Bool => "boolean",
		Scalar::U64 | Scalar::I64 => "bigint",
		Scalar::String => "string",
		Scalar::Bytes => "Uint8Array",
		_ => "number",
	}
}

fn wrap_slot(
	names: &dyn Names<JavaScript>,
	id: TypeId,
	slot: Option<&Ident>,
	embed: Embed,
	value: js::Tokens,
) -> js::Tokens {
	match (embed, slot) {
		(Embed::Boxable(_), Some(slot)) => names.slot_new(id, slot, value),
		_ => value,
	}
}

fn ref_ts_ty(
	names: &dyn Names<JavaScript>,
	id: TypeId,
	target: TypeId,
	slot: Option<&Ident>,
	embed: Embed,
) -> js::Tokens {
	match (embed, slot) {
		(Embed::Boxable(_), Some(slot)) => names.slot_ty(id, slot, target),
		_ => names.ty(target),
	}
}

fn object_type(fields: Vec<js::Tokens>) -> js::Tokens {
	let fits = layout::flat_width(&fields, 2).is_some_and(|w| w + 9 <= layout::TS_WIDTH);
	let mut out = js::Tokens::new();
	out.append("{");
	if fits {
		for (i, f) in fields.into_iter().enumerate() {
			out.append(if i > 0 { ";" } else { "" });
			out.space();
			out.append(f);
		}
		out.space();
	} else {
		out.indent();
		for f in fields {
			out.append(f);
			out.append(";");
			out.push();
		}
		out.unindent();
	}
	out.append("}");
	out
}

fn variant_union(variants: Vec<js::Tokens>) -> js::Tokens {
	if let [only] = variants.as_slice()
		&& layout::width(only).is_some_and(|w| "export type Ty = ;".len() + w <= layout::TS_WIDTH)
	{
		return quote!($[' ']= $only;);
	}
	let mut out = quote!($[' ']=);
	out.indent();
	let count = variants.len();
	for (i, v) in variants.into_iter().enumerate() {
		out.append("|");
		out.space();
		out.append(v);
		if i + 1 == count {
			out.append(";");
		}
		out.push();
	}
	out.unindent();
	out
}

/// Emit a TypeScript type expression for `ty`.
pub fn emit_ts_ty(names: &dyn Names<JavaScript>, id: TypeId, ty: &Type) -> js::Tokens {
	match ty {
		Type::Prim(Prim::Int { scalar, .. }) => quote!($(scalar_ts_ty(*scalar))),
		Type::Prim(Prim::Float(FloatWidth::F32 | FloatWidth::F64)) => quote!(number),
		Type::Prim(Prim::String) => quote!(string),
		Type::Ref {
			id: target,
			slot,
			embed,
		} => ref_ts_ty(names, id, *target, slot.as_ref(), *embed),
		Type::Product(fields) if fields.is_empty() => quote!(null),
		Type::Product(fields) => {
			let parts: Vec<js::Tokens> = fields
				.iter()
				.filter(|f| f.is_stored())
				.map(|f| {
					let fname = f.name.as_ref().map_or("value", Ident::as_str);
					quote!($fname: $(emit_ts_ty(names, id, &f.ty)))
				})
				.collect();
			object_type(parts)
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => quote!(boolean),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => match ty.as_option() {
			Some(inner) => quote!($(emit_ts_ty(names, id, inner)) | null),
			None => quote!(null),
		},
		Type::Sum { variants, .. } if variants.is_empty() => quote!(never),
		Type::Sum { .. } => quote!(never),
		Type::Seq { elem, .. } => {
			if ty.is_bytes() {
				return quote!(Uint8Array);
			}
			match elem.as_ref() {
				Type::Ref { id: elem_id, .. } => array_ty(names, *elem_id),
				other => quote!(Array<$(emit_ts_ty(names, id, other))>),
			}
		}
		Type::Map { key, value } => {
			quote!(Map<$(emit_ts_ty(names, id, key)), $(emit_ts_ty(names, id, value))>)
		}
	}
}

pub fn inline_ty_with(
	lowering: &(impl StructLowering + ?Sized),
	id: TypeId,
	native: &mir::NativeType,
	names: &dyn Names<JavaScript>,
) -> Option<js::Tokens> {
	let ir = lowering
		.lower_struct(&StructEnv::native_only(id, native))
		.ok()?;
	if !ir.inline || ir.nominal {
		return None;
	}
	Some(emit_ts_ty(names, id, &ir.ty))
}

pub fn nullable_with(lowering: &(impl StructLowering + ?Sized), native: &mir::NativeType) -> bool {
	lowering
		.lower_struct(&StructEnv::native_only(TypeId::default(), native))
		.is_ok_and(|ir| {
			matches!(
				ir.ty,
				Type::Sum {
					repr: SumRepr::Option,
					..
				}
			)
		})
}

pub fn wraps_nullable_with(
	lowering: &(impl StructLowering + ?Sized),
	native: &mir::NativeType,
	slot: &Ident,
) -> bool {
	lowering
		.lower_struct(&StructEnv::native_only(TypeId::default(), native))
		.is_ok_and(|ir| ir.ty.as_option().and_then(Type::ref_slot) == Some(slot))
}

pub fn check_ts_bool_with(
	lowering: &(impl StructLowering + ?Sized),
	types: &mir::TypeMap,
	native: &mir::NativeType,
	truthy: &Ident,
) -> Result<()> {
	let ir = lowering.lower_struct(&StructEnv::with_types(types, TypeId::default(), native))?;
	let Type::Sum {
		variants,
		repr: SumRepr::Tagged,
		..
	} = &ir.ty
	else {
		bail!("ts_bool needs a union of two variants without values");
	};
	ensure!(
		variants.len() == 2 && variants.iter().all(|v| v.payload.is_unit()),
		"ts_bool needs a union of two variants without values"
	);
	ensure!(
		variants.iter().any(|v| v.name == *truthy),
		"ts_bool names {truthy:?}, which is not a variant"
	);
	Ok(())
}

pub fn construct_with(
	lowering: &(impl StructLowering + ?Sized),
	cx: &LowerCx<JavaScript>,
	id: TypeId,
	native: &mir::NativeType,
	c: &Construction,
) -> Result<js::Tokens> {
	let ir = lowering.lower_struct(&StructEnv::full(cx.types, cx.elab.reg, id, native))?;
	construct_ir(cx, id, &ir, c)
}

pub fn construct_ir(
	cx: &LowerCx<JavaScript>,
	id: TypeId,
	ir: &StructIr,
	c: &Construction,
) -> Result<js::Tokens> {
	match &ir.ty {
		Type::Prim(Prim::String) => Ok(quote!($(quoted(reflect::string_of(c)?)))),
		Type::Prim(_) => bail!("{id:?} scalar construction is handled directly"),
		Type::Ref { .. } => {
			let Construction::Wrap(inner) = c else {
				bail!("{id:?} is constructed from its wrapped value, got {c:?}");
			};
			(cx.lower)(inner)
		}
		Type::Product(fields) if !ir.nominal && fields.is_empty() => Ok(quote!(null)),
		Type::Product(_) => {
			let Construction::Record(given) = c else {
				bail!("{id:?} is constructed from a record, got {c:?}");
			};
			let mut parts = Vec::with_capacity(given.len());
			for (n, e) in given {
				let value = (cx.lower)(e)?;
				let field = cx.names.field(id, n.as_str());
				parts.push(layout::field(&field, value));
			}
			Ok(layout::record(quote!(), parts))
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => bail!("{id:?} scalar construction is handled directly"),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => {
			let Construction::Wrap(inner) = c else {
				return Ok(quote!(null));
			};
			let raw = (cx.lower)(inner)?;
			Ok(match ir.ty.as_option() {
				Some(Type::Ref { slot, embed, .. }) => {
					wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
				}
				_ => raw,
			})
		}
		Type::Sum { variants, .. } if variants.is_empty() => {
			bail!("{} has no values", cx.types[id].name.readable_name())
		}
		Type::Sum { variants, repr, .. } => {
			let Construction::Variant(name, payload) = c else {
				bail!("{id:?} is constructed from a variant, got {c:?}");
			};
			if *repr == SumRepr::Tagged
				&& let Some(b) = cx.types.ts_bool(id, name.as_str())
			{
				return Ok(quote!($(b.to_string())));
			}
			let vdef = variants
				.iter()
				.find(|v| v.name == *name)
				.ok_or_else(|| anyhow!("{id:?} has no variant {name:?}"))?;
			let kind_str = cx.names.variant(id, vdef.name.as_str());
			if *repr == SumRepr::UntaggedTs {
				if vdef.payload.is_unit() {
					return Ok(quote!($(quoted(kind_str))));
				}
				let [expr] = payload.as_slice() else {
					bail!("untagged enum variant {name:?} expects 1 value");
				};
				return (cx.lower)(expr);
			}
			let mut fields = vec![quote!(kind: $(quoted(kind_str)))];
			lower_variant_fields(cx, id, &vdef.payload, payload, &mut fields)?;
			Ok(layout::record(quote!(), fields))
		}
		Type::Seq { elem, .. } => {
			if ir.ty.is_bytes() {
				return reflect::construct_bytes_js(c);
			}
			let arr = layout::array("[", list_items(cx, c)?);
			Ok(match elem.as_ref() {
				Type::Ref { id: elem_id, .. } => match typed_array(cx.names, *elem_id) {
					Some(ta) => quote!(new $ta($arr)),
					None => arr,
				},
				_ => arr,
			})
		}
		Type::Map { .. } => {
			let pairs = map_pairs(c)?
				.into_iter()
				.map(|(k, v)| Ok(layout::array("[", vec![(cx.lower)(k)?, (cx.lower)(v)?])))
				.collect::<Result<Vec<_>>>()?;
			Ok(quote!(new Map($(layout::array("[", pairs)))))
		}
	}
}

fn lower_variant_fields(
	cx: &LowerCx<JavaScript>,
	id: TypeId,
	payload_ty: &Type,
	exprs: &[Expr],
	out: &mut Vec<js::Tokens>,
) -> Result<()> {
	match payload_ty {
		Type::Product(fs) if fs.is_empty() => {
			ensure!(exprs.is_empty(), "unit variant takes no payloads");
			Ok(())
		}
		Type::Ref { slot, embed, .. } => {
			let [expr] = exprs else {
				bail!("expected 1 payload expression, got {}", exprs.len());
			};
			let val = wrap_slot(cx.names, id, slot.as_ref(), *embed, (cx.lower)(expr)?);
			out.push(quote!(value: $val));
			Ok(())
		}
		Type::Seq { elem, .. } => {
			let [expr] = exprs else {
				bail!("expected 1 list payload expression, got {}", exprs.len());
			};
			let Expr::List(items) = expr else {
				bail!("variant list payload expects a list");
			};
			let lowered = items
				.iter()
				.map(|e| (cx.lower)(e))
				.collect::<Result<Vec<_>>>()?;
			let arr = layout::array("[", lowered);
			let val = match elem.as_ref() {
				Type::Ref { id: elem_id, .. } => match typed_array(cx.names, *elem_id) {
					Some(ta) => quote!(new $ta($arr)),
					None => arr,
				},
				_ => arr,
			};
			out.push(quote!(value: $val));
			Ok(())
		}
		Type::Product(fs) => {
			let stored: Vec<_> = fs.iter().filter(|f| f.is_stored()).collect();
			ensure!(
				exprs.len() == stored.len(),
				"variant product expects {} payloads, got {}",
				stored.len(),
				exprs.len()
			);
			for (expr, f) in exprs.iter().zip(stored) {
				let label = f.name.as_ref().map_or("value", Ident::as_str);
				let raw = (cx.lower)(expr)?;
				let val = match &f.ty {
					Type::Ref { slot, embed, .. } => {
						wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
					}
					_ => raw,
				};
				out.push(quote!($label: $val));
			}
			Ok(())
		}
		other => bail!("unsupported variant payload type {other:?}"),
	}
}

pub fn cast_helper(
	cx: &LowerCx<JavaScript>,
	id: TypeId,
	helper: &str,
	value: js::Tokens,
) -> Result<js::Tokens> {
	Ok(quote!($(cx.names.item(id, helper))($value)))
}

pub fn declare_with(lowering: &(impl StructLowering + ?Sized), ctx: &TsCx) -> Result<js::Tokens> {
	declare_with_extra(lowering, ctx, |_| Ok(Vec::new()))
}

pub fn declare_with_extra(
	lowering: &(impl StructLowering + ?Sized),
	ctx: &TsCx,
	extra: impl FnOnce(&TsCx) -> Result<Vec<js::Tokens>>,
) -> Result<js::Tokens> {
	let ir = lowering.lower_struct(&StructEnv::full(
		ctx.core.types,
		ctx.core.elab.reg,
		ctx.core.id,
		ctx.core.native,
	))?;
	let names = ctx.core.names;
	let mut items: Vec<js::Tokens> = Vec::new();
	let args_struct = (ctx.code.args_struct)();
	if !args_struct.is_empty() {
		items.push(args_struct);
	}

	if ir.nominal {
		match &ir.ty {
			Type::Product(fields) => {
				let stored: Vec<js::Tokens> = fields
					.iter()
					.filter(|f| f.is_stored())
					.map(|f| {
						let fname = ctx
							.core
							.field(f.name.as_ref().map_or("_", Ident::as_str));
						if let Some(inner) = f.ty.as_option() {
							quote!($fname?: $(emit_ts_ty(names, ctx.core.id, inner));)
						} else {
							quote!($fname: $(emit_ts_ty(names, ctx.core.id, &f.ty));)
						}
					})
					.collect();
				items.push(quote!(export type Ty = $(layout::block(stored));));
			}
			Type::Sum {
				variants,
				repr: SumRepr::UntaggedTs,
				..
			} => {
				if variants.is_empty() {
					items.push(quote!(export type Ty = never;));
				} else {
					let union_parts: Vec<js::Tokens> = variants
						.iter()
						.map(|var| {
							if var.payload.is_unit() {
								quote!($(quoted(ctx.core.variant(var.name.as_str()))))
							} else {
								emit_ts_ty(names, ctx.core.id, &var.payload)
							}
						})
						.collect();
					items.push(quote!(export type Ty$(variant_union(union_parts))));
				}
			}
			Type::Sum {
				variants,
				repr: SumRepr::Tagged,
				..
			} => {
				if variants.is_empty() {
					items.push(quote!(export type Ty = never;));
				} else if ctx.core.types[ctx.core.id].ts_bool.is_some() {
					items.push(quote!(export type Ty = boolean;));
				} else {
					let mut union_parts = Vec::with_capacity(variants.len());
					for var in variants {
						let k = ctx.core.variant(var.name.as_str());
						let mut fields = vec![quote!(kind: $(quoted(k)))];
						match &var.payload {
							Type::Product(fs) if fs.is_empty() => {}
							Type::Product(fs) => {
								for f in fs.iter().filter(|f| f.is_stored()) {
									let label = f.name.as_ref().map_or("value", Ident::as_str);
									fields.push(
										quote!($label: $(emit_ts_ty(names, ctx.core.id, &f.ty))),
									);
								}
							}
							other => {
								fields.push(quote!(value: $(emit_ts_ty(names, ctx.core.id, other))));
							}
						}
						union_parts.push(object_type(fields));
					}
					items.push(quote!(export type Ty$(variant_union(union_parts))));
				}
			}
			_ => {
				items.push(quote!(export type Ty = $(emit_ts_ty(names, ctx.core.id, &ir.ty));));
			}
		}
	} else {
		items.push(quote!(export type Ty = $(emit_ts_ty(names, ctx.core.id, &ir.ty));));
	}

	for item in extra(ctx)? {
		if !item.is_empty() {
			items.push(item);
		}
	}

	Ok(layout::paragraphs(items))
}

fn map_pairs(c: &Construction) -> Result<Vec<(&Expr, &Expr)>> {
	let Construction::List(entries) = c else {
		bail!("map is constructed from a list, got {c:?}");
	};
	entries
		.iter()
		.map(|e| match e {
			Expr::List(pair) if pair.len() == 2 => Ok((&pair[0], &pair[1])),
			other => bail!("map entry should be a [key, value] pair, got {other:?}"),
		})
		.collect()
}
