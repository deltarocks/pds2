use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use crate::ast::Ident;
use crate::generator::common::{DisplayPart, parse_display_template};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr};
use crate::specializer::reflect;
use crate::specializer::{
	Embed, LowerCx, Names, RustCx, ViewPolicy, byte_scalar, construct_vec, into_view_vec,
	list_items, view_vec,
};

use super::ir::{FloatWidth, Prim, SeqLen, StructEnv, StructIr, StructLowering, SumRepr, Type};
use super::layout::MAX_STACK_ARRAY;

fn wrap_slot(
	names: &dyn Names<Rust>,
	id: TypeId,
	slot: Option<&Ident>,
	embed: Embed,
	value: rust::Tokens,
) -> rust::Tokens {
	match (embed, slot) {
		(Embed::Boxable(_), Some(slot)) => names.slot_new(id, slot, value),
		_ => value,
	}
}

fn ref_rust_ty(
	names: &dyn Names<Rust>,
	id: TypeId,
	target: TypeId,
	slot: Option<&Ident>,
	embed: Embed,
) -> rust::Tokens {
	match (embed, slot) {
		(Embed::Boxable(_), Some(slot)) => names.slot_ty(id, slot, target),
		_ => names.ty(target),
	}
}

/// Emit a Rust type expression for `ty`.
fn mentions_lifetime(t: &rust::Tokens) -> bool {
	layout::text(t).contains("'i")
}

pub fn emit_rust_ty(
	names: &dyn Names<Rust>,
	id: TypeId,
	types: Option<&mir::TypeMap>,
	ty: &Type,
	view: bool,
	borrows_bytes: bool,
) -> rust::Tokens {
	match ty {
		Type::Prim(Prim::Int { scalar, .. }) => quote!($(scalar.rust_type())),
		Type::Prim(Prim::Float(FloatWidth::F32)) => quote!(f32),
		Type::Prim(Prim::Float(FloatWidth::F64)) => quote!(f64),
		Type::Prim(Prim::String) => {
			if view {
				quote!(&'i str)
			} else {
				quote!(String)
			}
		}
		Type::Ref {
			id: target,
			slot,
			embed,
		} => ref_rust_ty(names, id, *target, slot.as_ref(), *embed),
		Type::Product(fields) if fields.is_empty() => quote!(()),
		Type::Product(fields) => {
			let parts: Vec<rust::Tokens> = fields
				.iter()
				.filter(|f| f.is_stored())
				.map(|f| emit_rust_ty(names, id, types, &f.ty, view, borrows_bytes))
				.collect();
			quote!(($(for p in parts join(, ) => $p)))
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => quote!(bool),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => match ty.as_option() {
			Some(inner) => {
				let inner_ty = emit_rust_ty(names, id, types, inner, view, borrows_bytes);
				quote!(Option<$inner_ty>)
			}
			None => quote!(Option<()>),
		},
		Type::Sum { variants, .. } if variants.is_empty() => quote!(::core::convert::Infallible),
		Type::Sum {
			name: Some(group),
			variants,
			..
		} => {
			let borrows = view
				&& (variants.iter()).any(|v| {
					mentions_lifetime(&emit_rust_ty(names, id, types, &v.payload, view, borrows_bytes))
				});
			let group = names.member_type(id, group.as_str());
			match borrows {
				true => quote!($group<'i>),
				false => quote!($group),
			}
		}
		Type::Sum { .. } => quote!(::core::convert::Infallible),
		Type::Seq { elem, len } => {
			if ty.is_bytes() {
				return if view {
					quote!(&'i [u8])
				} else {
					quote!(Vec<u8>)
				};
			}
			let bytes = (view && borrows_bytes)
				.then(|| match elem.as_ref() {
					Type::Ref { id: elem_id, .. } => types.and_then(|t| byte_scalar(t, *elem_id)),
					_ => None,
				})
				.flatten();
			match (len, bytes) {
				(SeqLen::Dynamic, Some(b)) => quote!(&'i [$b]),
				(SeqLen::Dynamic, None) => {
					let elem_ty = emit_rust_ty(names, id, types, elem, view, borrows_bytes);
					quote!(Vec<$elem_ty>)
				}
				(SeqLen::Fixed(n), Some(b)) => quote!(&'i [$b; $(n.to_string())]),
				(SeqLen::Fixed(n), None) => {
					let elem_ty = emit_rust_ty(names, id, types, elem, view, borrows_bytes);
					if *n > MAX_STACK_ARRAY {
						quote!(Box<[$elem_ty; $(n.to_string())]>)
					} else {
						quote!([$elem_ty; $(n.to_string())])
					}
				}
			}
		}
		Type::Map { key, value } => {
			let k = emit_rust_ty(names, id, types, key, view, borrows_bytes);
			let v = emit_rust_ty(names, id, types, value, view, borrows_bytes);
			quote!($(rust::import("std::collections", "BTreeMap"))<$k, $v>)
		}
	}
}

pub fn inline_ty_with(
	lowering: &(impl StructLowering + ?Sized),
	id: TypeId,
	native: &mir::NativeType,
	names: &dyn Names<Rust>,
) -> Option<rust::Tokens> {
	let ir = lowering
		.lower_struct(&StructEnv::native_only(id, native))
		.ok()?;
	if !ir.inline || ir.nominal {
		return None;
	}
	Some(emit_rust_ty(names, id, None, &ir.ty, false, false))
}

pub fn view_borrows_with(
	lowering: &(impl StructLowering + ?Sized),
	types: &mir::TypeMap,
	native: &mir::NativeType,
) -> bool {
	let Ok(ir) = lowering.lower_struct(&StructEnv::with_types(types, TypeId::default(), native))
	else {
		return false;
	};
	match &ir.ty {
		Type::Prim(Prim::String) => true,
		Type::Seq { .. } if ir.ty.is_bytes() => true,
		Type::Seq { elem, .. } if lowering.view_borrows_bytes() => {
			matches!(elem.as_ref(), Type::Ref { id, .. } if byte_scalar(types, *id).is_some())
		}
		_ => false,
	}
}

pub fn view_take_with(lowering: &(impl StructLowering + ?Sized), native: &mir::NativeType) -> bool {
	let Ok(ir) = lowering.lower_struct(&StructEnv::native_only(TypeId::default(), native)) else {
		return false;
	};
	matches!(
		ir.ty,
		Type::Sum {
			repr: SumRepr::Option,
			..
		} | Type::Seq {
			len: SeqLen::Dynamic,
			..
		} | Type::Map { .. }
			| Type::Prim(Prim::String)
	)
}

pub fn view_heap_with(lowering: &(impl StructLowering + ?Sized), native: &mir::NativeType) -> bool {
	let Ok(ir) = lowering.lower_struct(&StructEnv::native_only(TypeId::default(), native)) else {
		return false;
	};
	match &ir.ty {
		Type::Seq {
			len: SeqLen::Dynamic,
			..
		}
		| Type::Map { .. }
		| Type::Prim(Prim::String) => true,
		Type::Sum {
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
			..
		} => variants
			.iter()
			.any(|v| matches!(v.payload, Type::Seq { .. })),
		_ => false,
	}
}

pub fn into_view_with(
	lowering: &(impl StructLowering + ?Sized),
	ctx: &RustCx,
) -> Result<Option<rust::Tokens>> {
	let ir = lowering.lower_struct(&StructEnv::full(
		ctx.core.types,
		ctx.core.elab.reg,
		ctx.core.id,
		ctx.core.native,
	))?;
	if !ir.supports_view {
		return Ok(None);
	}
	match &ir.ty {
		Type::Prim(Prim::String) => return Ok(Some(ctx.into_view_fn(quote!(value.as_str())))),
		Type::Seq { .. } if ir.ty.is_bytes() => {
			return Ok(Some(ctx.into_view_fn(quote!(value.as_slice()))));
		}
		_ => {}
	}
	if lowering.view_policy() != ViewPolicy::Composite {
		return Ok(None);
	}
	let names = ctx.core.names;
	match &ir.ty {
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => {
			let Some(Type::Ref {
				id: value,
				slot,
				embed,
			}) = ir.ty.as_option()
			else {
				return Ok(None);
			};
			let inner = wrap_slot(
				names,
				ctx.core.id,
				slot.as_ref(),
				*embed,
				quote!($(names.into_view_fn(*value))(v)),
			);
			Ok(Some(ctx.into_view_fn(quote!(value.as_mut().map(|v| $inner)))))
		}
		Type::Seq { elem, len } => {
			let Type::Ref { id: elem, .. } = elem.as_ref() else {
				return Ok(None);
			};
			let bytes = lowering
				.view_borrows_bytes()
				.then(|| byte_scalar(ctx.core.types, *elem))
				.flatten();
			match len {
				SeqLen::Dynamic => {
					if bytes.is_some() {
						Ok(Some(ctx.into_view_fn(quote!(value.as_slice()))))
					} else {
						Ok(Some(into_view_vec(ctx, *elem)))
					}
				}
				SeqLen::Fixed(n) => {
					let boxed = *n > MAX_STACK_ARRAY;
					let body = match (bytes, *n, boxed) {
						(Some(_), _, true) => quote!(value.as_ref()),
						(Some(_), _, false) => quote!(&*value),
						(None, 0, _) => quote!([]),
						(None, n, true) => quote! {
							let mut out = Vec::with_capacity($(n.to_string()));
							for e in value.iter_mut() {
								out.push($(names.into_view_fn(*elem))(e));
							}
							out.into_boxed_slice().try_into().ok().expect("exact length")
						},
						(None, _, false) => quote! {
							value.each_mut().map(|e| $(names.into_view_fn(*elem))(e))
						},
					};
					Ok(Some(ctx.into_view_fn(body)))
				}
			}
		}
		Type::Product(fields) if ir.nominal => {
			let mut parts = Vec::new();
			for f in fields.iter().filter(|f| f.is_stored()) {
				let Some(fname) = &f.name else {
					return Ok(None);
				};
				let Type::Ref {
					id: fty,
					slot,
					embed,
				} = &f.ty
				else {
					return Ok(None);
				};
				let name = ctx.core.field(fname.as_str());
				let v = wrap_slot(
					names,
					ctx.core.id,
					slot.as_ref(),
					*embed,
					quote!($(names.into_view_fn(*fty))(&mut value.$(&name))),
				);
				parts.push(layout::field(&name, v));
			}
			Ok(Some(
				ctx.into_view_fn(layout::record(ctx.into_path(), parts)),
			))
		}
		Type::Sum {
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
			..
		} if ir.nominal => {
			let owned = &ctx.owned_this();
			let path = &ctx.into_path();
			let mut arms = Vec::with_capacity(variants.len());
			for var in variants {
				let v = names.variant(ctx.core.id, var.name.as_str());
				match &var.payload {
					Type::Product(fs) if fs.is_empty() => {
						arms.push(quote!($owned::$(&v) => $path::$(&v),));
					}
					Type::Ref {
						id: pty,
						slot,
						embed,
					} => {
						let converted = wrap_slot(
							names,
							ctx.core.id,
							slot.as_ref(),
							*embed,
							quote!($(names.into_view_fn(*pty))(__v)),
						);
						arms.push(layout::arm(
							quote!($owned::$(&v)(__v)),
							vec![],
							quote!($path::$(&v)($converted)),
							2,
						));
					}
					Type::Seq { .. } => {
						arms.push(layout::arm(
							quote!($owned::$(&v)(__v)),
							vec![],
							quote!($path::$(&v)(::core::mem::take(__v))),
							2,
						));
					}
					Type::Product(fs) => {
						let mut binds = Vec::with_capacity(fs.len());
						let mut args = Vec::with_capacity(fs.len());
						for (i, f) in fs.iter().filter(|f| f.is_stored()).enumerate() {
							let bind = tuple_bind_name(f.name.as_ref(), i);
							let Type::Ref {
								id: fty,
								slot,
								embed,
							} = &f.ty
							else {
								bail!("unsupported enum tuple payload {:?}", f.ty);
							};
							let converted = wrap_slot(
								names,
								ctx.core.id,
								slot.as_ref(),
								*embed,
								quote!($(names.into_view_fn(*fty))($(&bind))),
							);
							binds.push(quote!($bind));
							args.push(converted);
						}
						arms.push(layout::arm(
							quote!($owned::$(&v)($(for b in binds join(, ) => $b))),
							vec![],
							layout::call(quote!($path::$(&v)), args),
							2,
						));
					}
					other => bail!("unsupported enum variant {:?} payload {other:?}", var.name),
				}
			}
			let head = if arms.is_empty() {
				quote!(match *value)
			} else {
				quote!(match value)
			};
			Ok(Some(ctx.into_view_fn(quote!($head $(layout::block(arms))))))
		}
		_ => Ok(None),
	}
}

fn tuple_bind_name(name: Option<&Ident>, index: usize) -> String {
	match name.map(Ident::as_str) {
		Some("tag") => "__t".to_owned(),
		Some("value") => "__v".to_owned(),
		_ => format!("__v{index}"),
	}
}

pub fn construct_with(
	lowering: &(impl StructLowering + ?Sized),
	cx: &LowerCx<Rust>,
	id: TypeId,
	native: &mir::NativeType,
	c: &Construction,
) -> Result<rust::Tokens> {
	let ir = lowering.lower_struct(&StructEnv::full(cx.types, cx.elab.reg, id, native))?;
	construct_ir(cx, id, &ir, c)
}

pub fn construct_ir(
	cx: &LowerCx<Rust>,
	id: TypeId,
	ir: &StructIr,
	c: &Construction,
) -> Result<rust::Tokens> {
	match &ir.ty {
		Type::Prim(Prim::String) => Ok(quote!(String::from($(quoted(reflect::string_of(c)?))))),
		Type::Prim(_) => bail!("{id:?} scalar construction is handled directly"),
		Type::Ref { .. } => {
			let Construction::Wrap(inner) = c else {
				bail!("{id:?} is constructed from its wrapped value, got {c:?}");
			};
			(cx.lower)(inner)
		}
		Type::Product(fields) if !ir.nominal && fields.is_empty() => Ok(quote!(())),
		Type::Product(fields) => {
			let Construction::Record(given) = c else {
				bail!("{id:?} is constructed from a record, got {c:?}");
			};
			let stored: Vec<_> = fields.iter().filter(|f| f.is_stored()).collect();
			let has_opt = stored.iter().any(|f| f.ty.as_option().is_some());
			let mut parts = Vec::with_capacity(stored.len());
			if has_opt {
				for f in &stored {
					let Some(fname) = &f.name else {
						bail!("{id:?} has unnamed product field");
					};
					let field = cx.names.field(id, fname.as_str());
					let value = match (
						given.iter().find(|(n, _)| n == fname),
						f.ty.as_option(),
					) {
						(Some((_, e)), Some(inner)) => {
							let raw = (cx.lower)(e)?;
							let v = match inner {
								Type::Ref { slot, embed, .. } => {
									wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
								}
								_ => raw,
							};
							quote!(Some($v))
						}
						(None, Some(_)) => quote!(None),
						(Some((_, e)), None) => {
							let raw = (cx.lower)(e)?;
							match &f.ty {
								Type::Ref { slot, embed, .. } => {
									wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
								}
								_ => raw,
							}
						}
						(None, None) => bail!("field {fname:?} has no value"),
					};
					parts.push(layout::field(&field, value));
				}
			} else {
				for (n, e) in given {
					let raw = (cx.lower)(e)?;
					let value = match stored.iter().find(|f| f.name.as_ref() == Some(n)) {
						Some(f) => match &f.ty {
							Type::Ref { slot, embed, .. } => {
								wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
							}
							_ => raw,
						},
						None => cx.names.slot_new(id, n, raw),
					};
					parts.push(layout::field(&cx.names.field(id, n.as_str()), value));
				}
			}
			Ok(layout::record(cx.names.ty(id), parts))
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
				return Ok(quote!(None));
			};
			let raw = (cx.lower)(inner)?;
			let value = match ir.ty.as_option() {
				Some(Type::Ref { slot, embed, .. }) => {
					wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
				}
				_ => raw,
			};
			Ok(quote!(Some($value)))
		}
		Type::Sum { variants, .. } if variants.is_empty() => {
			bail!("{} has no values", cx.types[id].name.readable_name())
		}
		Type::Sum { variants, .. } => {
			let Construction::Variant(name, payload) = c else {
				bail!("{id:?} is constructed from a variant, got {c:?}");
			};
			let vdef = variants
				.iter()
				.find(|v| v.name == *name)
				.ok_or_else(|| anyhow!("{id:?} has no variant {name:?}"))?;
			let vname = cx.names.variant(id, vdef.name.as_str());
			let path = quote!($(cx.names.ty(id))::$vname);
			let lowered = lower_variant_payloads(cx, id, &vdef.payload, payload)?;
			Ok(if lowered.is_empty() {
				path
			} else {
				layout::call(path, lowered)
			})
		}
		Type::Seq { len, .. } => {
			if ir.ty.is_bytes() {
				return reflect::construct_bytes_rust(c);
			}
			match len {
				SeqLen::Dynamic => construct_vec(cx, c),
				SeqLen::Fixed(n) => {
					let arr = layout::array("[", list_items(cx, c)?);
					if *n > MAX_STACK_ARRAY {
						Ok(quote!(Box::new($arr)))
					} else {
						Ok(arr)
					}
				}
			}
		}
		Type::Map { .. } => {
			let pairs = map_pairs(c)?
				.into_iter()
				.map(|(k, v)| {
					Ok(layout::delimited(
						"(",
						vec![(cx.lower)(k)?, (cx.lower)(v)?],
						")",
						60,
					))
				})
				.collect::<Result<Vec<_>>>()?;
			Ok(layout::call(
				quote!($(rust::import("std::collections", "BTreeMap"))::from),
				vec![layout::array("[", pairs)],
			))
		}
	}
}

fn lower_variant_payloads(
	cx: &LowerCx<Rust>,
	id: TypeId,
	payload_ty: &Type,
	exprs: &[Expr],
) -> Result<Vec<rust::Tokens>> {
	match payload_ty {
		Type::Product(fs) if fs.is_empty() => Ok(vec![]),
		Type::Ref { slot, embed, .. } => {
			let [expr] = exprs else {
				bail!("expected 1 payload expression, got {}", exprs.len());
			};
			let raw = (cx.lower)(expr)?;
			Ok(vec![wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)])
		}
		Type::Seq { .. } => {
			let [expr] = exprs else {
				bail!("expected 1 list payload expression, got {}", exprs.len());
			};
			let Expr::List(items) = expr else {
				bail!("variant list payload expects a list");
			};
			let elems = items
				.iter()
				.map(|e| (cx.lower)(e))
				.collect::<Result<Vec<_>>>()?;
			Ok(vec![layout::array("vec![", elems)])
		}
		Type::Product(fs) => {
			let stored: Vec<_> = fs.iter().filter(|f| f.is_stored()).collect();
			ensure!(
				exprs.len() == stored.len(),
				"variant product expects {} payloads, got {}",
				stored.len(),
				exprs.len()
			);
			let mut out = Vec::with_capacity(stored.len());
			for (expr, f) in exprs.iter().zip(stored) {
				let raw = (cx.lower)(expr)?;
				let v = match &f.ty {
					Type::Ref { slot, embed, .. } => {
						wrap_slot(cx.names, id, slot.as_ref(), *embed, raw)
					}
					_ => raw,
				};
				out.push(v);
			}
			Ok(out)
		}
		other => bail!("unsupported variant payload type {other:?}"),
	}
}

pub fn cast_helper(
	cx: &LowerCx<Rust>,
	id: TypeId,
	helper: &str,
	value: rust::Tokens,
) -> Result<rust::Tokens> {
	Ok(quote!($(cx.names.item(id, helper))($value)))
}

pub fn declare_with(lowering: &(impl StructLowering + ?Sized), ctx: &RustCx) -> Result<rust::Tokens> {
	declare_with_extra(lowering, ctx, |_| Ok(Vec::new()))
}

pub fn declare_with_extra(
	lowering: &(impl StructLowering + ?Sized),
	ctx: &RustCx,
	extra: impl FnOnce(&RustCx) -> Result<Vec<rust::Tokens>>,
) -> Result<rust::Tokens> {
	let ir = lowering.lower_struct(&StructEnv::full(
		ctx.core.types,
		ctx.core.elab.reg,
		ctx.core.id,
		ctx.core.native,
	))?;
	if !ir.supports_view {
		ensure!(
			!ctx.view,
			"{} has no view representation",
			ctx.core.types[ctx.core.id].name.readable_name()
		);
	}
	let this = &ctx.this();
	let owned = &ctx.owned_this();
	let names = ctx.core.names;
	let borrows_bytes = lowering.view_borrows_bytes();

	let mut items: Vec<rust::Tokens> = Vec::new();
	let args_struct = (ctx.code.args_struct)();
	if !args_struct.is_empty() {
		items.push(args_struct);
	}

	if ir.nominal {
		match &ir.ty {
			Type::Product(fields) => {
				let mut decls = Vec::with_capacity(fields.len());
				let mut hoisted: Vec<(&Ident, &[super::ir::Variant])> = Vec::new();
				for f in fields {
					if f.is_stored() {
						let fname = ctx
							.core
							.field(f.name.as_ref().map_or("_", Ident::as_str));
						let fty = emit_rust_ty(
							names,
							ctx.core.id,
							Some(ctx.core.types),
							&f.ty,
							ctx.view,
							borrows_bytes,
						);
						decls.push(quote!(pub $fname: $fty,));
						collect_hoisted_sums(&f.ty, &mut hoisted);
					} else if let Some(name) = &f.name {
						decls.push(quote!($(format!("// {} - virtual field", name.as_str()))));
					}
				}
				let def = &ctx.core.types[ctx.core.id];
				let is_error = def.error && !ctx.view;
				let derive = ctx.derive_with(ir.derive_default, is_error);
				let error_attr = if is_error {
					let field_names: Vec<(String, String)> = fields
						.iter()
						.filter(|f| f.is_stored())
						.filter_map(|f| {
							let pds = f.name.as_ref()?.as_str().to_owned();
							let rust = ctx.core.field(&pds);
							Some((pds, rust))
						})
						.collect();
					Some(
						thiserror_attr(
							def.name.item.as_str(),
							&field_names,
							def.error_display.as_deref(),
						)
						.with_context(|| format!("in error {}", def.name.readable_name()))?,
					)
				} else {
					None
				};
				items.push(quote! {
					$derive
					$(if let Some(attr) = error_attr => $attr$['\r'])pub struct $(ctx.nominal()) $(layout::block(decls))
				});
				for (group, variants) in hoisted {
					let vdecls = variants
						.iter()
						.map(|v| {
							let vname = ctx.core.variant(v.name.as_str());
							emit_variant_decl(names, ctx, &vname, &v.payload, borrows_bytes)
						})
						.collect::<Result<Vec<_>>>()?;
					let lifetime = match vdecls.iter().any(mentions_lifetime) {
						true => quote!(<'i>),
						false => quote!(),
					};
					items.push(quote! {
						#[derive(Debug, Clone, PartialEq)]
						pub enum $(ctx.core.member_type(group.as_str()))$lifetime $(layout::block(vdecls))
					});
				}
			}
			Type::Sum {
				variants,
				repr: SumRepr::Tagged | SumRepr::UntaggedTs,
				..
			} => {
				let vdecls = variants
					.iter()
					.map(|v| {
						let vname = ctx.core.variant(v.name.as_str());
						emit_variant_decl(names, ctx, &vname, &v.payload, borrows_bytes)
					})
					.collect::<Result<Vec<_>>>()?;
				items.push(quote! {
					$(ctx.derive())
					pub enum $(ctx.nominal()) $(layout::block(vdecls))
				});
			}
			_ => {
				let rhs = emit_rust_ty(
					names,
					ctx.core.id,
					Some(ctx.core.types),
					&ir.ty,
					ctx.view,
					borrows_bytes,
				);
				items.push(quote!(pub type $this = $rhs;));
			}
		}
	} else {
		let rhs = emit_rust_ty(
			names,
			ctx.core.id,
			Some(ctx.core.types),
			&ir.ty,
			ctx.view,
			borrows_bytes,
		);
		items.push(quote!(pub type $this = $rhs;));
	}

	for item in extra(ctx)? {
		if !item.is_empty() {
			items.push(item);
		}
	}

	if ctx.converts
		&& let Some(view_fn) = emit_view_fn(ctx, &ir, owned, borrows_bytes)?
	{
		items.push(view_fn);
	}

	Ok(layout::paragraphs(items))
}

fn thiserror_attr(
	error_name: &str,
	fields: &[(String, String)],
	display: Option<&str>,
) -> Result<rust::Tokens> {
	let pds_names: Vec<String> = fields.iter().map(|(pds, _)| pds.clone()).collect();
	let mut fmt_str = String::new();
	let mut extra_args: Vec<rust::Tokens> = Vec::new();
	fn push_field(
		fmt_str: &mut String,
		extra_args: &mut Vec<rust::Tokens>,
		rust_name: &str,
		debug: bool,
	) {
		if rust_name.starts_with("r#") {
			fmt_str.push_str(if debug { "{:?}" } else { "{}" });
			extra_args.push(quote!(.$rust_name));
		} else if debug {
			fmt_str.push_str(&format!("{{{rust_name}:?}}"));
		} else {
			fmt_str.push_str(&format!("{{{rust_name}}}"));
		}
	}
	if let Some(template) = display {
		let parts = parse_display_template(template, &pds_names)?;
		for part in parts {
			match part {
				DisplayPart::Literal(s) => {
					for ch in s.chars() {
						match ch {
							'{' => fmt_str.push_str("{{"),
							'}' => fmt_str.push_str("}}"),
							c => fmt_str.push(c),
						}
					}
				}
				DisplayPart::Field { name, debug } => {
					let rust_name = &fields
						.iter()
						.find(|(pds, _)| pds == &name)
						.expect("validated by parse_display_template")
						.1;
					push_field(&mut fmt_str, &mut extra_args, rust_name, debug);
				}
			}
		}
	} else if fields.is_empty() {
		fmt_str.push_str(error_name);
	} else {
		fmt_str.push_str(error_name);
		fmt_str.push('(');
		for (i, (pds, rust_name)) in fields.iter().enumerate() {
			if i > 0 {
				fmt_str.push_str(", ");
			}
			fmt_str.push_str(pds);
			fmt_str.push('=');
			push_field(&mut fmt_str, &mut extra_args, rust_name, true);
		}
		fmt_str.push(')');
	}
	if extra_args.is_empty() {
		Ok(quote!(#[error($(quoted(fmt_str.as_str())))]))
	} else {
		Ok(quote!(#[error($(quoted(fmt_str.as_str())), $(for a in extra_args join (, ) => $a))]))
	}
}

fn emit_variant_decl(
	names: &dyn Names<Rust>,
	ctx: &RustCx,
	vname: &str,
	payload: &Type,
	borrows_bytes: bool,
) -> Result<rust::Tokens> {
	match payload {
		Type::Product(fs) if fs.is_empty() => Ok(quote!($vname,)),
		Type::Product(fs) => {
			let tys: Vec<rust::Tokens> = fs
				.iter()
				.filter(|f| f.is_stored())
				.map(|f| {
					emit_rust_ty(
						names,
						ctx.core.id,
						Some(ctx.core.types),
						&f.ty,
						ctx.view,
						borrows_bytes,
					)
				})
				.collect();
			Ok(quote!($vname($(for t in tys join(, ) => $t)),))
		}
		other => {
			let pty = emit_rust_ty(
				names,
				ctx.core.id,
				Some(ctx.core.types),
				other,
				ctx.view,
				borrows_bytes,
			);
			Ok(quote!($vname($pty),))
		}
	}
}

fn collect_hoisted_sums<'a>(ty: &'a Type, out: &mut Vec<(&'a Ident, &'a [super::ir::Variant])>) {
	match ty {
		Type::Sum {
			name: Some(group),
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
		} => {
			if !out.iter().any(|(g, _)| *g == group) {
				out.push((group, variants.as_slice()));
			}
		}
		Type::Sum {
			variants,
			repr: SumRepr::Option,
			..
		} => {
			for v in variants {
				collect_hoisted_sums(&v.payload, out);
			}
		}
		Type::Seq { elem, .. } => collect_hoisted_sums(elem, out),
		_ => {}
	}
}

fn emit_view_fn(
	ctx: &RustCx,
	ir: &StructIr,
	owned: &rust::Tokens,
	borrows_bytes: bool,
) -> Result<Option<rust::Tokens>> {
	let names = ctx.core.names;
	match &ir.ty {
		Type::Prim(Prim::String) => Ok(Some(quote! {
			pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
				value.as_str()
			}
		})),
		Type::Seq { .. } if ir.ty.is_bytes() => Ok(Some(quote! {
			pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
				value.as_slice()
			}
		})),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => {
			let Some(Type::Ref {
				id: value,
				slot,
				embed,
			}) = ir.ty.as_option()
			else {
				return Ok(None);
			};
			let view_value = wrap_slot(
				names,
				ctx.core.id,
				slot.as_ref(),
				*embed,
				quote!($(names.view_fn(*value))(v)),
			);
			Ok(Some(quote! {
				pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
					value.as_ref().map(|v| $view_value)
				}
			}))
		}
		Type::Seq { elem, len } => {
			let Type::Ref { id: elem, .. } = elem.as_ref() else {
				return Ok(None);
			};
			let bytes = (borrows_bytes && ctx.view)
				.then(|| byte_scalar(ctx.core.types, *elem))
				.flatten();
			match len {
				SeqLen::Dynamic => {
					if bytes.is_some() {
						Ok(Some(quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								value.as_slice()
							}
						}))
					} else {
						Ok(Some(view_vec(ctx, *elem)))
					}
				}
				SeqLen::Fixed(n) => {
					let boxed = *n > MAX_STACK_ARRAY;
					let adapter = match (bytes, *n, boxed) {
						(Some(_), _, true) => quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								value.as_ref()
							}
						},
						(Some(_), _, false) => quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								value
							}
						},
						(None, 0, _) => quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								[]
							}
						},
						(None, n, true) => quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								let mut out = Vec::with_capacity($(n.to_string()));
								for e in value.iter() {
									out.push($(names.view_fn(*elem))(e));
								}
								out.into_boxed_slice().try_into().ok().expect("exact length")
							}
						},
						(None, _, false) => quote! {
							pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
								::core::array::from_fn(|i| $(names.view_fn(*elem))(&value[i]))
							}
						},
					};
					Ok(Some(adapter))
				}
			}
		}
		Type::Product(fields) if ir.nominal => {
			let mut view_fields = Vec::new();
			for f in fields.iter().filter(|f| f.is_stored()) {
				let Some(fname) = &f.name else {
					return Ok(None);
				};
				let name = ctx.core.field(fname.as_str());
				let viewed = |ty: &Type, from: rust::Tokens| match ty {
					Type::Ref {
						id: fty,
						slot,
						embed,
					} => {
						let boxed = slot.as_ref().is_some_and(|slot| names.boxed(ctx.core.id, slot));
						let from = match boxed && layout::text(&from) == "v" {
							true => quote!(&**v),
							false => from,
						};
						let v = quote!($(names.view_fn(*fty))($from));
						Some(wrap_slot(names, ctx.core.id, slot.as_ref(), *embed, v))
					}
					_ => None,
				};
				let place = quote!(value.$(&name));
				let v = match &f.ty {
					ty @ Type::Ref { .. } => viewed(ty, quote!(&$place)),
					Type::Seq {
						elem,
						len: SeqLen::Dynamic,
					} => viewed(elem, quote!(v))
						.map(|v| quote!($place.iter().map(|v| $v).collect())),
					ty => match ty.as_option() {
						Some(Type::Sum {
							name: Some(group),
							variants,
							..
						}) => {
							let group = &ctx.core.member_type(group.as_str());
							let owned = &names.owned_item(ctx.core.id, group);
							(variants.iter())
								.map(|v| {
									let variant = ctx.core.variant(v.name.as_str());
									let value = viewed(&v.payload, quote!(v))?;
									Some(quote!($owned::$(&variant)(v) => $group::$variant($value),))
								})
								.collect::<Option<Vec<_>>>()
								.map(|arms| {
									quote!($place.as_ref().map(|v| match v $(layout::block(arms))))
								})
						}
						Some(inner) => viewed(inner, quote!(v))
							.map(|v| quote!($place.as_ref().map(|v| $v))),
						None => None,
					},
				};
				let Some(v) = v else {
					return Ok(None);
				};
				view_fields.push(layout::field(&name, v));
			}
			Ok(Some(quote! {
				pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
					$(layout::record(quote!(Ty), view_fields))
				}
			}))
		}
		Type::Sum {
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
			..
		} if ir.nominal => {
			let arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 2);
			let mut view_arms = Vec::with_capacity(variants.len());
			for var in variants {
				let v = names.variant(ctx.core.id, var.name.as_str());
				match &var.payload {
					Type::Product(fs) if fs.is_empty() => {
						view_arms.push(arm(quote!($owned::$(&v)), quote!(Ty::$(&v))));
					}
					Type::Ref {
						id: pty,
						slot,
						embed,
					} => {
						let view_val = wrap_slot(
							names,
							ctx.core.id,
							slot.as_ref(),
							*embed,
							quote!($(names.view_fn(*pty))(__v)),
						);
						view_arms.push(arm(
							quote!($owned::$(&v)(__v)),
							quote!(Ty::$(&v)($view_val)),
						));
					}
					Type::Seq { .. } => {
						view_arms.push(arm(
							quote!($owned::$(&v)(__v)),
							quote!(Ty::$(&v)(__v.clone())),
						));
					}
					Type::Product(fs) => {
						let mut binds = Vec::with_capacity(fs.len());
						let mut args = Vec::with_capacity(fs.len());
						for (i, f) in fs.iter().filter(|f| f.is_stored()).enumerate() {
							let bind = tuple_bind_name(f.name.as_ref(), i);
							let Type::Ref {
								id: fty,
								slot,
								embed,
							} = &f.ty
							else {
								bail!("unsupported enum tuple payload {:?}", f.ty);
							};
							let view_val = wrap_slot(
								names,
								ctx.core.id,
								slot.as_ref(),
								*embed,
								quote!($(names.view_fn(*fty))($(&bind))),
							);
							binds.push(quote!($bind));
							args.push(view_val);
						}
						view_arms.push(arm(
							quote!($owned::$(&v)($(for b in binds join(, ) => $b))),
							layout::call(quote!(Ty::$(&v)), args),
						));
					}
					other => bail!("unsupported enum variant {:?} payload {other:?}", var.name),
				}
			}
			let match_head = if view_arms.is_empty() {
				quote!(match *value)
			} else {
				quote!(match value)
			};
			Ok(Some(quote! {
				pub fn view<'i>(value: &'i $owned) -> Ty<'i> {
					$match_head $(layout::block(view_arms))
				}
			}))
		}
		_ => Ok(None),
	}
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
