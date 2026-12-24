use anyhow::{Context as _, Result, anyhow, bail};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use super::context::{LowerCx, RustCx};
use super::expr::Elaborator;
use super::traits::{Embed, Names, Scalar, SlotVisitor};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::mir;

pub const VALUE: &str = "Value";

pub fn specialization_use<'n>(native: &'n mir::NativeType, name: &str) -> Option<&'n mir::Type> {
	native
		.specialization
		.iter()
		.find(|(n, _)| n.as_str() == name)
		.map(|(_, t)| t)
}

pub fn visit_specialization(
	native: &mir::NativeType,
	name: &str,
	embed: Embed,
	v: &mut dyn SlotVisitor,
) {
	if let Some((n, t)) = native
		.specialization
		.iter()
		.find(|(n, _)| n.as_str() == name)
	{
		v.slot(n, t.target, embed);
	}
}

pub fn visit_fields(native: &mir::NativeType, embed: Embed, v: &mut dyn SlotVisitor) {
	for (n, t) in &native.fields {
		v.slot(n, t.target, embed);
	}
}

pub fn vec_of_value(native: &mir::NativeType, names: &dyn Names<Rust>) -> Option<rust::Tokens> {
	let value = specialization_use(native, VALUE)?.target;
	Some(quote!(Vec<$(names.ty(value))>))
}

pub fn byte_scalar(types: &mir::TypeMap, value: TypeId) -> Option<&'static str> {
	match crate::generator::common::scalar_of(types, value) {
		Some(Scalar::U8) => Some("u8"),
		Some(Scalar::I8) => Some("i8"),
		_ => None,
	}
}

pub fn view_vec(ctx: &RustCx, value: TypeId) -> rust::Tokens {
	let body = layout::chain(
		quote!(value),
		vec![
			quote!(.iter()),
			quote!(.map(|e| $(ctx.core.names.view_fn(value))(e))),
			quote!(.collect()),
		],
		quote!(),
	);
	quote! {
		pub fn view<'i>(value: &'i $(ctx.owned_this())) -> Ty<'i> {
			$body
		}
	}
}

pub fn into_view_vec(ctx: &RustCx, value: TypeId) -> rust::Tokens {
	ctx.into_view_fn(layout::chain(
		quote!(value),
		vec![
			quote!(.iter_mut()),
			quote!(.map(|e| $(ctx.core.names.into_view_fn(value))(e))),
			quote!(.collect()),
		],
		quote!(),
	))
}

/// A def param type for generated Args structs: uninferred (const-only usage) params
/// fall back to a plain integer.
pub fn param_ty(ctx: &RustCx, id: TypeId) -> rust::Tokens {
	if id.is_valid() {
		quote!($(ctx.core.names.ty(id)))
	} else {
		quote!(usize)
	}
}

pub fn list_value(
	cx: &Elaborator,
	id: TypeId,
	native: &mir::NativeType,
	value: &mir::Expr,
) -> Result<mir::Construction> {
	let mir::Expr::List(items) = value else {
		bail!("{} is written as a list `[...]`", cx.name(id));
	};
	let elem = specialization_use(native, VALUE)
		.ok_or_else(|| anyhow!("list without a value type"))?
		.target;
	let items = items
		.iter()
		.enumerate()
		.map(|(i, e)| {
			cx.coerce(e.clone(), elem)
				.with_context(|| format!("item {i}"))
		})
		.collect::<Result<_>>()?;
	Ok(mir::Construction::List(items))
}

pub fn list_items<L: Lang>(cx: &LowerCx<L>, c: &mir::Construction) -> Result<Vec<Tokens<L>>> {
	let mir::Construction::List(items) = c else {
		bail!("list is constructed from items, got {c:?}");
	};
	items.iter().map(|e| (cx.lower)(e)).collect()
}

pub fn construct_vec(cx: &LowerCx<Rust>, c: &mir::Construction) -> Result<rust::Tokens> {
	Ok(layout::array("vec![", list_items(cx, c)?))
}
