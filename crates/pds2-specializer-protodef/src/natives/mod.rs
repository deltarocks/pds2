mod array;
mod bitfield;
mod bitflags;
mod buffer;
mod map;
mod option;
mod pstring;

pub use array::Array;
pub use bitfield::Bitfield;
pub use bitflags::Bitflags;
pub use buffer::Buffer;
pub use map::MapP;
pub use option::OptionP;
pub use pstring::PString;

use anyhow::{Result, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::{IrExpr, LoweringCx, MirScope};
use pds2_core::hir::TypeId;
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::ts::int_as;
use pds2_core::specializer::{RustCx, TsCx, param_ty};

pub(super) fn virtual_size(ctx: &RustCx) -> rust::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			pub fn virtual_size$(ctx.lt())(value: &$(ctx.this())) -> $(ctx.core.names.ty(virt)) {
				value.len().try_into().unwrap_or_default()
			}
		},
		None => quote!(),
	}
}

pub(super) fn check_count_rust(ctx: &RustCx) -> Result<rust::Tokens> {
	let mismatch = &ctx.core.thrown("LengthMismatch")?;
	let presult = ctx.core.names.result();
	let count = ctx
		.core
		.params
		.iter()
		.find(|(n, _)| n.as_str() == "count")
		.map_or_else(|| quote!(usize), |(_, id)| param_ty(ctx, *id));
	Ok(quote! {
		pub fn check_count$(ctx.lt())(value: &$(ctx.this()), count: &$count) -> $presult<()> {
			if usize::try_from(*count).ok() != Some(value.len()) {
				return Err($mismatch {}.into());
			}
			Ok(())
		}
	})
}

pub(super) fn check_count_ts(ctx: &TsCx) -> Result<js::Tokens> {
	let mismatch = &ctx.core.names.item(ctx.core.thrown_id("LengthMismatch")?, "Error");
	Ok(quote! {
		export function check_count(value: Ty, count: number | bigint): void {
			if (Number(count) !== value.length) {
				throw new $mismatch();
			}
		}
	})
}

pub(super) fn virtual_size_ts(ctx: &TsCx) -> js::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			export function virtual_size(value: Ty): $(ctx.core.names.ty(virt)) {
				return $(int_as(ctx.core.names, virt, quote!(value.length)));
			}
		},
		None => quote!(),
	}
}

pub(super) fn lower_virtual_size(
	cx: &LoweringCx,
	base: IrExpr,
	id: TypeId,
	native: &mir::NativeType,
	name: &Ident,
) -> Result<IrExpr> {
	ensure!(
		name.as_str() == "size",
		"{} has no virtual field {name:?}",
		cx.name(id)
	);
	let len = IrExpr::Len(Box::new(base));
	if let Some((_, ty)) = native.virtual_fields.iter().find(|(n, _)| n == name) {
		return Ok(IrExpr::Coerce {
			val: Box::new(len),
			ty: ty.target,
		});
	}
	Ok(len)
}

pub(super) fn lower_count_arg(cx: &LoweringCx, scope: &MirScope) -> Result<IrExpr> {
	if let Some((_, e)) = cx
		.native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "count")
	{
		return Ok(IrExpr::AsInt(Box::new(cx.lower_mir(e, scope)?)));
	}
	if cx.types[cx.id]
		.params
		.iter()
		.any(|(n, _)| n.as_str() == "count")
	{
		return Ok(IrExpr::AsInt(Box::new(IrExpr::Param(Ident::new("count")))));
	}
	bail!("{} has no count argument", cx.name(cx.id))
}

