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
use pds2_core::codec::{IrExpr, LoweringCx, MirScope, SizeCx};
use pds2_core::generator::layout;
use pds2_core::hir::TypeId;
use pds2_core::lang::js;
use pds2_core::mir;
#[cfg(not(prefer_ir))]
use pds2_core::mir::Expr;
use pds2_core::specializer::ts::int_as;
use pds2_core::specializer::{RustCx, TsCx, param_ty, specialization_use};

pub(super) fn invalid(error: &str) -> rust::Tokens {
	quote!(.map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {})))
}

pub(super) fn overflow(ctx: &RustCx) -> Result<rust::Tokens> {
	Ok(quote!(.map_err(|_| $(ctx.core.thrown("LengthOverflow")?) {})))
}

pub(super) fn write_count(ctx: &RustCx, count: TypeId) -> Result<rust::Tokens> {
	let len = quote!(&_0.len().try_into()$(overflow(ctx)?)?);
	Ok(quote!($(layout::call(ctx.core.names.serialize(count), vec![len, quote!(output)]))?;))
}

pub(super) fn read_count(ctx: &RustCx, count: TypeId) -> rust::Tokens {
	let chain = layout::chain_at(
		quote!($(ctx.core.names.deserialize(count))(input)?),
		vec![quote!(.try_into()), quote!($(invalid("InvalidLength"))?)],
		quote!(;),
		layout::TAB + "let count: usize = ".len(),
	);
	quote!(let count: usize = $chain)
}

pub(super) fn arg_count() -> rust::Tokens {
	quote!(let count: usize = (*args.count).try_into()$(invalid("InvalidLength"))?;)
}

pub(super) fn count_size(ctx: &RustCx, count: TypeId) -> rust::Tokens {
	let mut args = vec![quote!(&_0.len().try_into().unwrap_or_default())];
	if ctx.core.names.sized_in_context(count) {
		args.push(quote!(context));
	}
	layout::call(ctx.core.names.size_of(count), args)
}

pub(super) fn check_size(ctx: &RustCx) -> Result<rust::Tokens> {
	Ok(match ctx.core.virtual_field("size") {
		Some(virt) if (ctx.code.virtual_used)("size") => {
			quote!(let _: $(ctx.core.names.ty(virt)) = _0.len().try_into()$(overflow(ctx)?)?;)
		}
		_ => quote!(),
	})
}

pub(super) fn virtual_size(ctx: &RustCx) -> rust::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			pub fn virtual_size$(ctx.lt())(_0: &$(ctx.this())) -> $(ctx.core.names.ty(virt)) {
				_0.len().try_into().unwrap_or_default()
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
		pub fn check_count$(ctx.lt())(_0: &$(ctx.this()), count: &$count) -> $presult<()> {
			if usize::try_from(*count).ok() != Some(_0.len()) {
				return Err($mismatch {}.into());
			}
			Ok(())
		}
	})
}

pub(super) fn check_count_ts(ctx: &TsCx) -> Result<js::Tokens> {
	let mismatch = &ctx.core.names.item(ctx.core.thrown_id("LengthMismatch")?, "Error");
	Ok(quote! {
		export function check_count(_0: Ty, count: number | bigint): void {
			if (Number(count) !== _0.length) {
				throw new $mismatch();
			}
		}
	})
}

pub(super) fn virtual_size_ts(ctx: &TsCx) -> js::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			export function virtual_size(_0: Ty): $(ctx.core.names.ty(virt)) {
				return $(int_as(ctx.core.names, virt, quote!(_0.length)));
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

pub(super) fn counted_min_size_ir(cx: &SizeCx, native: &mir::NativeType) -> usize {
	match native.specializer.as_ref().map(|(_, v)| v.as_str()) {
		Some("sized") => 0,
		_ => specialization_use(native, "Count").map_or(0, |c| cx.min_size(c.target)),
	}
}

#[cfg(not(prefer_ir))]
pub(crate) fn sized_count<'a>(types: &mir::TypeMap, ty: &'a mir::Type) -> Option<&'a Expr> {
	let mir::TypeKind::Native(n) = &types.0.get(&ty.target)?.kind else {
		return None;
	};
	match n
		.specializer
		.as_ref()
		.map(|(s, v)| (s.as_str(), v.as_str()))
	{
		Some(("buffer" | "array", "sized")) => {}
		_ => return None,
	}
	ty.args
		.iter()
		.find(|(n, _)| n.as_str() == "count")
		.map(|(_, e)| e)
}

#[cfg(not(prefer_ir))]
pub(crate) fn is_constant(e: &Expr) -> bool {
	let mut constant = true;
	e.walk(&mut |e| {
		if matches!(e, Expr::Field(_) | Expr::Var(..)) {
			constant = false;
		}
	});
	constant
}
