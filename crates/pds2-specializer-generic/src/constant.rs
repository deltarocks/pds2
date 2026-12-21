use anyhow::{Result, anyhow, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::{
	CodecIr, CodecLowering, ConstructKind, IrExpr, LoweringCx, MirScope, SizeCx,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::{AstHir, NativeCx, RustCx, TsCx, VALUE, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct Const;

fn value_of<'c, L: Lang>(core: &NativeCx<'c, L>) -> Result<(&'c mir::Type, Tokens<L>)> {
	let value_use =
		specialization_use(core.native, VALUE).ok_or_else(|| anyhow!("const needs its `Value` type"))?;
	let value = core
		.native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "value")
		.map(|(_, e)| e)
		.ok_or_else(|| {
			anyhow!("const needs `value`, declared as `argument(value) => Value; body;`")
		})?;
	Ok((value_use, (core.lower)(value, false)?))
}

fn rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let (_, built) = value_of(&ctx.core)?;
	Ok(vec![quote! {
		pub fn value() -> Ty {
			$built
		}
	}])
}

fn ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let (_, built) = value_of(&ctx.core)?;
	Ok(vec![quote! {
		export function value(): Ty {
			return $built;
		}
	}])
}

impl StructLowering for Const {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let inner = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("const needs its `Value` type"))?
			.target;
		Ok(
			StructIr::alias(Type::ref_indirect(inner, Some(Ident::new(VALUE))))
				.with_inline(false),
		)
	}
}

pds2_core::delegate_rust_struct_ir!(Const, extra: rust_extra);
pds2_core::delegate_ts_struct_ir!(Const, extra: ts_extra);

impl CodecLowering for Const {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value_use = cx.specialization_use(VALUE)?;
		let mut enc = cx.block();
		cx.encode_use(
			&mut enc,
			value_use,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&MirScope::for_self(cx.id),
		)?;
		let mut dec = cx.block();
		let inner = cx.decode_use(&mut dec, "inner", value_use, &MirScope::empty())?;
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl AstHir for Const {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(ctx.body.is_empty(), "const does not accept a body");
		ensure!(
			ctx.args.iter().any(|(n, _)| n.as_str() == "value"),
			"const needs a `value:` argument"
		);
		Ok(vec![])
	}
}

pds2_core::delegate_rust_codec_ir!(Const);
pds2_core::delegate_ts_codec_ir!(Const);
