use anyhow::Result;
#[cfg(not(prefer_ir))]
use genco::lang::{Rust, rust};
#[cfg(not(prefer_ir))]
use genco::prelude::*;

use pds2_core::ast::Ident;
use pds2_core::codec::{CodecError, CodecIr, CodecLowering, IrExpr, LoweringCx, SizeCx};
use pds2_core::hir::TypeId;
#[cfg(not(prefer_ir))]
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::AstHir;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCx, RustRepr, RustWireCodec, TsCx, TsDefault, TsWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

pub struct Throw;

fn error_type(native: &mir::NativeType) -> Result<TypeId> {
	Ok(use_of(native, "Error")?.target)
}

impl AstHir for Throw {}

impl StructLowering for Throw {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			error_type(env.native)?;
		}
		Ok(StructIr::alias(Type::never()))
	}
}

pds2_core::delegate_layout_ir!(Throw);
pds2_core::delegate_value_model_ir!(Throw);
pds2_core::delegate_lean_struct_ir!(Throw);
pds2_core::delegate_rust_struct_ir!(Throw);
pds2_core::delegate_ts_struct_ir!(Throw);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Throw);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Throw {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let ctx = &ctx.of_codec::<C, R>();
		let value = &ctx.core.arg("value");
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, _output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				match *_0 {}
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(_input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				Err(::core::clone::Clone::clone(args.$value).into())
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				match *_0 {}
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Throw);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Throw {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let ctx = &ctx.of_codec::<C>();
		let error = error_type(ctx.core.native)?;
		let lowered = &ctx.core.arg("value");
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, _output: $poutput): void {
				return _0;
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(_input: $pinput))): Ty {
				throw new $(ctx.core.names.item(error, "Error"))($lowered);
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return _0;
			}
		})
	}
}

impl CodecLowering for Throw {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let err_ty = error_type(cx.native)?;
		let mut enc = cx.block();
		enc.fail(CodecError::message(format!("{} has no values", cx.name(cx.id))));
		let mut dec = cx.block();
		dec.fail(CodecError::thrown_value(
			err_ty,
			IrExpr::Param(Ident::new("value")),
		));
		Ok(cx.ir(enc.finish_unit(), dec.finish_unit()))
	}
}
