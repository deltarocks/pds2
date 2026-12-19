use anyhow::{Result, anyhow, bail};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use pds2_core::hir::TypeId;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{
	AstHir, CodecCx, FunctionCodegen, Names, NativeLayout, RustCx, RustRepr, RustWireCodec, SlotVisitor,
	StructCodegen, TsCx, TsDefault, TsWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

pub struct Throw;

fn error_type(native: &mir::NativeType) -> Result<TypeId> {
	Ok(use_of(native, "Error")?.target)
}

impl AstHir for Throw {}

impl NativeLayout for Throw {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl ValueModel for Throw {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		_value: &Expr,
	) -> Result<Construction> {
		bail!("{} has no values", cx.name(id))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Throw {
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		Some(quote!(::core::convert::Infallible))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		error_type(ctx.core.native)?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = ::core::convert::Infallible;
		})
	}
}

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

impl StructCodegen<JavaScript, TsDefault> for Throw {
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		Some(quote!(never))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		error_type(ctx.core.native)?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = never;
		})
	}
}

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

impl Encoder for Throw {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
	fn encode(&self, cx: &Encoding, v: &Val, _out: &mut Vec<u8>) -> Result<()> {
		bail!("{} has no values", cx.name(v.id))
	}
	fn decode(&self, cx: &Encoding, t: &Target, _input: &mut Input) -> Result<Construction> {
		let value = t
			.args
			.iter()
			.find(|(n, _)| n.as_str() == "value")
			.map(|(_, e)| e)
			.ok_or_else(|| anyhow!("{} takes the error it throws", cx.name(t.id)))?;
		let text = format!(
			"{}{}",
			cx.name(error_type(t.native)?),
			pds2_core::mir::test::shown(cx.elab, value)
		);
		*cx.elab.thrown.borrow_mut() = Some(value.clone());
		bail!("thrown {text}")
	}
}
