use anyhow::{Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use pds2_core::ast::Ident;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{
	AstHir, CodecCx, Embed, FunctionCodegen, LowerCx, StructCodegen, TsCx, NativeCx, NativeLayout,
	SlotVisitor, VALUE, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx, TsDefault, TsWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

pub struct Const;

fn value_of<'c, L: Lang>(core: &NativeCx<'c, L>) -> Result<(&'c mir::Type, Tokens<L>)> {
	let value_use = pds2_core::specializer::specialization_use(core.native, VALUE)
		.ok_or_else(|| anyhow!("const needs its `Value` type"))?;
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

fn inner(c: &Construction) -> Result<&Expr> {
	match c {
		Construction::Wrap(e) => Ok(e),
		c => bail!("const is constructed from its value, got {c:?}"),
	}
}

impl ValueModel for Const {
	fn construct(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let ty = pds2_core::specializer::specialization_use(native, VALUE)
			.ok_or_else(|| anyhow!("const needs its `Value` type"))?
			.target;
		Ok(Construction::Wrap(Box::new(cx.coerce(value.clone(), ty)?)))
	}
}

impl Encoder for Const {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		pds2_core::specializer::specialization_use(native, VALUE)
			.map_or(0, |v| cx.min_size(v.target))
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let value_use = pds2_core::specializer::specialization_use(v.native, VALUE)
			.ok_or_else(|| anyhow!("const needs its `Value` type"))?;
		cx.encode_use(value_use, inner(v.c)?, &v.scope(), out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let value_use = pds2_core::specializer::specialization_use(t.native, VALUE)
			.ok_or_else(|| anyhow!("const needs its `Value` type"))?;
		Ok(Construction::Wrap(Box::new(cx.decode_use(
			value_use,
			&t.scope(),
			input,
		)?)))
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

impl NativeLayout for Const {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		pds2_core::specializer::visit_specialization(native, VALUE, Embed::Indirect, v);
	}
}

impl Const {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let (value_use, built) = value_of(&ctx.core)?;
		let ty = value_use.target;
		let names = ctx.core.names;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $(names.ty(ty));

			pub fn value() -> Ty {
				$built
			}
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let (value_use, _) = value_of(&ctx.core)?;
		let ty = value_use.target;
		let names = ctx.core.names;
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(names.serialize(ty))(_0, output)
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				$(ctx.deserialize_call(value_use))
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(names.sized(ty, quote!(_0)))
			}
		})
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Const {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Const {
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		(cx.lower)(inner(c)?)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Const {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Const {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let (value_use, built) = value_of(&ctx.core)?;
		let ty = value_use.target;
		let names = ctx.core.names;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(names.ty(ty));

			export function value(): Ty {
				return $built;
			}
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let (value_use, _) = value_of(&ctx.core)?;
		let ty = value_use.target;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(names.serialize(ty))(_0, output);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				return $(ctx.deserialize_call(value_use));
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $(names.sized(ty, quote!(_0)));
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Const {
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		(cx.lower)(inner(c)?)
	}
}
