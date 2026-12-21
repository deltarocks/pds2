use anyhow::Result;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrExpr, LoweringCx, Op, SizeCx,
};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::AstHir;
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::pattern_arg;

#[derive(Clone, Copy)]
pub struct Fixed;

impl AstHir for Fixed {}

impl StructLowering for Fixed {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			pattern_arg(env.native, "bits")?;
		}
		Ok(StructIr::alias(Type::unit()).with_supports_view(false))
	}
}

impl CodecLowering for Fixed {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		pattern_arg(native, "bits").map_or(0, |b| b.len())
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let bits = pattern_arg(cx.native, "bits")?;
		let mut enc = cx.block();
		enc.do_(Op::WriteBitPattern(bits.to_ir()));
		let mut dec = cx.block();
		if let Ok(mismatch) = cx.thrown_id("FixedBitsMismatch") {
			let mut try_blk = dec.sub();
			try_blk.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
			dec.do_(Op::MapErr {
				body: try_blk.finish_unit(),
				match_runtime: "NoArmMatched",
				new_err: CodecError::thrown_unit(mismatch),
			});
		} else {
			dec.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
		}
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(vec![]),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Fixed);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Fixed);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::Result;
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
		TsDefault, TsWireCodec,
	};

	use super::Fixed;
	use crate::natives::no_view;
	use crate::pattern::pattern_arg;

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Fixed {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Fixed {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			no_view(ctx)?;
			let bits = pattern_arg(ctx.core.native, "bits")?;
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let p = &bits.literal();
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(bits.writer())(output, $p);
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
					if $(bits.acceptor())(input, $p)? {
						Ok(())
					} else {
						Err($(ctx.core.thrown("FixedBitsMismatch")?) {}.into())
					}
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$(bits.len().to_string())
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Fixed {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Fixed {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let bits = pattern_arg(ctx.core.native, "bits")?;
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let p = &bits.ts_literal();
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$(bits.ts_writer(ctx))(output, $p);
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					if ($(bits.ts_acceptor(ctx))(input, $p)) {
						return null;
					}
					throw new $(ctx.core.names.item(ctx.core.thrown_id("FixedBitsMismatch")?, "Error"))();
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return $(bits.len().to_string());
				}
			})
		}
	}
}
