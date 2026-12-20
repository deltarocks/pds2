#[cfg(not(prefer_ir))]
use anyhow::{Context as _, Result};
#[cfg(not(prefer_ir))]
use genco::prelude::*;
#[cfg(not(prefer_ir))]
use pds2_core::lang::JavaScript;

#[cfg(not(prefer_ir))]
use pds2_core::generator::layout::Layout;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::ts::{Ctx, Tokens, from_list, pds};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, Scalar, TsCodecCx, TsDefault, TsWireCodec, VALUE,
};

use crate::terminated::Terminated;
#[cfg(not(prefer_ir))]
use crate::terminated::terminator;

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Terminated);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Terminated {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Terminated {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("terminated array value")?;
		let value = value_use.target;
		let (end_ty, end) = terminator(&ctx.core)?;
		let is_end = if ctx.core.names.scalar(end_ty).is_some_and(|s| s != Scalar::Bytes) {
			let end = if JavaScript::text(&end).contains(' ') {
				quote!(($(&end)))
			} else {
				quote!($(&end))
			};
			quote!($(ctx.core.names.deserialize(end_ty))(input) === $end)
		} else {
			quote!($(pds(ctx.core.names, "equal"))($(ctx.core.names.deserialize(end_ty))(input), $(&end)))
		};
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				for (const e of _0) {
					$(ctx.core.names.serialize(value))(e, output);
				}
				$(ctx.core.names.serialize(end_ty))($(&end), output);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				const out: Array<$(ctx.core.names.ty(value))> = [];
				for (;;) {
					const at = input.offset;
					if ($is_end) {
						break;
					}
					input.rewind(at);
					out.push($(ctx.deserialize_call(value_use)));
				}
				return $(from_list(ctx, value));
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				let n = $(ctx.core.names.sized(end_ty, quote!($(&end))));
				for (const e of _0) {
					n += $(ctx.core.names.sized(value, quote!(e)));
				}
				return n;
			}
		})
	}
}
