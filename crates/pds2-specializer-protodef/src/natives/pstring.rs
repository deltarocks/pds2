use std::collections::BTreeSet;

use anyhow::{Context as _, Result, anyhow};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IrExpr, IrType, LoweringCx, MirScope, Op, SizeCx,
};
use pds2_core::generator::layout;
use pds2_core::hir::TypeId;
use pds2_core::mir;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::RustRepr;
#[cfg(prefer_ir)]
use pds2_core::specializer::{RustDefault, RustShared, RustView};
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustWireCodec, Scalar, specialization_use,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

use super::{count_size, counted_min_size_ir, read_count, write_count};

#[derive(Clone, Copy)]
pub struct PString;

impl StructLowering for PString {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			specialization_use(env.native, "Count")
				.ok_or_else(|| anyhow!("pstring count type"))?;
			env.check_helper("Byte", Scalar::U8)?;
		}
		Ok(StructIr::alias(Type::string()))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(PString, RustDefault, RustShared);

#[cfg(prefer_ir)]
impl<C: RustWireCodec<RustView>> FunctionCodegen<Rust, C, RustView> for PString {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, RustView>())
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for PString {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl PString {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let count = ctx.core.specialization("Count").context("pstring count type")?;
		let _ = ctx.core.helper("Byte", Scalar::U8)?;
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);
		if ctx.view {
			let utf8 = layout::chain(
				quote!(std::str::from_utf8(input.u8_slice(count)?)),
				vec![quote!(.map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "InvalidUtf8")) {}).into()))],
				quote!(),
			);
			return Ok(quote! {
				pub fn $(ctx.func("serialize"))<'i>$(ctx.ser_generics())(_0: &Ty<'i>, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(write_count(ctx, count)?)
					output.write(_0.as_bytes());
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))<'i>$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty<'i>>$(ctx.de_where()) {
					$(read_count(ctx, count))
					$utf8
				}

				pub fn $(ctx.func("size_of"))<'i>(_0: &Ty<'i>) -> usize {
					$(count_size(ctx, count)) + _0.len()
				}
			});
		}
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(write_count(ctx, count)?)
				output.write(_0.as_bytes());
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				$(read_count(ctx, count))
				String::from_utf8(input.u8_slice(count)?.to_vec()).map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "InvalidUtf8")) {}).into())
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(count_size(ctx, count)) + _0.len()
			}
		})
	}
}

impl Upgrade for PString {
	fn name(&self) -> String {
		"pstring".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::pstring".to_owned()),
			default: NativeSigVariant {
				generics: BTreeSet::from_iter(["Count".to_owned()]),
				..Default::default()
			},
			..Default::default()
		}
	}
}

impl CodecLowering for PString {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let count = cx.specialization_use("Count")?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let bytes = enc.let_val(
			"bytes",
			IrType::Bytes,
			IrExpr::Utf8Encode(Box::new(IrExpr::AsString(Box::new(IrExpr::SelfVal)))),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(bytes.clone())));
		cx.encode_use(
			&mut enc,
			count,
			IrExpr::Number {
				ty: count.target,
				val: Box::new(len),
			},
			&enc_scope,
		)?;
		enc.do_(Op::WriteBytes(bytes));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n_raw = cx.decode_use(&mut dec, "length", count, &dec_scope)?;
		let n = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(n_raw)));
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "length is negative"),
		);
		let data = dec.let_("data", IrType::Bytes, Op::ReadBytes(n));
		let s = dec.let_("s", IrType::String, Op::Utf8Decode(data));
		let ret = IrExpr::StringVal {
			ty: cx.id,
			val: Box::new(s),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(PString);

#[cfg(not(prefer_ir))]
mod ts {
	use anyhow::{Context as _, Result};
	use genco::prelude::*;
	use pds2_core::generator::layout;
	use pds2_core::lang::JavaScript;
	use pds2_core::specializer::ts::{Ctx, Tokens, int_as, pds, read_count};
	use pds2_core::specializer::{CodecCx, FunctionCodegen, TsCodecCx, TsDefault, TsWireCodec};

	use super::PString;

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for PString {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl PString {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
			let count = ctx.core.specialization("Count").context("pstring count type")?;
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			let (encode, decode) = (
				&pds(ctx.core.names, "utf8_encode"),
				&pds(ctx.core.names, "utf8_decode"),
			);
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					const bytes = $encode(_0);
					$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(bytes.length)), quote!(output)]));
					output.write(bytes);
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
					return $decode(input.read_bytes(count));
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					const len = $encode(_0).length;
					return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(len)))))) + len;
				}
			})
		}
	}
}
