use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IrExpr, IrType, LoweringCx, MirScope, Op, SizeCx,
};
use pds2_core::hir::TypeId;
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::reflect;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::RustRepr;
#[cfg(prefer_ir)]
use pds2_core::specializer::{RustDefault, RustShared, RustView};
use pds2_core::specializer::{
	CodecCx, EncodeCheck, FunctionCodegen, RustCodecCx, RustCx, RustWireCodec, Scalar, TsCx,
	specialization_use,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

use super::{
	arg_count, check_count_rust, check_count_ts, check_size, count_size, counted_min_size_ir,
	lower_count_arg, lower_virtual_size, read_count, virtual_size, virtual_size_ts, write_count,
};

fn buffer_rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let mut items = Vec::new();
	if ctx.core.variant.as_str() == "sized" {
		items.push(check_count_rust(ctx)?);
	}
	let vsize = virtual_size(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

fn buffer_ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let mut items = Vec::new();
	if ctx.core.variant.as_str() == "sized" {
		items.push(check_count_ts(ctx)?);
	}
	let vsize = virtual_size_ts(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

#[derive(Clone, Copy)]
pub struct Buffer;

impl StructLowering for Buffer {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let variant = reflect::native_variant(env.native);
		if env.types.is_some() {
			env.check_helper("Byte", Scalar::U8)?;
			match variant {
				"inline" => {
					specialization_use(env.native, "Count")
						.ok_or_else(|| anyhow!("buffer count type"))?;
				}
				"sized" => {}
				v => bail!("unknown buffer overload: {v:?}"),
			}
		}
		let check = (variant == "sized").then(|| EncodeCheck::CheckCount {
			arg: Ident::new("count"),
		});
		Ok(StructIr::alias(Type::bytes()).with_encode_check(check))
	}
	fn lower_virtual_field(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		_scope: &MirScope,
	) -> Result<IrExpr> {
		lower_virtual_size(cx, base, id, native, name)
	}
}

pds2_core::delegate_rust_struct_ir!(Buffer, extra: buffer_rust_extra);
pds2_core::delegate_ts_struct_ir!(Buffer, extra: buffer_ts_extra);

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Buffer, RustDefault, RustShared);

#[cfg(prefer_ir)]
impl<C: RustWireCodec<RustView>> FunctionCodegen<Rust, C, RustView> for Buffer {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, RustView>())
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Buffer {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Buffer {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let lt = &ctx.lt();
		let this = &ctx.this();
		let _ = ctx.core.helper("Byte", Scalar::U8)?;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let check_size = check_size(ctx)?;
		let de_params = &ctx.de_params(quote!(input: &mut $(ctx.input())));
		let read_bytes = if ctx.view {
			quote!(Ok(input.u8_slice(count)?))
		} else {
			quote!(Ok(input.u8_slice(count)?.to_vec()))
		};
		let write_bytes = quote! {
			$check_size
			output.write(_0);
		};
		Ok(match ctx.core.variant.as_str() {
			"inline" => {
				let count = ctx.core.specialization("Count").context("buffer count type")?;
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$(write_count(ctx, count)?)
						$write_bytes
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(read_count(ctx, count))
						$read_bytes
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						$(count_size(ctx, count)) + _0.len()
					}
				}
			}
			"sized" => {
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$write_bytes
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(arg_count())
						$read_bytes
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						_0.len()
					}
				}
			}
			v => bail!("unknown buffer overload: {v:?}"),
		})
	}
}

impl Upgrade for Buffer {
	fn name(&self) -> String {
		"buffer".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::buffer".to_owned()),
			variants: BTreeMap::from_iter([
				(
					"inline".to_owned(),
					NativeSigVariant {
						generics: BTreeSet::from_iter(["Count".to_owned()]),
						..Default::default()
					},
				),
				(
					"sized".to_owned(),
					NativeSigVariant {
						args: BTreeSet::from_iter(["count".to_owned()]),
						..Default::default()
					},
				),
			]),
			..Default::default()
		}
	}
}

impl CodecLowering for Buffer {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let inline = cx.variant() == "inline";

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let bytes = enc.let_val(
			"bytes",
			IrType::Bytes,
			IrExpr::AsBytes(Box::new(IrExpr::SelfVal)),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(bytes.clone())));
		if inline {
			let count = cx.specialization_use("Count")?;
			cx.encode_use(
				&mut enc,
				count,
				IrExpr::Number {
					ty: count.target,
					val: Box::new(len),
				},
				&enc_scope,
			)?;
		} else {
			let expected = lower_count_arg(cx, &enc_scope)?;
			let err = match cx.thrown_id("LengthMismatch") {
				Ok(ty) => CodecError::Thrown {
					ty,
					value: None,
					context: Some(format!(
						"{} byte length disagrees with its count argument",
						cx.name(cx.id)
					)),
				},
				Err(_) => CodecError::runtime_ctx(
					"InvalidLength",
					format!(
						"{} byte length disagrees with its count argument",
						cx.name(cx.id)
					),
				),
			};
			enc.guard(int_cmp(CmpOp::Eq, len, expected), err);
		}
		enc.do_(Op::WriteBytes(bytes));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n = if inline {
			let count = cx.specialization_use("Count")?;
			let c = cx.decode_use(&mut dec, "count", count, &dec_scope)?;
			dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(c)))
		} else {
			let c = lower_count_arg(cx, &dec_scope)?;
			dec.let_val("n", IrType::INT, c)
		};
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "count is negative"),
		);
		let data = dec.let_("data", IrType::Bytes, Op::ReadBytes(n));
		let ret = IrExpr::BytesVal {
			ty: cx.id,
			val: Box::new(data),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Buffer);

#[cfg(not(prefer_ir))]
mod ts {
	use anyhow::{Context as _, Result, bail};
	use genco::prelude::*;
	use pds2_core::generator::layout;
	use pds2_core::lang::JavaScript;
	use pds2_core::specializer::ts::{Ctx, Tokens, int_as, read_count};
	use pds2_core::specializer::{CodecCx, FunctionCodegen, TsCodecCx, TsDefault, TsWireCodec};

	use super::Buffer;

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Buffer {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Buffer {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			Ok(match ctx.core.variant.as_str() {
				"inline" => {
					let count = ctx.core.specialization("Count").context("buffer count type")?;
					quote! {
						export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
							$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(_0.length)), quote!(output)]));
							output.write(_0);
						}

						export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
							$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
							return input.read_bytes(count);
						}

						export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
							return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.length)))))) + _0.length;
						}
					}
				}
				"sized" => quote! {
					export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
						output.write(_0);
					}

					export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
						$(read_count(ctx, quote!($(ctx.core.arg("count")))))
						return input.read_bytes(count);
					}

					export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
						return _0.length;
					}
				},
				v => bail!("unknown buffer overload: {v:?}"),
			})
		}
	}
}
