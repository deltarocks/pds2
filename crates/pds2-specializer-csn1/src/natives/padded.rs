use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrExpr, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::size_arg;

#[derive(Clone, Copy)]
pub struct Padded;

fn padded_octets(native: &mir::NativeType) -> Result<Option<usize>> {
	match native
		.const_args
		.iter()
		.any(|(n, _)| n.as_str() == "octets")
	{
		true => size_arg(native, "octets").map(Some),
		false => Ok(None),
	}
}

impl AstHir for Padded {}

impl StructLowering for Padded {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			padded_octets(env.native)?;
		}
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

impl CodecLowering for Padded {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		match padded_octets(native) {
			Ok(Some(octets)) => octets * 8,
			_ => specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target)),
		}
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let octets = padded_octets(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		match octets {
			None => {
				cx.encode_use(
					&mut enc,
					value,
					IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
					&enc_scope,
				)?;
				enc.do_(Op::WriteCsn1Padding { extra_bits: None });
			}
			Some(n) => {
				let limit = (n * 8) as i128;
				let mut inner_blk = enc.sub();
				cx.encode_use(
					&mut inner_blk,
					value,
					IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
					&enc_scope,
				)?;
				let written = enc.let_(
					"written",
					IrType::INT,
					Op::MeasureWriteLen {
						body: inner_blk.finish_unit(),
					},
				);
				enc.guard(
					int_cmp(CmpOp::Le, written.clone(), int(limit)),
					CodecError::runtime_ctx(
						"ExceedsFixedSize",
						format!("{} takes more bits than its {n} octets", cx.name(cx.id)),
					),
				);
				enc.do_(Op::WriteCsn1Padding {
					extra_bits: Some(int_bin(IntBinOp::Sub, int(limit), written)),
				});
			}
		}

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let inner = match octets {
			None => {
				let v = cx.decode_use(&mut dec, "inner", value, &dec_scope)?;
				dec.do_(Op::ReadRestBits);
				v
			}
			Some(n) => {
				let mut sub = dec.sub();
				let v = cx.decode_use(&mut sub, "inner", value, &dec_scope)?;
				dec.let_(
					"inner",
					IrType::Pds(value.target),
					Op::SubInput {
						len: int((n * 8) as i128),
						body: sub.finish(v),
					},
				)
			}
		};
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Padded);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Padded);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::{
		CodecCx, Direction, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx,
		TsCx, TsDefault, TsWireCodec, VALUE,
	};

	use super::{Padded, padded_octets};
	use crate::natives::{invalid, no_view, runtime};

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Padded {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Padded {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			no_view(ctx)?;
			let octets = padded_octets(ctx.core.native)?;
			let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
			let value = value_use.target;
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let read_value = ctx.deserialize_call(value_use);
			let (serialize, deserialize, size_of) = match octets {
				None => (
					quote! {
						$(ctx.core.names.serialize(value))(_0, output)?;
						$(runtime("write_padding"))(output);
						Ok(())
					},
					quote! {
						let v = $read_value?;
						$(runtime("skip_padding"))(input);
						Ok(v)
					},
					quote!($(ctx.core.names.sized(value, quote!(_0))).next_multiple_of(8)),
				),
				Some(octets) => {
					let bits = &(octets * 8).to_string();
					(
						quote! {
							let end = output.len() + $bits;
							$(ctx.core.names.serialize(value))(_0, output)?;
							if output.len() > end {
								return Err($(invalid("ExceedsFixedSize")));
							}
							$(runtime("write_padding_to"))(output, end);
							Ok(())
						},
						quote! {
							let input = &mut input.take($bits)?;
							$read_value
						},
						quote!($bits),
					)
				}
			};
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$serialize
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
					$deserialize
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$size_of
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Padded {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Padded {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let octets = padded_octets(ctx.core.native)?;
			if octets.is_some() {
				ctx.own_io(Direction::Input)?;
			}
			let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
			let value = value_use.target;
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let perror = &ctx.core.runtime("errors");
			let bits_mod = &ctx.core.runtime("bits");
			let read_value = ctx.deserialize_call(value_use);
			let (serialize, deserialize, size_of) = match octets {
				None => (
					quote! {
						$(ctx.core.names.serialize(value))(_0, output);
						$bits_mod.csn1.write_padding(output);
					},
					quote! {
						const v = $read_value;
						$bits_mod.csn1.skip_padding(input);
						return v;
					},
					quote!(Math.ceil($(ctx.core.names.sized(value, quote!(_0))) / 8) * 8),
				),
				Some(octets) => {
					let bits = &(octets * 8).to_string();
					(
						quote! {
							const end = output.length + $bits;
							$(ctx.core.names.serialize(value))(_0, output);
							if (output.length > end) {
								throw new $perror.ExceedsFixedSize.Error();
							}
							$bits_mod.csn1.write_padding_to(output, end);
						},
						quote! {
							const sub = input.take($bits);
							return $(ctx.deserialize_from(value_use, quote!(sub)));
						},
						quote!($bits),
					)
				}
			};
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$serialize
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$deserialize
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return $size_of;
				}
			})
		}
	}
}
