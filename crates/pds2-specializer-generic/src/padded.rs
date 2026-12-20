#[cfg(not(prefer_ir))]
use anyhow::Context as _;
use anyhow::{Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::lang::{Rust, rust};
#[cfg(not(prefer_ir))]
use genco::prelude::*;

use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp, not};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrExpr, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
use pds2_core::hir::{self, TypeId};
#[cfg(not(prefer_ir))]
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE, specialization_use};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, Direction, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx,
	TsCx, TsDefault, TsWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

pub struct Padded;

#[derive(Clone, Copy)]
enum Padding {
	To(usize),
	Multiple(usize),
}

fn padding(native: &mir::NativeType) -> Result<Padding> {
	let arg = |name: &str| -> Result<Option<usize>> {
		match native.const_args.iter().find(|(n, _)| n.as_str() == name) {
			None => Ok(None),
			Some((_, hir::Value::Number(n))) => usize::try_from(*n)
				.map(Some)
				.map_err(|_| anyhow!("`{name}` should not be negative, got {n}")),
			Some((_, v)) => bail!("`{name}` should be a number, got {v:?}"),
		}
	};
	match (arg("octets")?, arg("multiple")?) {
		(Some(octets), None) => Ok(Padding::To(octets)),
		(None, Some(of)) => {
			ensure!(of > 0, "`multiple` should not be 0");
			Ok(Padding::Multiple(of))
		}
		_ => bail!("padding takes a constant `octets` or `multiple`"),
	}
}

impl AstHir for Padded {}

impl StructLowering for Padded {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		padding(env.native)?;
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

pds2_core::delegate_layout_ir!(Padded);
pds2_core::delegate_value_model_ir!(Padded);
pds2_core::delegate_lean_struct_ir!(Padded);
pds2_core::delegate_rust_struct_ir!(Padded);
pds2_core::delegate_ts_struct_ir!(Padded);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Padded);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Padded {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Padded {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		ensure!(!ctx.view, "padded values have no views");
		let padding = padding(ctx.core.native)?;
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let invalid = &quote!($(ctx.core.thrown("InvalidPadding")?) {}.into());
		let read_value = ctx.deserialize_call(value_use);
		let sized = ctx.core.names.sized(value, quote!(_0));
		let (pad, deserialize, size_of) = match padding {
			Padding::To(octets) => {
				let octets = &octets.to_string();
				(
					quote! {
						if written > $octets {
							return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "ExceedsFixedSize")) {}).into());
						}
						let pad = $octets - written;
					},
					quote! {
						let input = &mut input.take($octets)?;
						let v = $read_value.map_err(|e| match $(rust::import("crate::pds", "CodecError"))::is_not_enough_data(&e) {
							true => $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "ExceedsFixedSize")) {}).into(),
							false => e,
						})?;
						let pad = input.remaining();
					},
					quote!($octets),
				)
			}
			Padding::Multiple(of) => {
				let of = &of.to_string();
				(
					quote!(let pad = written.next_multiple_of($of) - written;),
					quote! {
						let start = input.offset();
						let v = $read_value?;
						let read = input.offset() - start;
						let pad = read.next_multiple_of($of) - read;
					},
					quote!($sized.next_multiple_of($of)),
				)
			}
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				let start = output.len();
				$(ctx.core.names.serialize(value))(_0, output)?;
				let written = output.len() - start;
				$pad
				for _ in 0..pad {
					output.write(&[0]);
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				$deserialize
				if input.u8_slice(pad)?.iter().any(|b| *b != 0) {
					return Err($invalid);
				}
				Ok(v)
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size_of
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Padded);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Padded {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Padded {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let padding = padding(ctx.core.native)?;
		if matches!(padding, Padding::To(_)) {
			ctx.own_io(Direction::Input)?;
		}
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		let perror = &ctx.core.runtime("errors");
		let sized = ctx.core.names.sized(value, quote!(_0));
		let (pad, deserialize, size_of) = match padding {
			Padding::To(octets) => {
				let octets = &octets.to_string();
				(
					quote! {
						if (written > $octets) {
							throw new $perror.ExceedsFixedSize.Error();
						}
						const pad = $octets - written;
					},
					quote! {
						const sub = input.take($octets);
						let v;
						try {
							v = $(ctx.deserialize_from(value_use, quote!(sub)));
						} catch (e) {
							if (e instanceof $perror.NotEnoughData.Error) {
								throw new $perror.ExceedsFixedSize.Error();
							}
							throw e;
						}
						const padding = sub.read_rest();
					},
					quote!($octets),
				)
			}
			Padding::Multiple(of) => {
				let of = &of.to_string();
				(
					quote!(const pad = ($of - written % $of) % $of;),
					quote! {
						const start = input.offset;
						const v = $(ctx.deserialize_call(value_use));
						const padding = input.read_bytes(($of - (input.offset - start) % $of) % $of);
					},
					quote!(Math.ceil($sized / $of) * $of),
				)
			}
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				const start = output.length;
				$(ctx.core.names.serialize(value))(_0, output);
				const written = output.length - start;
				$pad
				for (let i = 0; i < pad; i++) {
					output.write_byte(0);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$deserialize
				if (padding.some((b) => b !== 0)) {
					throw new $(ctx.core.names.item(ctx.core.thrown_id("InvalidPadding")?, "Error"))();
				}
				return v;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $size_of;
			}
		})
	}
}

impl CodecLowering for Padded {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		let value = specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target));
		match padding(native) {
			Ok(Padding::To(octets)) => octets,
			Ok(Padding::Multiple(of)) => value.next_multiple_of(of),
			Err(_) => value,
		}
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let pad_kind = padding(cx.native)?;
		let value_use = cx.specialization_use(VALUE)?;
		let invalid_padding = cx.thrown_id("InvalidPadding")?;

		let mut enc = cx.block();
		let mut cap = enc.sub();
		cx.encode_use(
			&mut cap,
			value_use,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&MirScope::for_self(cx.id),
		)?;
		let buf = enc.let_(
			"buf",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: pds2_core::specializer::Wire::Bytes,
				body: cap.finish_unit(),
			},
		);
		let written = enc.let_val("written", IrType::INT, IrExpr::Len(Box::new(buf.clone())));
		let pad_len = match pad_kind {
			Padding::To(octets) => {
				enc.guard(
					int_cmp(CmpOp::Le, written.clone(), int(octets as i128)),
					CodecError::runtime_ctx(
						"ExceedsFixedSize",
						format!(
							"{} takes more bytes than it is padded to ({octets})",
							cx.name(cx.id)
						),
					),
				);
				int_bin(IntBinOp::Sub, int(octets as i128), written)
			}
			Padding::Multiple(of) => int_bin(
				IntBinOp::Sub,
				int_bin(IntBinOp::NextMultipleOf, written.clone(), int(of as i128)),
				written,
			),
		};
		enc.do_(Op::WriteBytes(buf));
		enc.do_(Op::WriteBytes(IrExpr::ZeroBytes(Box::new(pad_len))));

		let mut dec = cx.block();
		let (inner, pad) = match pad_kind {
			Padding::To(octets) => {
				let mut sub = dec.sub();
				let mut inner_blk = sub.sub();
				let val = cx.decode_use(&mut inner_blk, "v", value_use, &MirScope::empty())?;
				let inner = sub.let_(
					"inner",
					IrType::Pds(value_use.target),
					Op::MapErr {
						body: inner_blk.finish(val),
						match_runtime: "NotEnoughData",
						new_err: CodecError::runtime("ExceedsFixedSize"),
					},
				);
				let pad = sub.let_("pad", IrType::Bytes, Op::ReadRestBytes);
				let pair = dec.let_(
					"pair",
					IrType::Tuple(vec![IrType::Pds(value_use.target), IrType::Bytes]),
					Op::SubInput {
						len: int(octets as i128),
						body: sub.finish(IrExpr::Tuple(vec![inner, pad])),
					},
				);
				(
					IrExpr::TupleGet {
						tuple: Box::new(pair.clone()),
						index: 0,
					},
					IrExpr::TupleGet {
						tuple: Box::new(pair),
						index: 1,
					},
				)
			}
			Padding::Multiple(of) => {
				let mut m = dec.sub();
				let val = cx.decode_use(&mut m, "v", value_use, &MirScope::empty())?;
				let measured = dec.let_(
					"measured",
					IrType::Tuple(vec![IrType::Pds(value_use.target), IrType::Bytes]),
					Op::MeasureRead {
						body: m.finish(val),
					},
				);
				let inner = IrExpr::TupleGet {
					tuple: Box::new(measured.clone()),
					index: 0,
				};
				let raw = IrExpr::TupleGet {
					tuple: Box::new(measured),
					index: 1,
				};
				let read = dec.let_val("read", IrType::INT, IrExpr::Len(Box::new(raw)));
				let pad_len = int_bin(
					IntBinOp::Sub,
					int_bin(IntBinOp::NextMultipleOf, read.clone(), int(of as i128)),
					read,
				);
				let pad = dec.let_("pad", IrType::Bytes, Op::ReadBytes(pad_len));
				(inner, pad)
			}
		};
		dec.guard(
			not(IrExpr::AnyNonZero(Box::new(pad))),
			CodecError::thrown_unit(invalid_padding),
		);
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
