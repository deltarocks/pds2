use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::codec::builder::{in_range, int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IntRange, IrExpr, IrType, LoweringCx, Op, SizeCx,
};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::eval::{signed, width};
use pds2_core::specializer::{AstHir, Scalar};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::size_arg;

#[derive(Clone, Copy)]
pub struct Uint;

pub(crate) struct UintShape {
	pub(crate) size: u32,
	pub(crate) scalar: Scalar,
}

pub(crate) fn uint_shape(native: &mir::NativeType) -> Result<UintShape> {
	let size = size_arg(native, "size")?;
	let scalar = native
		.scalar
		.as_ref()
		.and_then(|s| Scalar::parse(s.as_str()))
		.ok_or_else(|| anyhow!("uint needs `@scalar` of an integer or bool"))?;
	let max = match scalar {
		Scalar::Bool => 1,
		Scalar::F32 | Scalar::F64 | Scalar::String | Scalar::Bytes => {
			bail!("uint can't hold a {scalar:?}")
		}
		s => width(s).expect("integer scalar"),
	};
	ensure!(
		(1..=max as usize).contains(&size),
		"uint of {size} bits doesn't fit {scalar:?}"
	);
	Ok(UintShape {
		size: size as u32,
		scalar,
	})
}

pub(crate) fn uint_range(shape: &UintShape) -> (i128, i128) {
	let size = shape.size;
	if signed(shape.scalar) {
		(-(1i128 << (size - 1)), (1i128 << (size - 1)) - 1)
	} else {
		(0, (1i128 << size) - 1)
	}
}

impl AstHir for Uint {}

impl StructLowering for Uint {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let shape = uint_shape(env.native)?;
		let ty = if shape.scalar == Scalar::Bool {
			Type::bool()
		} else {
			let (lo, hi) = uint_range(&shape);
			Type::int(shape.scalar, Some(IntRange::new(lo, hi)))
		};
		Ok(StructIr::alias(ty).with_supports_view(false))
	}
}

impl CodecLowering for Uint {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		uint_shape(native).map_or(0, |s| s.size as usize)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let shape = uint_shape(cx.native)?;
		let (lo, hi) = uint_range(&shape);
		let mut enc = cx.block();
		let n = enc.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(IrExpr::SelfVal)));
		let range_err = match cx.thrown_id("ValueOutOfRange") {
			Ok(ty) => CodecError::Thrown {
				ty,
				value: None,
				context: Some(format!(
					"value doesn't fit the {} bits of {}",
					shape.size,
					cx.name(cx.id)
				)),
			},
			Err(_) => CodecError::runtime_ctx(
				"IntegerOverflow",
				format!(
					"value doesn't fit the {} bits of {}",
					shape.size,
					cx.name(cx.id)
				),
			),
		};
		enc.guard(in_range(n.clone(), lo, hi), range_err);
		enc.do_(Op::WriteBits {
			val: n,
			count: int(i128::from(shape.size)),
		});

		let mut dec = cx.block();
		let raw = dec.let_("raw", IrType::INT, Op::ReadBits(int(i128::from(shape.size))));
		let ret = match shape.scalar {
			Scalar::Bool => IrExpr::BoolVal {
				ty: cx.id,
				val: Box::new(int_cmp(CmpOp::Ne, raw, int(0))),
			},
			s if signed(s) => IrExpr::Number {
				ty: cx.id,
				val: Box::new(IrExpr::SignExtend {
					val: Box::new(raw),
					bits: shape.size,
				}),
			},
			_ => IrExpr::Number {
				ty: cx.id,
				val: Box::new(raw),
			},
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Uint);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Uint);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::Result;
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::eval::{bits_of, signed, width};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, Scalar, TsCodecCx,
		TsCx, TsDefault, TsWireCodec,
	};

	use super::{Uint, uint_range, uint_shape};
	use crate::natives::no_view;

	fn prim(s: Scalar) -> &'static str {
		match s {
			Scalar::I8 => "i8",
			Scalar::U8 => "u8",
			Scalar::I16 => "i16",
			Scalar::U16 => "u16",
			Scalar::I32 => "i32",
			Scalar::U32 => "u32",
			Scalar::I64 => "i64",
			Scalar::U64 => "u64",
			Scalar::Bool => "bool",
			Scalar::F32 => "f32",
			Scalar::F64 => "f64",
			Scalar::String => "String",
			Scalar::Bytes => "Vec<u8>",
		}
	}

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Uint {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Uint {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			no_view(ctx)?;
			let shape = uint_shape(ctx.core.native)?;
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let n = &shape.size.to_string();
			let ty = prim(shape.scalar);
			let fits = match shape.scalar {
				Scalar::Bool => true,
				s => Some(shape.size) == width(s),
			};
			let (lo, hi) = uint_range(&shape);
			let out_of_range = &ctx.core.thrown("ValueOutOfRange")?;
			let check = (!fits).then(|| {
				quote! {
					if !($(lo.to_string())..=$(hi.to_string())).contains(&(*_0 as i128)) {
						return Err($out_of_range {}.into());
					}
				}
			});
			let mask = format!("{:#x}", bits_of(-1, shape.size));
			let (write, read) = match shape.scalar {
				Scalar::Bool => (
					quote!(output.write(u64::from(*_0), 1);),
					quote!(Ok(input.read(1)? == 1)),
				),
				s if signed(s) => {
					let shift = &(64 - shape.size).to_string();
					(
						quote!(output.write(*_0 as i64 as u64 & $(&mask), $n);),
						quote!(Ok((((input.read($n)? << $shift) as i64) >> $shift) as $ty)),
					)
				}
				_ => (
					quote!(output.write(*_0 as u64, $n);),
					quote!(Ok(input.read($n)? as $ty)),
				),
			};
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$check
					$write
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
					$read
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$n
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Uint {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Uint {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let shape = uint_shape(ctx.core.native)?;
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let n = &shape.size.to_string();
			let (lo, hi) = uint_range(&shape);
			let (check, write, read) = match shape.scalar {
				Scalar::Bool => (
					quote!(),
					quote!(output.write_bit(_0);),
					quote!(return input.read_bit();),
				),
				Scalar::U64 => {
					let check = quote!(if (_0 < 0n || _0 > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
					(
						check,
						quote!(output.write_u64(_0, $n);),
						quote!(return input.read_u64($n);),
					)
				}
				Scalar::I64 => {
					let check = quote!(if (_0 < $(format!("{lo}n")) || _0 > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
					(
						check,
						quote!(output.write_u64(BigInt.asUintN($n, _0), $n);),
						quote!(return BigInt.asIntN($n, input.read_u64($n));),
					)
				}
				s if signed(s) => {
					let check = quote!(if (_0 < $(lo.to_string()) || _0 > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
					let (write, read) = if shape.size == 32 {
						(
							quote!(output.write(_0 >>> 0, 32);),
							quote!(return input.read(32) | 0;),
						)
					} else {
						let mask = format!("{:#x}", bits_of(-1, shape.size));
						let sign = format!("{:#x}", 1u64 << (shape.size - 1));
						let full = format!("{:#x}", 1u64 << shape.size);
						(
							quote!(output.write(_0 & $mask, $n);),
							quote! {
								const raw = input.read($n);
								return raw >= $sign ? raw - $full : raw;
							},
						)
					};
					(check, write, read)
				}
				_ => {
					let check = quote!(if (_0 < 0 || _0 > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
					(
						check,
						quote!(output.write(_0, $n);),
						quote!(return input.read($n);),
					)
				}
			};
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$check
					$write
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$read
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return $n;
				}
			})
		}
	}
}
