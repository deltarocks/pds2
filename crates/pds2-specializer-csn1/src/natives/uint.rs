use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::codec::builder::{in_range, int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IntRange, IrExpr, IrType, LoweringCx, Op,
};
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

pds2_core::delegate_rust_codec_ir!(Uint);
pds2_core::delegate_ts_codec_ir!(Uint);

