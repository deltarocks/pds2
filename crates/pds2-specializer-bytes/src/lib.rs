use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::codec::builder::{int, int_bin, int_cmp};
use pds2_core::codec::{
	CmpOp, CodecError, CodecIr, CodecLowering, Endian as IrEndian, FloatTy, IntBinOp, IntRange,
	IrExpr, IrType, LoweringCx, Op, SizeCx,
};
use pds2_core::generator::common::scalar_of;
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::eval::width;
use pds2_core::specializer::{
	Codec, Facets, Registry, RustBacking, RustDefault, RustIo, RustShared, RustView, RustWireCodec,
	Scalar, TsDefault, TsIo, TsWireCodec, Wire, WireCodec,
};

pub mod error;
mod functions;

pub use functions::{Deserialized, Serialized};

pub struct Bytes;

impl WireCodec for Bytes {
	const NAME: &'static str = "bytes";
	const WIRE: Wire = Wire::Bytes;
}

const BORROWED: RustIo = RustIo {
	input: ("crate::pds", "Input"),
	output: ("crate::pds", "Output"),
	from_slice: "new",
	backing: None,
};

const SHARED: RustIo = RustIo {
	from_slice: "copy_from_slice",
	backing: Some(RustBacking {
		bound: ("crate::pds", "Backing"),
		over_slice: ("crate::pds", "BytesInput"),
	}),
	..BORROWED
};

impl Codec<RustDefault> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustDefault> for Bytes {
	const IO: RustIo = BORROWED;
}

impl Codec<RustShared> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustShared> for Bytes {
	const IO: RustIo = SHARED;
}

impl Codec<RustView> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustView> for Bytes {
	const IO: RustIo = BORROWED;
}

impl Codec<TsDefault> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl TsWireCodec for Bytes {
	const IO: TsIo = TsIo { namespace: None };
}

pub fn register_codec<C: WireCodec>(reg: &mut Registry) {
	reg.register_codec_wire::<C>();
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Endian {
	Be,
	Le,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedNumeric {
	pub scalar: Scalar,
	pub bytes: usize,
	pub endian: Endian,
}

/// If `id` resolves to a fixed-width big- or little-endian numeric scalar in `bytes`
/// (`u8`..`u64`, `i8`..`i64`, `f32`, `f64`), returns its scalar, byte width, and endianness.
pub fn fixed_numeric(types: &mir::TypeMap, mut id: TypeId) -> Option<FixedNumeric> {
	if types.nominal(id).is_some() {
		return None;
	}
	while let mir::TypeKind::Alias(t) = &types[id].kind {
		id = t.target;
	}
	if !types[id].params.is_empty() {
		return None;
	}
	let mir::TypeKind::Native(n) = &types[id].kind else {
		return None;
	};
	if n.specializer.is_some() || n.library.as_ref().map(|l| l.as_str()) != Some("bytes") {
		return None;
	}
	let endian = match n.attr("encoding")?.first()?.as_str() {
		"be" => Endian::Be,
		"le" => Endian::Le,
		_ => return None,
	};
	let scalar = scalar_of(types, id)?;
	if !scalar.is_number() {
		return None;
	}
	let bytes = (width(scalar)? / 8) as usize;
	Some(FixedNumeric {
		scalar,
		bytes,
		endian,
	})
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarEncoding {
	Varint,
	Varint64,
	Zigzag,
	Le,
	Be,
	Raw,
}

impl ScalarEncoding {
	pub const ALL: [ScalarEncoding; 6] = [
		ScalarEncoding::Varint,
		ScalarEncoding::Varint64,
		ScalarEncoding::Zigzag,
		ScalarEncoding::Le,
		ScalarEncoding::Be,
		ScalarEncoding::Raw,
	];

	pub fn name(&self) -> &'static str {
		match self {
			ScalarEncoding::Varint => "varint",
			ScalarEncoding::Varint64 => "varint64",
			ScalarEncoding::Zigzag => "zigzag",
			ScalarEncoding::Le => "le",
			ScalarEncoding::Be => "be",
			ScalarEncoding::Raw => "raw",
		}
	}
}

impl CodecLowering for ScalarEncoding {
	fn min_size(&self, cx: &SizeCx, id: TypeId, _native: &mir::NativeType) -> usize {
		match self {
			ScalarEncoding::Le | ScalarEncoding::Be => scalar_of(cx.types(), id)
				.and_then(width)
				.map_or(0, |bits| (bits / 8) as usize),
			ScalarEncoding::Varint | ScalarEncoding::Varint64 | ScalarEncoding::Zigzag => 1,
			ScalarEncoding::Raw => 0,
		}
	}

	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let s = scalar_of(cx.types, cx.id).ok_or_else(|| {
			anyhow!(
				"{} needs `@scalar` for `@encoding {}`",
				cx.name(cx.id),
				self.name()
			)
		})?;
		let mut enc = cx.block();
		let mut dec = cx.block();
		let dec_ret = match (self, s) {
			(ScalarEncoding::Raw, Scalar::String) => {
				enc.do_(Op::WriteBytes(IrExpr::Utf8Encode(Box::new(
					IrExpr::AsString(Box::new(IrExpr::SelfVal)),
				))));
				let raw = dec.let_("raw", IrType::Bytes, Op::ReadRestBytes);
				let text = dec.let_("text", IrType::String, Op::Utf8Decode(raw));
				IrExpr::StringVal {
					ty: cx.id,
					val: Box::new(text),
				}
			}
			(ScalarEncoding::Raw, Scalar::Bytes) => {
				enc.do_(Op::WriteBytes(IrExpr::AsBytes(Box::new(IrExpr::SelfVal))));
				let raw = dec.let_("raw", IrType::Bytes, Op::ReadRestBytes);
				IrExpr::BytesVal {
					ty: cx.id,
					val: Box::new(raw),
				}
			}
			(ScalarEncoding::Le | ScalarEncoding::Be, s) => {
				width(s).ok_or_else(|| anyhow!("{s:?} has no fixed width"))?;
				let endian = if *self == ScalarEncoding::Le {
					IrEndian::Le
				} else {
					IrEndian::Be
				};
				let enc_val = match s {
					Scalar::F32 | Scalar::F64 => IrExpr::AsFloat(Box::new(IrExpr::SelfVal)),
					_ => IrExpr::AsInt(Box::new(IrExpr::SelfVal)),
				};
				enc.do_(Op::WriteFixed {
					scalar: s,
					endian,
					val: enc_val,
				});
				let dec_ty = match s {
					Scalar::F32 => IrType::Float(FloatTy::F32),
					Scalar::F64 => IrType::Float(FloatTy::F64),
					Scalar::Bool => IrType::Bool,
					_ => IrType::int(IntRange::from_scalar(s).unwrap_or(IntRange::I128)),
				};
				let raw = dec.let_("raw", dec_ty, Op::ReadFixed { scalar: s, endian });
				match s {
					Scalar::F32 | Scalar::F64 => IrExpr::FloatVal {
						ty: cx.id,
						val: Box::new(raw),
					},
					Scalar::Bool => IrExpr::BoolVal {
						ty: cx.id,
						val: Box::new(raw),
					},
					_ => IrExpr::Number {
						ty: cx.id,
						val: Box::new(raw),
					},
				}
			}
			(ScalarEncoding::Varint | ScalarEncoding::Varint64 | ScalarEncoding::Zigzag, s)
				if s.is_number() || s == Scalar::Bool =>
			{
				ensure!(
					!matches!(s, Scalar::F32 | Scalar::F64),
					"{} can't be a varint",
					cx.name(cx.id)
				);
				let bits = width(s).expect("integer scalar");
				let s_range = IntRange::from_scalar(s).unwrap_or(IntRange::I128);
				let n = enc.let_val(
					"n",
					IrType::int(s_range),
					IrExpr::AsInt(Box::new(IrExpr::SelfVal)),
				);
				let (u_enc, v_bits) = match self {
					ScalarEncoding::Varint => (
						IrExpr::MaskBits {
							val: Box::new(n),
							bits,
						},
						bits,
					),
					ScalarEncoding::Varint64 => (
						IrExpr::MaskBits {
							val: Box::new(n),
							bits: 64,
						},
						64,
					),
					_ => {
						let shifted = int_bin(IntBinOp::Shl, n.clone(), int(1));
						let sign = int_bin(IntBinOp::Shr, n, int(i128::from(bits - 1)));
						(
							IrExpr::MaskBits {
								val: Box::new(int_bin(IntBinOp::BitXor, shifted, sign)),
								bits,
							},
							bits,
						)
					}
				};
				let v = enc.let_mut("v", IrType::int(IntRange::unsigned_bits(v_bits)), u_enc);
				let mut enc_loop = enc.sub();
				enc_loop.if_unit(
					int_cmp(CmpOp::Lt, IrExpr::Var(v), int(0x80)),
					|b| {
						b.do_(Op::WriteFixed {
							scalar: Scalar::U8,
							endian: IrEndian::Le,
							val: IrExpr::Var(v),
						});
						b.break_(IrExpr::Const(pds2_core::codec::IrConst::Unit));
						Ok(())
					},
					|b| {
						b.do_(Op::WriteFixed {
							scalar: Scalar::U8,
							endian: IrEndian::Le,
							val: int_bin(
								IntBinOp::BitOr,
								int_bin(IntBinOp::BitAnd, IrExpr::Var(v), int(0x7f)),
								int(0x80),
							),
						});
						b.assign(v, int_bin(IntBinOp::Shr, IrExpr::Var(v), int(7)));
						Ok(())
					},
				)?;
				enc.do_(Op::Loop {
					body: enc_loop.finish_unit(),
				});

				let acc = dec.let_mut("acc", IrType::U64, int(0));
				let shift = dec.let_mut("shift", IrType::U8, int(0));
				let mut dec_loop = dec.sub();
				dec_loop.guard(
					int_cmp(CmpOp::Lt, IrExpr::Var(shift), int(64)),
					CodecError::runtime("VarintTooLong"),
				);
				let byte = dec_loop.let_(
					"b",
					IrType::U8,
					Op::ReadFixed {
						scalar: Scalar::U8,
						endian: IrEndian::Le,
					},
				);
				dec_loop.assign(
					acc,
					int_bin(
						IntBinOp::BitOr,
						IrExpr::Var(acc),
						IrExpr::MaskBits {
							val: Box::new(int_bin(
								IntBinOp::Shl,
								int_bin(IntBinOp::BitAnd, byte.clone(), int(0x7f)),
								IrExpr::Var(shift),
							)),
							bits: 64,
						},
					),
				);
				dec_loop.if_then(
					int_cmp(
						CmpOp::Eq,
						int_bin(IntBinOp::BitAnd, byte, int(0x80)),
						int(0),
					),
					|b| {
						b.break_(IrExpr::Const(pds2_core::codec::IrConst::Unit));
						Ok(())
					},
				)?;
				dec_loop.assign(shift, int_bin(IntBinOp::Add, IrExpr::Var(shift), int(7)));
				dec.do_(Op::Loop {
					body: dec_loop.finish_unit(),
				});
				let u = dec.let_val(
					"u",
					IrType::U64,
					IrExpr::MaskBits {
						val: Box::new(IrExpr::Var(acc)),
						bits: 64,
					},
				);
				let decoded = match self {
					ScalarEncoding::Varint64 => IrExpr::SignExtend {
						val: Box::new(u),
						bits: 64,
					},
					ScalarEncoding::Varint => {
						if bits < 64 {
							dec.guard(
								int_cmp(
									CmpOp::Eq,
									int_bin(IntBinOp::Shr, u.clone(), int(i128::from(bits))),
									int(0),
								),
								CodecError::message(format!("varint does not fit {bits} bits")),
							);
						}
						u
					}
					_ => {
						if bits < 64 {
							dec.guard(
								int_cmp(
									CmpOp::Eq,
									int_bin(IntBinOp::Shr, u.clone(), int(i128::from(bits))),
									int(0),
								),
								CodecError::message(format!("zigzag does not fit {bits} bits")),
							);
						}
						let half = int_bin(IntBinOp::Shr, u.clone(), int(1));
						let neg = IrExpr::IntNeg(Box::new(int_bin(IntBinOp::BitAnd, u, int(1))));
						int_bin(IntBinOp::BitXor, half, neg)
					}
				};
				IrExpr::Number {
					ty: cx.id,
					val: Box::new(decoded),
				}
			}
			(e, s) => bail!(
				"`@encoding {}` can't encode {s:?} ({})",
				e.name(),
				cx.name(cx.id)
			),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(dec_ret)))
	}
}

fn register_facets(reg: &mut Facets) {
	reg.register_repr_codec::<pds2_core::specializer::LeanModel>("bytes");
	for e in ScalarEncoding::ALL {
		reg.register_codec_lowering(e.name(), "bytes", e);
	}
}

pub struct BytesFile;

impl pds2_core::specializer::Parser for BytesFile {
	fn parse(&self, data: &[u8]) -> Result<pds2_core::ast::Value> {
		Ok(pds2_core::ast::Value::Bytes(data.to_vec()))
	}
}

pub fn register(reg: &mut Registry) {
	reg.register_definition("error", error::ErrorDef);
	reg.register_parser("bytes", BytesFile);
	let library = reg.library("bytes");
	library
		.set_prelude(Box::leak(
			format!(
				"{}\n{}",
				include_str!("../prelude.pds"),
				pds_bytes_runtime::ERRORS_IMPORT
			)
			.into_boxed_str(),
		))
		.set_wire(Wire::Bytes)
		.register_function("serialized", Serialized)
		.register_function("deserialized", Deserialized);
	register_facets(library);
	register_codec::<Bytes>(reg);
	reg.register_rust_wire_codec::<Bytes, RustDefault>();
	reg.register_rust_wire_codec::<Bytes, RustShared>();
	reg.register_rust_wire_codec::<Bytes, RustView>();
	reg.register_ts_wire_codec::<Bytes>();
}
