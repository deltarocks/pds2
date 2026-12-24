use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrExpr, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE, Wire};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::size_arg;

#[derive(Clone, Copy)]
pub struct Bits;

#[derive(Clone, Copy)]
pub struct Octets;

fn octets_arg(native: &mir::NativeType) -> Result<Option<usize>> {
	match native
		.const_args
		.iter()
		.any(|(n, _)| n.as_str() == "octets")
	{
		true => size_arg(native, "octets").map(Some),
		false => Ok(None),
	}
}

impl AstHir for Bits {}
impl AstHir for Octets {}

impl StructLowering for Bits {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			octets_arg(env.native)?;
		}
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

impl StructLowering for Octets {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

impl CodecLowering for Bits {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let octets = octets_arg(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut cap = enc.sub();
		cx.encode_use_with(
			&mut cap,
			"bits",
			value,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&enc_scope,
		)?;
		let bits = enc.let_(
			"bits",
			IrType::Bits,
			Op::CaptureEncode {
				wire: Wire::Bits,
				body: cap.finish_unit(),
			},
		);
		let bytes = enc.let_val("bytes", IrType::Bytes, IrExpr::BitsToBytes(Box::new(bits.clone())));
		if let Some(n) = octets {
			enc.guard(
				int_cmp(
					CmpOp::Le,
					IrExpr::Len(Box::new(bits)),
					int((n * 8) as i128),
				),
				CodecError::runtime_ctx(
					"ExceedsFixedSize",
					format!(
						"{} takes more bits than its {n} octets",
						cx.name(cx.id)
					),
				),
			);
			let pad = int_bin(IntBinOp::Sub, int(n as i128), IrExpr::Len(Box::new(bytes.clone())));
			enc.do_(Op::WriteBytes(bytes));
			enc.do_(Op::WriteBytes(IrExpr::ZeroBytes(Box::new(pad))));
		} else {
			enc.do_(Op::WriteBytes(bytes));
		}

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let inner = match octets {
			Some(n) => {
				let region = dec.let_("region", IrType::Bytes, Op::ReadBytes(int(n as i128)));
				let mut map = dec.sub();
				let mut sub = map.sub();
				let v = cx.decode_use_with(&mut sub, "bits", "inner", value, &dec_scope)?;
				let decoded = map.let_(
					"decoded",
					IrType::Tuple(vec![IrType::Pds(value.target), IrType::INT]),
					Op::DecodeFrom {
						wire: Wire::Bits,
						buf: IrExpr::BytesToBits(Box::new(region)),
						body: sub.finish(v),
					},
				);
				let decoded = dec.let_(
					"mapped",
					IrType::Tuple(vec![IrType::Pds(value.target), IrType::INT]),
					Op::MapErr {
						body: map.finish(decoded),
						match_runtime: "NotEnoughData",
						new_err: CodecError::runtime_ctx(
							"ExceedsFixedSize",
							format!(
								"{} needs more bits than its {n} octets",
								cx.name(cx.id)
							),
						),
					},
				);
				IrExpr::TupleGet {
					tuple: Box::new(decoded),
					index: 0,
				}
			}
			None => {
				let rest_var = cx.fresh_var();
				let mut peek = dec.sub();
				let mut sub = peek.sub();
				let v = cx.decode_use_with(&mut sub, "bits", "inner", value, &dec_scope)?;
				let decoded = peek.let_(
					"decoded",
					IrType::Tuple(vec![IrType::Pds(value.target), IrType::INT]),
					Op::DecodeFrom {
						wire: Wire::Bits,
						buf: IrExpr::BytesToBits(Box::new(IrExpr::Var(rest_var))),
						body: sub.finish(v),
					},
				);
				let val = IrExpr::TupleGet {
					tuple: Box::new(decoded.clone()),
					index: 0,
				};
				let consumed_bits = IrExpr::TupleGet {
					tuple: Box::new(decoded),
					index: 1,
				};
				let consumed_bytes = int_bin(IntBinOp::DivCeil, consumed_bits, int(8));
				dec.let_(
					"inner",
					IrType::Pds(value.target),
					Op::PeekAndConsume {
						rest_var,
						body: peek.finish(IrExpr::Tuple(vec![val, consumed_bytes])),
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

impl CodecLowering for Octets {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut cap = enc.sub();
		cx.encode_use_with(
			&mut cap,
			"bytes",
			value,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&enc_scope,
		)?;
		let octets = enc.let_(
			"octets",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: Wire::Bytes,
				body: cap.finish_unit(),
			},
		);
		enc.repeat(IrExpr::Len(Box::new(octets.clone())), |b, idx| {
			b.do_(Op::WriteBits {
				val: IrExpr::Index {
					target: Box::new(octets.clone()),
					index: Box::new(idx),
				},
				count: int(8),
			});
			Ok(())
		})?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let rest_var = cx.fresh_var();
		let mut peek = dec.sub();
		let whole = peek.let_val(
			"whole",
			IrType::INT,
			int_bin(
				IntBinOp::Div,
				IrExpr::Len(Box::new(IrExpr::Var(rest_var))),
				int(8),
			),
		);
		let realigned = peek.let_val(
			"realigned",
			IrType::Bytes,
			IrExpr::Slice {
				target: Box::new(IrExpr::BitsToBytes(Box::new(IrExpr::Var(rest_var)))),
				start: Box::new(int(0)),
				end: Box::new(whole),
			},
		);
		let mut sub = peek.sub();
		let v = cx.decode_use_with(&mut sub, "bytes", "inner", value, &dec_scope)?;
		let decoded = peek.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(value.target), IrType::INT]),
			Op::DecodeFrom {
				wire: Wire::Bytes,
				buf: realigned,
				body: sub.finish(v),
			},
		);
		let val = IrExpr::TupleGet {
			tuple: Box::new(decoded.clone()),
			index: 0,
		};
		let consumed_bits = int_bin(
			IntBinOp::Mul,
			IrExpr::TupleGet {
				tuple: Box::new(decoded),
				index: 1,
			},
			int(8),
		);
		let inner = dec.let_(
			"inner",
			IrType::Pds(value.target),
			Op::PeekAndConsume {
				rest_var,
				body: peek.finish(IrExpr::Tuple(vec![val, consumed_bits])),
			},
		);
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Bits);
pds2_core::delegate_rust_codec_ir!(Octets);
pds2_core::delegate_ts_codec_ir!(Bits);
pds2_core::delegate_ts_codec_ir!(Octets);

