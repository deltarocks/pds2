use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrExpr, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE};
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

pds2_core::delegate_rust_codec_ir!(Padded);
pds2_core::delegate_ts_codec_ir!(Padded);

