use std::collections::BTreeSet;

use anyhow::{Result, anyhow};
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IrExpr, IrType, LoweringCx, MirScope, Op,
};
use pds2_core::specializer::{Scalar, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};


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

pds2_core::delegate_rust_codec_ir!(PString);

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

pds2_core::delegate_ts_codec_ir!(PString);

