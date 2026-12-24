use anyhow::Result;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrExpr, LoweringCx, Op,
};
use pds2_core::specializer::AstHir;
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::pattern_arg;

#[derive(Clone, Copy)]
pub struct Fixed;

impl AstHir for Fixed {}

impl StructLowering for Fixed {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			pattern_arg(env.native, "bits")?;
		}
		Ok(StructIr::alias(Type::unit()).with_supports_view(false))
	}
}

impl CodecLowering for Fixed {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let bits = pattern_arg(cx.native, "bits")?;
		let mut enc = cx.block();
		enc.do_(Op::WriteBitPattern(bits.to_ir()));
		let mut dec = cx.block();
		if let Ok(mismatch) = cx.thrown_id("FixedBitsMismatch") {
			let mut try_blk = dec.sub();
			try_blk.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
			dec.do_(Op::MapErr {
				body: try_blk.finish_unit(),
				match_runtime: "NoArmMatched",
				new_err: CodecError::thrown_unit(mismatch),
			});
		} else {
			dec.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
		}
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(vec![]),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Fixed);
pds2_core::delegate_ts_codec_ir!(Fixed);

