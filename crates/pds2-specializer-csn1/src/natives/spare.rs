use anyhow::Result;
use pds2_core::codec::builder::int;
use pds2_core::codec::{CodecIr, CodecLowering, ConstructKind, IrExpr, LoweringCx, Op, SizeCx};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::AstHir;
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::size_arg;

#[derive(Clone, Copy)]
pub struct Spare;

impl AstHir for Spare {}

impl StructLowering for Spare {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			size_arg(env.native, "size")?;
		}
		Ok(StructIr::alias(Type::unit()).with_supports_view(false))
	}
}

impl CodecLowering for Spare {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		size_arg(native, "size").unwrap_or(0)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let size = size_arg(cx.native, "size")?;
		let mut enc = cx.block();
		enc.do_(Op::WriteZeroBits(int(size as i128)));
		let mut dec = cx.block();
		dec.do_(Op::SkipBits(int(size as i128)));
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(vec![]),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Spare);
pds2_core::delegate_ts_codec_ir!(Spare);
