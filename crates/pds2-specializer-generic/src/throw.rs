use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::{CodecError, CodecIr, CodecLowering, IrExpr, LoweringCx, SizeCx};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::AstHir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct Throw;

fn error_type(native: &mir::NativeType) -> Result<TypeId> {
	Ok(use_of(native, "Error")?.target)
}

impl AstHir for Throw {}

impl StructLowering for Throw {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			error_type(env.native)?;
		}
		Ok(StructIr::alias(Type::never()))
	}
}

impl CodecLowering for Throw {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let err_ty = error_type(cx.native)?;
		let mut enc = cx.block();
		enc.fail(CodecError::message(format!(
			"{} has no values",
			cx.name(cx.id)
		)));
		let mut dec = cx.block();
		dec.fail(CodecError::thrown_value(
			err_ty,
			IrExpr::Param(Ident::new("value")),
		));
		Ok(cx.ir(enc.finish_unit(), dec.finish_unit()))
	}
}

pds2_core::delegate_rust_codec_ir!(Throw);
pds2_core::delegate_ts_codec_ir!(Throw);
