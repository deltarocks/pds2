use anyhow::{Result, anyhow, ensure};

use pds2_core::ast::Ident;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, LoweringCx, MirScope,
	SizeCx,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Expr};
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

pub struct Assert;

fn assertion_expr<'a>(native: &'a mir::NativeType) -> Result<&'a Expr> {
	native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "assertion")
		.map(|(_, e)| e)
		.ok_or_else(|| anyhow!("assert needs an `assertion:` argument"))
}

fn lower_bool(cx: &LoweringCx, expr: &Expr, scope: &MirScope) -> Result<IrExpr> {
	let ir = cx.lower_mir(expr, scope)?;
	Ok(match ir {
		IrExpr::IntCmp { .. }
		| IrExpr::FloatCmp { .. }
		| IrExpr::Eq(..)
		| IrExpr::And(..)
		| IrExpr::Or(..)
		| IrExpr::Not(..)
		| IrExpr::Const(IrConst::Bool(_)) => ir,
		other => IrExpr::AsBool(Box::new(other)),
	})
}

impl AstHir for Assert {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(ctx.body.is_empty(), "assert does not accept a body");
		ensure!(
			ctx.args.iter().any(|(n, _)| n.as_str() == "assertion"),
			"assert needs an `assertion:` argument"
		);
		Ok(vec![])
	}
}

impl StructLowering for Assert {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		assertion_expr(env.native)?;
		let inner = use_of(env.native, VALUE)?.target;
		Ok(StructIr::alias(Type::ref_fixed(
			inner,
			Some(Ident::new(VALUE)),
		)))
	}
}

pds2_core::delegate_layout_ir!(Assert);
pds2_core::delegate_value_model_ir!(Assert);
pds2_core::delegate_lean_struct_ir!(Assert);

impl CodecLowering for Assert {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value_use = cx.specialization_use(VALUE)?;
		let assertion = assertion_expr(cx.native)?;
		let failed = CodecError::thrown_unit(cx.thrown_id("AssertionFailed")?);

		let mut enc = cx.block();
		let inner_enc = IrExpr::Unwrap(Box::new(IrExpr::SelfVal));
		let mut enc_scope = MirScope::for_self(cx.id);
		enc_scope.vars.push((Ident::new("value"), inner_enc.clone()));
		let enc_cond = lower_bool(cx, assertion, &enc_scope)?;
		enc.guard(enc_cond, failed.clone());
		cx.encode_use(&mut enc, value_use, inner_enc, &MirScope::for_self(cx.id))?;

		let mut dec = cx.block();
		let inner_dec = cx.decode_use(&mut dec, "inner", value_use, &MirScope::empty())?;
		let mut dec_scope = MirScope::empty();
		dec_scope.vars.push((Ident::new("value"), inner_dec.clone()));
		let dec_cond = lower_bool(cx, assertion, &dec_scope)?;
		dec.guard(dec_cond, failed);
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner_dec)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_struct_ir!(Assert);
pds2_core::delegate_rust_codec_ir!(Assert);
pds2_core::delegate_ts_struct_ir!(Assert);
pds2_core::delegate_ts_codec_ir!(Assert);
