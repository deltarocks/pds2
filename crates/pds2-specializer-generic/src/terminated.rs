use anyhow::{Result, anyhow, ensure};
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{eq, int, int_cmp, not, unit};
use pds2_core::codec::{
	CmpOp, CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::hir::{self, HirSpecializerCtx};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, VALUE, ViewPolicy, Wire, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

/// The most items a list may have, if its type tells.
pub type Limit = fn(&mir::TypeMap, &mir::NativeType) -> Option<usize>;

#[derive(Clone, Copy)]
pub struct Terminated {
	pub limit: Limit,
}

impl StructLowering for Terminated {
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let elem = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("terminated array value"))?
			.target;
		if env.types.is_some() {
			let end = end_of(env.native)?;
			end.ty().ok_or_else(|| {
				anyhow!("terminator `end` has no type, declare `argument(end) => <type>`")
			})?;
		}
		Ok(StructIr::alias(Type::seq(Type::ref_indirect(
			elem,
			Some(Ident::new(VALUE)),
		))))
	}
}

impl AstHir for Terminated {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"terminated array does not accept a body, got {:?}",
			ctx.body
		);
		ensure!(
			ctx.args.iter().any(|(n, _)| n.as_str() == "end"),
			"terminated array needs an `end:` argument"
		);
		Ok(vec![])
	}
}

fn end_of(native: &mir::NativeType) -> Result<&mir::Expr> {
	native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "end")
		.map(|(_, e)| e)
		.ok_or_else(|| anyhow!("terminated array without `end`"))
}

impl CodecLowering for Terminated {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let end_expr = end_of(cx.native)?;
		let end_ty = end_expr
			.ty()
			.ok_or_else(|| anyhow!("terminator `end` has no type"))?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let limit = (self.limit)(cx.elab.types, cx.native);
		let fits = |list: IrExpr, op: CmpOp, limit: usize| {
			(
				int_cmp(op, IrExpr::Len(Box::new(list)), int(limit as i128)),
				CodecError::runtime_ctx("InvalidLength", "more items than keys"),
			)
		};
		let mut enc = cx.block();
		if let Some(limit) = limit {
			let items = IrExpr::AsList(Box::new(IrExpr::SelfVal));
			let (cond, err) = fits(items, CmpOp::Le, limit);
			enc.guard(cond, err);
		}
		let end_val = cx.lower_mir(end_expr, &enc_scope)?;
		let mut term_blk = enc.sub();
		cx.encode_type(&mut term_blk, end_ty, end_val)?;
		let term = enc.let_(
			"term",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: Wire::Bytes,
				body: term_blk.finish_unit(),
			},
		);
		enc.for_each(
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
			"item",
			IrType::Pds(value.target),
			|b, item, _i| {
				let mut item_blk = b.sub();
				cx.encode_use(&mut item_blk, value, item, &enc_scope)?;
				let buf = b.let_(
					"buf",
					IrType::Bytes,
					Op::CaptureEncode {
						wire: Wire::Bytes,
						body: item_blk.finish_unit(),
					},
				);
				b.guard(
					not(IrExpr::StartsWith {
						bytes: Box::new(buf.clone()),
						prefix: Box::new(term.clone()),
					}),
					CodecError::message(
						"item starts with the terminator, reading would stop there",
					),
				);
				b.do_(Op::WriteBytes(buf));
				Ok(())
			},
		)?;
		enc.do_(Op::WriteBytes(term));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let end_val = cx.lower_mir(end_expr, &dec_scope)?;
		let items = dec.let_mut(
			"items",
			IrType::List(Box::new(IrType::Pds(value.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(value.target))),
		);
		let mut loop_blk = dec.sub();
		let mut try_blk = loop_blk.sub();
		let next = cx.decode_type(&mut try_blk, "next", end_ty)?;
		let commit = eq(next, end_val);
		let peeked = loop_blk.let_(
			"peeked",
			IrType::Tuple(vec![IrType::Bool, IrType::Unit]),
			Op::TryCommit {
				body: try_blk.finish(IrExpr::Tuple(vec![commit, unit()])),
			},
		);
		let matched = IrExpr::TupleGet {
			tuple: Box::new(peeked),
			index: 0,
		};
		loop_blk.if_then(matched, |b| {
			b.break_(unit());
			Ok(())
		})?;
		if let Some(limit) = limit {
			let (cond, err) = fits(IrExpr::Var(items), CmpOp::Lt, limit);
			loop_blk.guard(cond, err);
		}
		let item = cx.decode_use(&mut loop_blk, "item", value, &dec_scope)?;
		loop_blk.assign(
			items,
			IrExpr::ListPush {
				list: Box::new(IrExpr::Var(items)),
				item: Box::new(item),
			},
		);
		dec.do_(Op::Loop {
			body: loop_blk.finish_unit(),
		});
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(items))),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Terminated);
pds2_core::delegate_ts_codec_ir!(Terminated);

