use anyhow::{Result, anyhow, ensure};
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp, not};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IrConst, IrExpr, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::specializer::{AstHir, VALUE, Wire, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct MapP;

pub const KEY: &str = "Key";

impl StructLowering for MapP {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let key = specialization_use(env.native, KEY)
			.ok_or_else(|| anyhow!("map key type"))?
			.target;
		let value = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("map value type"))?
			.target;
		if env.types.is_some() {
			specialization_use(env.native, "Count").ok_or_else(|| anyhow!("map count type"))?;
		}
		Ok(StructIr::alias(Type::map(
			Type::ref_indirect(key, Some(Ident::new(KEY))),
			Type::ref_indirect(value, Some(Ident::new(VALUE))),
		)))
	}
}

impl AstHir for MapP {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"map does not accept a body, got {:?}",
			ctx.body
		);
		ensure!(
			ctx.types.contains_key(&Ident::new("Count")),
			"map needs a `Count:` type binding"
		);
		ensure!(
			ctx.types.contains_key(&Ident::new(KEY)),
			"map needs a `Key:` type binding"
		);
		Ok(vec![])
	}
}

impl CodecLowering for MapP {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let count = cx.specialization_use("Count")?;
		let key = cx.specialization_use(KEY)?;
		let value = cx.specialization_use(VALUE)?;
		let dup_err = cx.thrown_id("DuplicateMapKey")?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let pairs = enc.let_val(
			"pairs",
			IrType::List(Box::new(IrType::Pds(TypeId::default()))),
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(pairs.clone())));
		cx.encode_use(
			&mut enc,
			count,
			IrExpr::Number {
				ty: count.target,
				val: Box::new(len),
			},
			&enc_scope,
		)?;
		let seen = enc.let_mut(
			"seen",
			IrType::List(Box::new(IrType::Bytes)),
			IrExpr::Const(IrConst::EmptyList(IrType::Bytes)),
		);
		let pair_ty = IrType::Tuple(vec![IrType::Pds(key.target), IrType::Pds(value.target)]);
		enc.for_each(pairs, "pair", pair_ty.clone(), |b, pair, _| {
			let k = IrExpr::TupleGet {
				tuple: Box::new(pair.clone()),
				index: 0,
			};
			let v = IrExpr::TupleGet {
				tuple: Box::new(pair),
				index: 1,
			};
			let mut kb_blk = b.sub();
			cx.encode_use(&mut kb_blk, key, k, &enc_scope)?;
			let kb = b.let_(
				"kb",
				IrType::Bytes,
				Op::CaptureEncode {
					wire: Wire::Bytes,
					body: kb_blk.finish_unit(),
				},
			);
			b.guard(
				not(IrExpr::ListContains {
					list: Box::new(IrExpr::Var(seen)),
					item: Box::new(kb.clone()),
				}),
				CodecError::Thrown {
					ty: dup_err,
					value: None,
					context: Some("duplicate map key".into()),
				},
			);
			b.assign(
				seen,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(seen)),
					item: Box::new(kb.clone()),
				},
			);
			b.do_(Op::WriteBytes(kb));
			cx.encode_use(b, value, v, &enc_scope)?;
			Ok(())
		})?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n_raw = cx.decode_use(&mut dec, "count", count, &dec_scope)?;
		let n = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(n_raw)));
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "count is negative"),
		);
		let keys = dec.let_mut(
			"keys",
			IrType::List(Box::new(IrType::Pds(key.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(key.target))),
		);
		let entries = dec.let_mut(
			"entries",
			IrType::List(Box::new(pair_ty.clone())),
			IrExpr::Const(IrConst::EmptyList(pair_ty)),
		);
		dec.repeat(n, |b, _| {
			let k = cx.decode_use(b, "k", key, &dec_scope)?;
			b.guard(
				not(IrExpr::ListContains {
					list: Box::new(IrExpr::Var(keys)),
					item: Box::new(k.clone()),
				}),
				CodecError::thrown_unit(dup_err),
			);
			b.assign(
				keys,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(keys)),
					item: Box::new(k.clone()),
				},
			);
			let v = cx.decode_use(b, "v", value, &dec_scope)?;
			let entry = IrExpr::Tuple(vec![k, v]);
			b.assign(
				entries,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(entries)),
					item: Box::new(entry),
				},
			);
			Ok(())
		})?;
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(entries))),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(MapP);
pds2_core::delegate_ts_codec_ir!(MapP);

