use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	Block, CodecIr, CodecLowering, CmpOp, ConstructKind, IrExpr, IrPattern, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, BoxCost, VALUE};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::{Pattern, pattern_arg, prefix_free};

#[derive(Clone, Copy)]
pub struct Optional;

fn optional_patterns(native: &mir::NativeType) -> Result<(Pattern, Pattern)> {
	let present = pattern_arg(native, "present")?;
	let absent = pattern_arg(native, "absent")?;
	prefix_free(&[
		(&Ident::new("present"), &present),
		(&Ident::new("absent"), &absent),
	])?;
	Ok((present, absent))
}

impl AstHir for Optional {}

impl StructLowering for Optional {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			optional_patterns(env.native)?;
		}
		let value = use_of(env.native, VALUE)?.target;
		Ok(StructIr::alias(Type::option(Type::ref_boxable(
			value,
			Ident::new(VALUE),
			BoxCost::Low,
		)))
		.with_supports_view(false))
	}
}

impl CodecLowering for Optional {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let (present, absent) = optional_patterns(cx.native)?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let inner_v = cx.fresh_var();
		let mut some_blk = enc.sub();
		some_blk.do_(Op::WriteBitPattern(present.to_ir()));
		cx.encode_use(&mut some_blk, value, IrExpr::Var(inner_v), &enc_scope)?;
		let mut none_blk = enc.sub();
		none_blk.do_(Op::WriteBitPattern(absent.to_ir()));
		enc.do_(Op::Match {
			scrutinee: IrExpr::SelfVal,
			arms: vec![
				(
					IrPattern::Wrap(Box::new(IrPattern::Bind(inner_v, IrType::Pds(value.target)))),
					some_blk.finish_unit(),
				),
				(IrPattern::Wildcard, none_blk.finish_unit()),
			],
		});

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let chosen = dec.let_(
			"chosen",
			IrType::INT,
			Op::ChooseBitPattern(vec![present.to_ir(), absent.to_ir()]),
		);
		let mut then_blk = dec.sub();
		let inner = cx.decode_use(&mut then_blk, "inner", value, &dec_scope)?;
		let ret = dec.let_(
			"opt",
			IrType::Pds(cx.id),
			Op::If {
				cond: int_cmp(CmpOp::Eq, chosen, int(0)),
				then_blk: then_blk.finish(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Wrap(Box::new(inner)),
				}),
				else_blk: Block::ret(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Variant(Ident::new("none"), vec![]),
				}),
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Optional);
pds2_core::delegate_ts_codec_ir!(Optional);

