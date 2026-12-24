use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp, unit};
use pds2_core::codec::{
	CodecIr, CodecLowering, CmpOp, ConstructKind, IrConst, IrExpr, IrType, LoweringCx, MirScope,
	Op,
};
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::{Pattern, pattern_arg, prefix_free};

#[derive(Clone, Copy)]
pub struct Repeated;

fn repeated_patterns(native: &mir::NativeType) -> Result<(Pattern, Pattern)> {
	let more = pattern_arg(native, "more")?;
	let end = pattern_arg(native, "end")?;
	prefix_free(&[(&Ident::new("more"), &more), (&Ident::new("end"), &end)])?;
	Ok((more, end))
}

impl AstHir for Repeated {}

impl StructLowering for Repeated {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			repeated_patterns(env.native)?;
		}
		let elem = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::seq(Type::ref_indirect(elem, Some(Ident::new(VALUE)))))
				.with_supports_view(false),
		)
	}
}

impl CodecLowering for Repeated {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let (more, end) = repeated_patterns(cx.native)?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		enc.for_each(
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
			"item",
			IrType::Pds(value.target),
			|b, item, _| {
				b.do_(Op::WriteBitPattern(more.to_ir()));
				cx.encode_use(b, value, item, &enc_scope)
			},
		)?;
		enc.do_(Op::WriteBitPattern(end.to_ir()));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let items = dec.let_mut(
			"items",
			IrType::List(Box::new(IrType::Pds(value.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(value.target))),
		);
		let mut loop_blk = dec.sub();
		let chosen = loop_blk.let_(
			"chosen",
			IrType::INT,
			Op::ChooseBitPattern(vec![more.to_ir(), end.to_ir()]),
		);
		loop_blk.if_then(int_cmp(CmpOp::Ne, chosen, int(0)), |b| {
			b.break_(unit());
			Ok(())
		})?;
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

pds2_core::delegate_rust_codec_ir!(Repeated);
pds2_core::delegate_ts_codec_ir!(Repeated);

