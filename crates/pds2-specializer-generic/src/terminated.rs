#[cfg(not(prefer_ir))]
use anyhow::Context as _;
use anyhow::{Result, anyhow, ensure};
#[cfg(not(prefer_ir))]
use genco::Tokens;
#[cfg(not(prefer_ir))]
use genco::lang::{Lang, Rust, rust};
#[cfg(not(prefer_ir))]
use genco::prelude::*;

use pds2_core::ast::Ident;
use pds2_core::codec::builder::{eq, not, unit};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
#[cfg(not(prefer_ir))]
use pds2_core::generator::layout::Layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, VALUE, ViewPolicy};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, NativeCx, RustCodecCx, RustCx, RustRepr, RustWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

impl StructLowering for Terminated {
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let elem = pds2_core::specializer::specialization_use(env.native, VALUE)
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

pds2_core::delegate_layout_ir!(Terminated);
pds2_core::delegate_value_model_ir!(Terminated);
pds2_core::delegate_lean_struct_ir!(Terminated);
pds2_core::delegate_rust_struct_ir!(Terminated);
pds2_core::delegate_ts_struct_ir!(Terminated);

pub struct Terminated;

#[cfg(not(prefer_ir))]
pub fn terminator<L: Lang>(core: &NativeCx<L>) -> Result<(TypeId, Tokens<L>)> {
	let end = core
		.native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "end")
		.map(|(_, e)| e)
		.ok_or_else(|| {
			anyhow!("terminated array needs `end`, declared as `argument(end) => <type>`")
		})?;
	let ty = end.ty().ok_or_else(|| {
		anyhow!("terminator `end` has no type, declare `argument(end) => <type>`")
	})?;
	Ok((ty, (core.lower)(end, false)?))
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Terminated);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Terminated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Terminated {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("terminated array value")?;
		let value = value_use.target;
		let (end_ty, end) = terminator(&ctx.core)?;
		let end = &if Rust::text(&end).contains(' ') {
			quote!(($end))
		} else {
			end
		};
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let lt = &ctx.lt();
		let this = &ctx.this();
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				for e in _0.iter() {
					$(ctx.core.names.serialize(value))(e, output)?;
				}
				$(ctx.core.names.serialize(end_ty))(&$end, output)
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				let mut out = Vec::new();
				loop {
					let at = input.offset();
					if $(ctx.core.names.deserialize(end_ty))(input)? == $end {
						return Ok(out);
					}
					input.rewind(at);
					out.push($(ctx.deserialize_call(value_use))?);
				}
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				let mut n = $(ctx.core.names.sized(end_ty, quote!(&$end)));
				for e in _0.iter() {
					n += $(ctx.core.names.sized(value, quote!(e)));
				}
				n
			}
		})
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
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		pds2_core::specializer::specialization_use(native, "End")
			.map_or(0, |e| cx.min_size(e.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let end_expr = end_of(cx.native)?;
		let end_ty = end_expr
			.ty()
			.ok_or_else(|| anyhow!("terminator `end` has no type"))?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let end_val = cx.lower_mir(end_expr, &enc_scope)?;
		let mut term_blk = enc.sub();
		cx.encode_type(&mut term_blk, end_ty, end_val)?;
		let term = enc.let_(
			"term",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: pds2_core::specializer::Wire::Bytes,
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
						wire: pds2_core::specializer::Wire::Bytes,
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
