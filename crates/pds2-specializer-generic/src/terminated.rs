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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Terminated);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Terminated);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result, anyhow};
	use genco::Tokens;
	use genco::lang::{Lang, Rust, rust};
	use genco::prelude::*;
	use pds2_core::generator::layout::Layout;
	use pds2_core::hir::TypeId;
	use pds2_core::lang::JavaScript;
	use pds2_core::generator::rust::ahead;
	use pds2_core::specializer::ts::{Ctx, Tokens as JsTokens, from_list, pds};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, NativeCx, RustCodecCx, RustCx, RustRepr, RustWireCodec, Scalar,
		TsCodecCx, TsDefault, TsWireCodec, VALUE,
	};

	use super::Terminated;

	fn terminator<L: Lang>(core: &NativeCx<L>) -> Result<(TypeId, Tokens<L>)> {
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

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Terminated {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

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
			let this = &ctx.this();
			let limit = (self.limit)(ctx.core.types, ctx.core.native).map(|limit| limit.to_string());
			let too_long = &quote! {
				return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "InvalidLength")) {}).into());
			};
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(if let Some(limit) = &limit {
						if _0.len() > $limit {
							$too_long
						}
					})
					$(ahead::reserve_items(ctx, Some(end_ty), ahead::least_of(ctx, value)))
					for e in _0.iter() {
						$(ctx.core.names.serialize(value))(e, output)?;
					}
					$(ctx.core.names.serialize(end_ty))(&$end, output)
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
					let mut out = Vec::new();
					loop {
						let at = input.offset();
						if $(ctx.core.names.deserialize(end_ty))(input)? == $end {
							return Ok(out);
						}
						input.rewind(at);
						$(if let Some(limit) = &limit {
							if out.len() == $limit {
								$too_long
							}
						})
						out.push($(ctx.deserialize_call(value_use))?);
					}
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					let mut n = $(ctx.core.names.sized(end_ty, quote!(&$end)));
					for e in _0.iter() {
						n += $(ctx.core.names.sized(value, quote!(e)));
					}
					n
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Terminated {
		fn functions(&self, ctx: &Ctx) -> Result<JsTokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Terminated {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<JsTokens> {
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("terminated array value")?;
			let value = value_use.target;
			let (end_ty, end) = terminator(&ctx.core)?;
			let is_end = if ctx
				.core
				.names
				.scalar(end_ty)
				.is_some_and(|s| s != Scalar::Bytes)
			{
				let end = if JavaScript::text(&end).contains(' ') {
					quote!(($(&end)))
				} else {
					quote!($(&end))
				};
				quote!($(ctx.core.names.deserialize(end_ty))(input) === $end)
			} else {
				quote!($(pds(ctx.core.names, "equal"))($(ctx.core.names.deserialize(end_ty))(input), $(&end)))
			};
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			let limit = (self.limit)(ctx.core.types, ctx.core.native).map(|limit| limit.to_string());
			let perror = &ctx.core.runtime("errors");
			let too_long = &quote!(throw new $perror.InvalidLength.Error(););
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$(if let Some(limit) = &limit {
						if (_0.length > $limit) {
							$too_long
						}
					})
					for (const e of _0) {
						$(ctx.core.names.serialize(value))(e, output);
					}
					$(ctx.core.names.serialize(end_ty))($(&end), output);
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					const out: Array<$(ctx.core.names.ty(value))> = [];
					for (;;) {
						const at = input.offset;
						if ($is_end) {
							break;
						}
						input.rewind(at);
						$(if let Some(limit) = &limit {
							if (out.length === $limit) {
								$too_long
							}
						})
						out.push($(ctx.deserialize_call(value_use)));
					}
					return $(from_list(ctx, value));
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					let n = $(ctx.core.names.sized(end_ty, quote!($(&end))));
					for (const e of _0) {
						n += $(ctx.core.names.sized(value, quote!(e)));
					}
					return n;
				}
			})
		}
	}
}
