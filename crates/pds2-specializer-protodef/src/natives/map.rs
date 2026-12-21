use anyhow::{Result, anyhow, ensure};
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp, not};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IrConst, IrExpr, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, VALUE, Wire, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use super::counted_min_size_ir;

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
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(MapP);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(MapP);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::codec::CodecRuntime;
	use pds2_core::generator::layout;
	use pds2_core::lang::JavaScript;
	use pds2_core::specializer::ts::{Ctx, Tokens, int_as, read_count as ts_read_count};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx,
		TsDefault, TsWireCodec, VALUE,
	};

	use super::{KEY, MapP};
	use crate::natives::{count_size, read_count, write_count};

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for MapP {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl MapP {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			let key_use = ctx.core.specialization_use(KEY).context("map key type")?;
			let value_use = ctx.core.specialization_use(VALUE).context("map value type")?;
			let (key, value) = (key_use.target, value_use.target);
			let count = ctx.core.specialization("Count").context("map count type")?;
			let lt = &ctx.lt();
			let this = &ctx.this();
			let rt = CodecRuntime::new(ctx.core.elab);
			let expect = match rt.min_size("bytes", key) + rt.min_size("bytes", value) {
				0 => None,
				1 => Some(quote!(input.expect(count)?;)),
				n => Some(quote!(input.expect(count.saturating_mul($(n.to_string())))?;)),
			};
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(write_count(ctx, count)?)
					for (k, v) in _0.iter() {
						$(ctx.core.names.serialize(key))(k, output)?;
						$(ctx.core.names.serialize(value))(v, output)?;
					}
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
					$(read_count(ctx, count))
					$expect
					let mut out = $(rust::import("std::collections", "BTreeMap"))::new();
					for _ in 0..count {
						let k = $(ctx.deserialize_call(key_use))?;
						let v = $(ctx.deserialize_call(value_use))?;
						if out.insert(k, v).is_some() {
							return Err($(ctx.core.thrown("DuplicateMapKey")?) {}.into());
						}
					}
					Ok(out)
				}

				pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$(layout::assign(quote!(let mut n), count_size(ctx, count), 1, quote!(;)))
					for (k, v) in _0.iter() {
						n += $(ctx.core.names.sized(key, quote!(k)));
						n += $(ctx.core.names.sized(value, quote!(v)));
					}
					n
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for MapP {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl MapP {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
			let key_use = ctx.core.specialization_use(KEY).context("map key type")?;
			let value_use = ctx.core.specialization_use(VALUE).context("map value type")?;
			let (key, value) = (key_use.target, value_use.target);
			let count = ctx.core.specialization("Count").context("map count type")?;
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(_0.size)), quote!(output)]));
					for (const [k, v] of _0) {
						$(ctx.core.names.serialize(key))(k, output);
						$(ctx.core.names.serialize(value))(v, output);
					}
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$(ts_read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
					const out: Ty = new Map();
					for (let i = 0; i < count; i++) {
						const k = $(ctx.deserialize_call(key_use));
						if (out.has(k)) {
							throw new $(ctx.core.names.item(ctx.core.thrown_id("DuplicateMapKey")?, "Error"))();
						}
						out.set(k, $(ctx.deserialize_call(value_use)));
					}
					return out;
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					let n = $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.size))))));
					for (const [k, v] of _0) {
						n += $(ctx.core.names.sized(key, quote!(k))) + $(ctx.core.names.sized(value, quote!(v)));
					}
					return n;
				}
			})
		}
	}
}
