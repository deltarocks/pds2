use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp, unit};
use pds2_core::codec::{
	CodecIr, CodecLowering, CmpOp, ConstructKind, IrConst, IrExpr, IrType, LoweringCx, MirScope,
	Op, SizeCx,
};
use pds2_core::hir::TypeId;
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
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		repeated_patterns(native).map_or(0, |(_, end)| end.len())
	}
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Repeated);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Repeated);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
		TsDefault, TsWireCodec, VALUE,
	};

	use super::{Repeated, repeated_patterns};
	use crate::natives::no_view;

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Repeated {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Repeated {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			no_view(ctx)?;
			let (more, end) = repeated_patterns(ctx.core.native)?;
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("repeated value type")?;
			let value = value_use.target;
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let (m, e) = (&more.literal(), &end.literal());
			let write = &more.writer();
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					for v in _0.iter() {
						$write(output, $m);
						$(ctx.core.names.serialize(value))(v, output)?;
					}
					$write(output, $e);
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
					let mut out = Vec::new();
					while $(more.chooser())(input, &[$m, $e])? == 0 {
						out.push($(ctx.deserialize_call(value_use))?);
					}
					Ok(out)
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
					let mut n = $(end.len().to_string());
					for v in _0.iter() {
						n += $(more.len().to_string()) + $(ctx.core.names.sized(value, quote!(v)));
					}
					n
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Repeated {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Repeated {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let (more, end) = repeated_patterns(ctx.core.native)?;
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("repeated value type")?;
			let value = value_use.target;
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let (m, e) = (&more.ts_literal(), &end.ts_literal());
			let write = &more.ts_writer(ctx);
			let choose = &more.ts_chooser(ctx);
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					for (const v of _0) {
						$write(output, $m);
						$(ctx.core.names.serialize(value))(v, output);
					}
					$write(output, $e);
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					const out: Ty = [];
					while ($choose(input, [$m, $e]) === 0) {
						out.push($(ctx.deserialize_call(value_use)));
					}
					return out;
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					let n = $(end.len().to_string());
					for (const v of _0) {
						n += $(more.len().to_string()) + $(ctx.core.names.sized(value, quote!(v)));
					}
					return n;
				}
			})
		}
	}
}
