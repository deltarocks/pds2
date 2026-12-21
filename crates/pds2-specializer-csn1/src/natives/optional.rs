use anyhow::Result;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	Block, CodecIr, CodecLowering, CmpOp, ConstructKind, IrExpr, IrPattern, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, BoxCost, VALUE, specialization_use};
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
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		let Ok((present, absent)) = optional_patterns(native) else {
			return 0;
		};
		let value = specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target));
		absent.len().min(present.len() + value)
	}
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Optional);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Optional);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::ast::Ident;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
		TsDefault, TsWireCodec, VALUE,
	};

	use super::{Optional, optional_patterns};
	use crate::natives::no_view;

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Optional {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Optional {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			no_view(ctx)?;
			let (present, absent) = optional_patterns(ctx.core.native)?;
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("optional value type")?;
			let value = value_use.target;
			let slot = Ident::new(VALUE);
			let read_value =
				ctx.core
					.slot_new(&slot, quote!($(ctx.deserialize_call(value_use))?));
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let (p, a) = (&present.literal(), &absent.literal());
			let write = &present.writer();
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					match _0 {
						Some(v) => {
							$write(output, $p);
							$(ctx.core.names.serialize(value))(v, output)
						}
						None => {
							$write(output, $a);
							Ok(())
						}
					}
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
					Ok(match $(present.chooser())(input, &[$p, $a])? {
						0 => Some($read_value),
						_ => None,
					})
				}

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
					match _0 {
						Some(v) => $(present.len().to_string()) + $(ctx.core.names.sized(value, quote!(v))),
						None => $(absent.len().to_string()),
					}
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Optional {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Optional {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let (present, absent) = optional_patterns(ctx.core.native)?;
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("optional value type")?;
			let value = value_use.target;
			let slot = Ident::new(VALUE);
			let read_value = ctx.core.slot_new(&slot, ctx.deserialize_call(value_use));
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let (p, a) = (&present.ts_literal(), &absent.ts_literal());
			let write = &present.ts_writer(ctx);
			let choose = &present.ts_chooser(ctx);
			let v_ref = if ctx.core.boxed(&slot) {
				quote!(_0.value)
			} else {
				quote!(_0)
			};
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					if (_0 !== null) {
						$write(output, $p);
						$(ctx.core.names.serialize(value))($(&v_ref), output);
					} else {
						$write(output, $a);
					}
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					return $choose(input, [$p, $a]) === 0 ? $read_value : null;
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return _0 !== null ? $(present.len().to_string()) + $(ctx.core.names.sized(value, quote!($v_ref))) : $(absent.len().to_string());
				}
			})
		}
	}
}
