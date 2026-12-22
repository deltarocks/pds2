use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};
use pds2_core::ast::Ident;
use pds2_core::codec::builder::bool_;
use pds2_core::codec::{
	Block, CodecIr, CodecLowering, ConstructKind, IrExpr, IrPattern, IrType, LoweringCx, MirScope,
	Op,
};
use pds2_core::specializer::{BoxCost, Scalar, VALUE, ViewPolicy, specialization_use};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

#[derive(Clone, Copy)]
pub struct OptionP;

impl StructLowering for OptionP {
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let value = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("option value type"))?
			.target;
		env.check_helper("Present", Scalar::Bool)?;
		Ok(StructIr::alias(Type::option(Type::ref_boxable(
			value,
			Ident::new(VALUE),
			BoxCost::Low,
		))))
	}
}

impl Upgrade for OptionP {
	fn name(&self) -> String {
		"option".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::option".to_owned()),
			default: NativeSigVariant {
				value_generic: true,
				..Default::default()
			},
			variants: BTreeMap::from([
				(
					"inline".to_owned(),
					NativeSigVariant {
						is_default: true,
						..Default::default()
					},
				),
				(
					"external".to_owned(),
					NativeSigVariant {
						args: BTreeSet::from(["present".to_owned()]),
						arg_types: BTreeMap::from([("present".to_owned(), "Present")]),
						..Default::default()
					},
				),
			]),
			..Default::default()
		}
	}
}

impl CodecLowering for OptionP {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let external = cx.variant() == "external";

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut some_blk = enc.sub();
		let inner_v = cx.fresh_var();
		if !external {
			let present_ty = cx.specialization_use("Present")?.target;
			cx.encode_type(
				&mut some_blk,
				present_ty,
				IrExpr::BoolVal {
					ty: present_ty,
					val: Box::new(bool_(true)),
				},
			)?;
		}
		cx.encode_use(&mut some_blk, value, IrExpr::Var(inner_v), &enc_scope)?;
		let mut none_blk = enc.sub();
		if !external {
			let present_ty = cx.specialization_use("Present")?.target;
			cx.encode_type(
				&mut none_blk,
				present_ty,
				IrExpr::BoolVal {
					ty: present_ty,
					val: Box::new(bool_(false)),
				},
			)?;
		}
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
		let present = if external {
			let e = if let Some((_, expr)) = cx
				.native
				.ref_args
				.iter()
				.find(|(n, _)| n.as_str() == "present")
			{
				cx.lower_mir(expr, &dec_scope)?
			} else if cx.types[cx.id]
				.params
				.iter()
				.any(|(n, _)| n.as_str() == "present")
			{
				IrExpr::Param(Ident::new("present"))
			} else {
				bail!("{} has no present argument", cx.name(cx.id));
			};
			dec.let_val("present", IrType::Bool, IrExpr::AsBool(Box::new(e)))
		} else {
			let present_ty = cx.specialization_use("Present")?.target;
			let raw = cx.decode_type(&mut dec, "present_raw", present_ty)?;
			dec.let_val("present", IrType::Bool, IrExpr::AsBool(Box::new(raw)))
		};
		let mut then_blk = dec.sub();
		let inner = cx.decode_use(&mut then_blk, "inner", value, &dec_scope)?;
		let some_val = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		let none_val = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Variant(Ident::new("none"), vec![]),
		};
		let ret = dec.let_(
			"opt",
			IrType::Pds(cx.id),
			Op::If {
				cond: present,
				then_blk: then_blk.finish(some_val),
				else_blk: Block::ret(none_val),
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(OptionP);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(OptionP);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Context as _, Result};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::ast::Ident;
	use pds2_core::generator::layout;
	use pds2_core::lang::JavaScript;
	use pds2_core::specializer::ts::{Ctx, Tokens};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, Scalar, TsCodecCx,
		TsDefault, TsWireCodec, VALUE,
	};

	use super::OptionP;

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for OptionP {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl OptionP {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			let value_use = ctx
				.core
				.specialization_use("Value")
				.context("option value type")?;
			let value = value_use.target;
			let value_slot = Ident::new(VALUE);
			let read_value =
				ctx.core
					.slot_new(&value_slot, quote!($(ctx.deserialize_call(value_use))?));
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
			let lt = &ctx.lt();
			let this = &ctx.this();
			if ctx.core.variant.as_str() == "external" {
				let present = &ctx.core.arg("present");
				return Ok(quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						if let Some(v) = _0 {
							$(ctx.core.names.serialize(value))(v, output)?;
						}
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
						Ok(if *args.$present {
							Some($read_value)
						} else {
							None
						})
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						match _0 {
							Some(v) => $(ctx.core.names.sized(value, quote!(v))),
							None => 0,
						}
					}
				});
			}
			let boolean = ctx.core.helper("Present", Scalar::Bool)?;
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(ctx.core.names.serialize(boolean))(&_0.is_some(), output)?;
					if let Some(v) = _0 {
						$(ctx.core.names.serialize(value))(v, output)?;
					}
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
					Ok(if $(ctx.core.names.deserialize(boolean))(input)? {
						Some($read_value)
					} else {
						None
					})
				}

				pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					let mut n = $(ctx.core.names.sized(boolean, quote!(&_0.is_some())));
					if let Some(v) = _0 {
						n += $(ctx.core.names.sized(value, quote!(v)));
					}
					n
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for OptionP {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl OptionP {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
			let value_use = ctx.core.specialization_use(VALUE).context("option value type")?;
			let value = value_use.target;
			let slot = Ident::new(VALUE);
			let inner = if ctx.core.boxed(&slot) {
				quote!(_0.value)
			} else {
				quote!(_0)
			};
			let read = ctx.core.slot_new(&slot, ctx.deserialize_call(value_use));
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			if ctx.core.variant.as_str() == "external" {
				let present = &ctx.core.arg("present");
				return Ok(quote! {
					export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
						if (_0 !== null) {
							$(ctx.core.names.serialize(value))($(&inner), output);
						}
					}

					export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
						return $(layout::ternary(quote!($present), read, quote!(null), layout::TS_TAB + "return ".len(), quote!(;)))
					}

					export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
						return _0 !== null ? $(ctx.core.names.sized(value, quote!($(&inner)))) : 0;
					}
				});
			}
			let boolean = ctx.core.helper("Present", Scalar::Bool)?;
			Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$(ctx.core.names.serialize(boolean))(_0 !== null, output);
					if (_0 !== null) {
						$(ctx.core.names.serialize(value))($(&inner), output);
					}
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					return $(layout::ternary(quote!($(ctx.core.names.deserialize(boolean))(input)), read, quote!(null), layout::TS_TAB + "return ".len(), quote!(;)))
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					let n = $(ctx.core.names.sized(boolean, quote!(_0 !== null)));
					if (_0 !== null) {
						n += $(ctx.core.names.sized(value, quote!($(&inner))));
					}
					return n;
				}
			})
		}
	}
}
