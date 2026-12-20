use anyhow::{Context as _, Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::lang::{Rust, rust};
#[cfg(not(prefer_ir))]
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrPattern, IrType,
	LoweringCx, MirScope, Op, SizeCx,
};
#[cfg(not(prefer_ir))]
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
#[cfg(not(prefer_ir))]
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, BoxCost, Projection};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
	TsDefault, TsWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

#[cfg(not(prefer_ir))]
use crate::natives::{invalid, no_view};
use crate::pattern::{Pattern, lh_arg, pattern, prefix_free};

pub struct Choice;

pub struct Arm<'a> {
	pub name: &'a Ident,
	pub bits: Pattern,
	pub ty: &'a mir::Type,
}

pub fn arms(native: &mir::NativeType) -> Result<Vec<Arm<'_>>> {
	let lh = lh_arg(native)?;
	let arms = native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let bits = match item.constant("bits") {
				Some(v) if let Some(b) = v.bits() => {
					pattern(b, lh).with_context(|| format!("choice arm {name:?}"))?
				}
				other => {
					bail!("choice arm {name:?} needs a `bits` bit string like 'b01, got {other:?}")
				}
			};
			Ok(Arm { name, bits, ty })
		})
		.collect::<Result<Vec<_>>>()?;
	ensure!(!arms.is_empty(), "a choice needs at least one variant");
	prefix_free(&arms.iter().map(|a| (a.name, &a.bits)).collect::<Vec<_>>())?;
	Ok(arms)
}

impl AstHir for Choice {
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		let mut out = Projection::default();
		for f in ctx.body {
			let name = f.expect_name()?;
			ensure!(
				f.constant("bits").and_then(hir::Value::bits).is_some(),
				"choice arm {name:?} needs a `bits` bit string like 'b01"
			);
			let ty =
				f.ty.clone()
					.ok_or_else(|| anyhow!("choice arm {name:?} has no type"))?;
			out.fields.push((name.clone(), ty));
		}
		Ok(out)
	}
}

impl StructLowering for Choice {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			arms(env.native)?;
		}
		let variants = env
			.native
			.fields
			.iter()
			.map(|(name, ty)| {
				if env.is_void(ty.target) {
					Variant::unit(name.clone())
				} else {
					Variant::with_payload(
						name.clone(),
						Type::ref_boxable(ty.target, name.clone(), BoxCost::Low),
					)
				}
			})
			.collect();
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::Tagged)).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Choice);
pds2_core::delegate_value_model_ir!(Choice);
pds2_core::delegate_lean_struct_ir!(Choice);
pds2_core::delegate_rust_struct_ir!(Choice);
pds2_core::delegate_ts_struct_ir!(Choice);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Choice);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Choice {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Choice {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let arms = arms(ctx.core.native)?;
		let names = ctx.core.names;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let write = &arms[0].bits.writer();
		let mut ser = Vec::new();
		let mut de = Vec::new();
		let mut size = Vec::new();
		for (i, arm) in arms.iter().enumerate() {
			let v = &ctx.core.variant(arm.name.as_str());
			let p = &arm.bits.literal();
			let len = &arm.bits.len().to_string();
			let index = i.to_string();
			if ctx.core.types.is_void(arm.ty.target) {
				ser.push(layout::arm(
					quote!(Ty::$v),
					vec![],
					quote!($write(output, $p)),
					2,
				));
				de.push(layout::arm(quote!($index), vec![], quote!(Ty::$v), 2));
				size.push(layout::arm(quote!(Ty::$v), vec![], quote!($len), 2));
			} else {
				let target = arm.ty.target;
				let read = ctx.core.slot_new(arm.name, quote!($(ctx.deserialize_call(arm.ty))?));
				ser.push(quote! {
					Ty::$v(v) => {
						$write(output, $p);
						$(names.serialize(target))(v, output)?;
					}
				});
				de.push(layout::arm(
					quote!($index),
					vec![],
					layout::call(quote!(Ty::$v), vec![read]),
					2,
				));
				size.push(layout::arm(
					quote!(Ty::$v(v)),
					vec![],
					quote!($len + $(names.sized(target, quote!(v)))),
					2,
				));
			}
		}
		let patterns =
			quote!(&$(layout::array("[", arms.iter().map(|a| a.bits.literal()).collect())));
		let choose = layout::call(arms[0].bits.chooser(), vec![quote!(input), patterns]);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				match _0 {
					$(for s in ser join($['\r']) => $s)
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				Ok(match $choose? {
					$(for d in de join($['\r']) => $d)
					_ => return Err($(invalid("NoArmMatched"))),
				})
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				match _0 {
					$(for s in size join($['\r']) => $s)
				}
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Choice);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Choice {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Choice {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let arms = arms(ctx.core.native)?;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("errors");
		let write = &arms[0].bits.ts_writer(ctx);
		let mut ser = Vec::new();
		let mut de = Vec::new();
		let mut size = Vec::new();
		for (i, arm) in arms.iter().enumerate() {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(arm.name.as_str()))));
			let p = &arm.bits.ts_literal();
			let len = &arm.bits.len().to_string();
			let index = i.to_string();
			if ctx.core.types.is_void(arm.ty.target) {
				ser.push(quote! {
					case $(&kind):
						$write(output, $p);
						return;
				});
				de.push(quote! {
					case $index:
						return { kind: $(&kind) };
				});
				size.push(quote! {
					case $(&kind):
						return $len;
				});
			} else {
				let target = arm.ty.target;
				let read = ctx.core.slot_new(arm.name, ctx.deserialize_call(arm.ty));
				let v_ref = if ctx.core.boxed(arm.name) {
					quote!(_0.value.value)
				} else {
					quote!(_0.value)
				};
				ser.push(quote! {
					case $(&kind):
						$write(output, $p);
						$(names.serialize(target))($(&v_ref), output);
						return;
				});
				de.push(quote! {
					case $index:
						return { kind: $(&kind), value: $read };
				});
				size.push(quote! {
					case $(&kind):
						return $len + $(names.sized(target, quote!($v_ref)));
				});
			}
		}
		let patterns = layout::array("[", arms.iter().map(|a| a.bits.ts_literal()).collect());
		let choose = layout::call(arms[0].bits.ts_chooser(ctx), vec![quote!(input), patterns]);
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				switch (_0.kind) $(layout::block(ser))
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				switch ($choose) {
					$(for d in de join($['\r']) => $d)
					default:
						throw new $perror.NoArmMatched.Error();
				}
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				switch (_0.kind) $(layout::block(size))
			}
		})
	}
}

impl CodecLowering for Choice {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		arms(native).map_or(0, |arms| {
			arms.iter()
				.map(|a| a.bits.len() + cx.min_size(a.ty.target))
				.min()
				.unwrap_or(0)
		})
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let arms = arms(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut enc_arms = Vec::with_capacity(arms.len());
		for arm in &arms {
			let mut blk = enc.sub();
			blk.do_(Op::WriteBitPattern(arm.bits.to_ir()));
			let payloads = if cx.types.is_void(arm.ty.target) {
				vec![]
			} else {
				let pv = cx.fresh_var();
				cx.encode_use(&mut blk, arm.ty, IrExpr::Var(pv), &enc_scope)
					.with_context(|| format!("variant {:?}", arm.name))?;
				vec![IrPattern::Bind(pv, IrType::Pds(arm.ty.target))]
			};
			enc_arms.push((
				IrPattern::Variant {
					name: arm.name.clone(),
					payloads,
				},
				blk.finish_unit(),
			));
		}
		enc.do_(Op::Match {
			scrutinee: IrExpr::SelfVal,
			arms: enc_arms,
		});

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let patterns = arms.iter().map(|a| a.bits.to_ir()).collect();
		let chosen = dec.let_("chosen", IrType::INT, Op::ChooseBitPattern(patterns));
		let mut dec_arms = Vec::with_capacity(arms.len() + 1);
		for (i, arm) in arms.iter().enumerate() {
			let mut blk = dec.sub();
			let payload = if cx.types.is_void(arm.ty.target) {
				vec![]
			} else {
				let val = cx
					.decode_use(&mut blk, arm.name.as_str(), arm.ty, &dec_scope)
					.with_context(|| format!("variant {:?}", arm.name))?;
				vec![val]
			};
			dec_arms.push((
				IrPattern::Const(IrConst::Int(i as i128)),
				blk.finish(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Variant(arm.name.clone(), payload),
				}),
			));
		}
		let mut err_blk = dec.sub();
		err_blk.fail(CodecError::runtime("NoArmMatched"));
		dec_arms.push((IrPattern::Wildcard, err_blk.finish_unit()));
		let ret = dec.let_(
			"choice",
			IrType::Pds(cx.id),
			Op::Match {
				scrutinee: chosen,
				arms: dec_arms,
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
