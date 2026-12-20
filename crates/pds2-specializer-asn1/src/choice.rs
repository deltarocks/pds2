use anyhow::{Context as _, Result, anyhow, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::hir::HirSpecializerCtx;
use pds2_core::mir;
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, FunctionCodegen, Projection, RustCodecCx, RustCx, RustRepr,
	RustWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

use crate::Asn1Codec;
use crate::code::{asn1, check, error, tag_pattern};
use crate::tags::{Tags, distinct};

#[derive(Clone, Copy)]
pub struct Choice;

struct Arm<'a> {
	name: &'a Ident,
	ty: &'a mir::Type,
	tags: Tags,
}

fn arms<'n>(types: &mir::TypeMap, native: &'n mir::NativeType) -> Result<Vec<Arm<'n>>> {
	ensure!(
		!native.fields.is_empty(),
		"a choice needs at least one variant"
	);
	let tags = distinct(types, native.fields.iter().map(|(n, t)| (n, t.target)))?;
	Ok(native
		.fields
		.iter()
		.zip(tags)
		.map(|((name, ty), (_, tags))| Arm { name, ty, tags })
		.collect())
}

impl AstHir for Choice {
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		let mut out = Projection::default();
		for f in ctx.body {
			let name = f.expect_name()?;
			let ty =
				f.ty.clone()
					.ok_or_else(|| anyhow!("choice variant {name:?} has no type"))?;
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
		if let Some(types) = env.types {
			arms(types, env.native)?;
		}
		let variants = env
			.native
			.fields
			.iter()
			.map(|(name, ty)| {
				Variant::with_payload(
					name.clone(),
					Type::ref_boxable(ty.target, name.clone(), BoxCost::Low),
				)
			})
			.collect();
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::Tagged)).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Choice);
pds2_core::delegate_value_model_ir!(Choice);
pds2_core::delegate_lean_struct_ir!(Choice);
pds2_core::delegate_rust_struct_ir!(Choice);

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Choice {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Choice {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		check(ctx)?;
		let arms = arms(ctx.core.types, ctx.core.native)?;
		let names = ctx.core.names;
		let a = &asn1();
		let (pinput, poutput, presult) = ctx.io();
		let v = |arm: &Arm| ctx.core.variant(arm.name.as_str());
		let de = arms.iter().map(|arm| {
			let pattern = match &arm.tags {
				Tags::Any => quote!(_),
				Tags::Of(t) => tag_pattern(t),
			};
			let read = ctx.core.slot_new(arm.name, quote!($(ctx.deserialize_call(arm.ty))?));
			quote!($pattern => Ty::$(v(arm))($read),)
		});
		let exhaustive = arms.iter().any(|arm| arm.tags == Tags::Any);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))(_0: &Ty, output: &mut $poutput) -> $(&presult)<()> {
				match _0 {
					$(for arm in &arms join($['\r']) => Ty::$(v(arm))(v) => $(names.serialize(arm.ty.target))(v, output),)
				}
			}

			pub fn $(ctx.func("deserialize"))(input: &mut $pinput) -> $(&presult)<Ty> {
				Ok(match $a::tag(input)? {
					$(for d in de join($['\r']) => $d)
					$(if !exhaustive => _ => return Err($(error("NoArmMatched")).into()),)
				})
			}

			pub fn $(ctx.func("size_of"))(_0: &Ty) -> usize {
				match _0 {
					$(for arm in &arms join($['\r']) => Ty::$(v(arm))(v) => $(names.size_of(arm.ty.target))(v),)
				}
			}
		})
	}
}

impl pds2_core::codec::CodecLowering for Choice {
	fn lower(&self, cx: &pds2_core::codec::LoweringCx) -> Result<pds2_core::codec::CodecIr> {
		use pds2_core::codec::{
			CodecError, ConstructKind, IrConst, IrExpr, IrPattern, IrType, MirScope, Op,
		};
		use crate::wire::{Asn1Op, extern_op};

		let arms = arms(cx.types, cx.native)?;
		let name = cx.name(cx.id);

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut enc_arms = Vec::with_capacity(arms.len());
		for arm in &arms {
			let pv = cx.fresh_var();
			let mut blk = enc.sub();
			cx.encode_use(&mut blk, arm.ty, IrExpr::Var(pv), &enc_scope)
				.with_context(|| format!("variant {:?}", arm.name))?;
			enc_arms.push((
				IrPattern::Variant {
					name: arm.name.clone(),
					payloads: vec![IrPattern::Bind(pv, IrType::Pds(arm.ty.target))],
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
		let arm_tags = arms.iter().map(|a| a.tags.clone()).collect();
		let peeked = dec.let_(
			"peeked",
			IrType::Tuple(vec![IrType::INT, IrType::INT]),
			extern_op(
				Asn1Op::PeekArm {
					arms: arm_tags,
					name,
				},
				vec![],
			),
		);
		let idx = IrExpr::TupleGet {
			tuple: Box::new(peeked),
			index: 0,
		};
		let mut dec_arms = Vec::with_capacity(arms.len() + 1);
		for (i, arm) in arms.iter().enumerate() {
			let mut blk = dec.sub();
			let value = cx
				.decode_use(&mut blk, arm.name.as_str(), arm.ty, &dec_scope)
				.with_context(|| format!("variant {:?}", arm.name))?;
			dec_arms.push((
				IrPattern::Const(IrConst::Int(i as i128)),
				blk.finish(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Variant(arm.name.clone(), vec![value]),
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
				scrutinee: idx,
				arms: dec_arms,
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
