use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds2_core::ast::Ident;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrPattern, IrType,
	LoweringCx, MirScope, Op,
};
use pds2_core::hir::{self, HirSpecializerCtx};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, BoxCost, Projection};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

use crate::pattern::{Pattern, lh_arg, pattern, prefix_free};

#[derive(Clone, Copy)]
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

impl CodecLowering for Choice {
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

pds2_core::delegate_rust_codec_ir!(Choice);
pds2_core::delegate_ts_codec_ir!(Choice);

