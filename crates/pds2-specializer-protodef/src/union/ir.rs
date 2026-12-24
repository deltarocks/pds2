use anyhow::{Context as _, Result, anyhow, bail};
use pds2_core::ast::Ident;
use pds2_core::codec::{
	Block, CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrPattern, IrType,
	LoweringCx, MirScope, Op,
};
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Expr};

use super::{ArmMatch, TAG, TagView, Union, view};

pub(super) fn lower_tag_of(
	cx: &LoweringCx,
	id: TypeId,
	native: &mir::NativeType,
	base: IrExpr,
) -> Result<IrExpr> {
	let u = view(native).ok_or_else(|| anyhow!("malformed union"))?;
	let mut arms = Vec::new();
	for (matcher, arm, ty) in &u.arms {
		if cx.reg.is_never(cx.types, ty.target) {
			continue;
		}
		let ArmMatch::Const(value) = matcher else {
			bail!(
				"cannot reconstruct tag for pattern-matched variant {arm:?} of {}",
				cx.name(id)
			);
		};
		let built = cx
			.elab
			.build(u.tag_type, &Expr::Const(value.clone()))
			.with_context(|| format!("tag of variant {arm:?}"))?;
		let payloads = if cx.types.is_void(ty.target) {
			vec![]
		} else {
			vec![IrPattern::Wildcard]
		};
		arms.push((
			IrPattern::Variant {
				name: (*arm).clone(),
				payloads,
			},
			IrExpr::Const(IrConst::Pds(mir::ConstVal::from_expr(&built)?)),
		));
	}
	if let Some((def_name, ty)) = u.default
		&& !cx.reg.is_never(cx.types, ty.target)
	{
		let tag_var = cx.fresh_var();
		let mut tag = IrExpr::Var(tag_var);
		let payloads = if let Some(value) = u.default_tag {
			let scope = MirScope::with_self(ty.target, tag);
			tag = cx.lower_mir(value, &scope).context("tag of default")?;
			vec![IrPattern::Bind(tag_var, IrType::Pds(ty.target))]
		} else if cx.types.is_void(ty.target) {
			vec![IrPattern::Bind(tag_var, IrType::Pds(u.tag_type))]
		} else {
			vec![
				IrPattern::Bind(tag_var, IrType::Pds(u.tag_type)),
				IrPattern::Wildcard,
			]
		};
		arms.push((
			IrPattern::Variant {
				name: def_name.clone(),
				payloads,
			},
			tag,
		));
	}
	Ok(IrExpr::VirtualCall {
		ty: id,
		name: Ident::new("tag"),
		base: Box::new(base.clone()),
		body: Box::new(IrExpr::MatchExpr {
			scrutinee: Box::new(base),
			arms,
		}),
	})
}

fn build_decode_arm(
	cx: &LoweringCx,
	arm_name: &Ident,
	ty: &mir::Type,
	tag_for_default: Option<IrExpr>,
	arm_scope: &MirScope,
) -> Result<Block> {
	let mut blk = cx.block();
	let mut payload: Vec<IrExpr> = tag_for_default.into_iter().collect();
	if !cx.types.is_void(ty.target) {
		let partial = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Variant(arm_name.clone(), payload.clone()),
		};
		let mut sub_scope = arm_scope.clone();
		sub_scope.self_val = Some((cx.id, partial));
		let val = cx
			.decode_use(&mut blk, arm_name.as_str(), ty, &sub_scope)
			.with_context(|| format!("variant {arm_name:?}"))?;
		payload.push(val);
	}
	Ok(blk.finish(IrExpr::Construct {
		ty: cx.id,
		kind: ConstructKind::Variant(arm_name.clone(), payload),
	}))
}

impl CodecLowering for Union {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let u = view(cx.native).ok_or_else(|| anyhow!("malformed union"))?;
		let conds = cx.elab.exprs(cx.id)?;

		// Encode: match directly on `SelfVal` so Rust/TS `serialize` & `size_of`
		// never require external `args`, while still validating external tags for
		// the interpreter and Lean model.
		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let is_external = matches!(u.tag, TagView::External(_));
		let never = |ty: &mir::Type| cx.reg.is_never(cx.types, ty.target);
		let live_default = u.default.filter(|(_, ty)| !never(ty));
		let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && live_default.is_none();

		if is_empty {
			enc.fail(CodecError::runtime_ctx(
				"EmptyUnion",
				format!("{} has no values", cx.name(cx.id)),
			));
		} else {
			let enc_tag = match u.tag {
				TagView::Inline(t) => {
					let tag_expr = lower_tag_of(cx, cx.id, cx.native, IrExpr::SelfVal)?;
					let tag_var = enc.let_val("tag", IrType::Pds(u.tag_type), tag_expr);
					cx.encode_use(&mut enc, t, tag_var.clone(), &enc_scope)
						.context("tag")?;
					tag_var
				}
				TagView::External(f) => {
					let tag_expr = cx
						.lower_mir(&Expr::Field(f.clone()), &enc_scope)
						.context("tag")?;
					enc.let_val("tag", IrType::Pds(u.tag_type), tag_expr)
				}
			};
			let enc_base_scope = enc_scope.with_var(Ident::new("tag"), enc_tag.clone());
			let mut enc_arms: Vec<(IrPattern, Block)> = Vec::new();
			let mut cond_iter = conds.iter();
			for (matcher, arm_name, ty) in &u.arms {
				let cond_opt = match matcher {
					ArmMatch::Const(_) => Some(
						cond_iter
							.next()
							.ok_or_else(|| anyhow!("missing union condition"))?,
					),
					ArmMatch::Pattern(_) => None,
				};
				if never(ty) {
					continue;
				}
				let (payloads, payload_expr) = if cx.types.is_void(ty.target) {
					(
						vec![],
						IrExpr::Construct {
							ty: ty.target,
							kind: ConstructKind::Record(vec![]),
						},
					)
				} else {
					let pv = cx.fresh_var();
					(
						vec![IrPattern::Bind(pv, IrType::Pds(ty.target))],
						IrExpr::Var(pv),
					)
				};
				let mut arm_blk = enc.sub();
				match matcher {
					ArmMatch::Const(_) => {
						if is_external {
							let cond_scope =
								enc_scope.with_var(Ident::new(TAG), enc_tag.clone());
							let cond = cx.lower_mir(cond_opt.unwrap(), &cond_scope)?;
							arm_blk.guard(
								cond,
								CodecError::runtime_ctx("TagMismatch", format!(
									"variant of {} disagrees with its tag, which selects {arm_name:?}",
									cx.name(cx.id)
								)),
							);
						}
						cx.encode_use(&mut arm_blk, ty, payload_expr, &enc_base_scope)
							.with_context(|| format!("variant {arm_name:?}"))?;
					}
					ArmMatch::Pattern(pat) => {
						let mut bound = Vec::new();
						let ir_pat = cx.lower_pattern(pat, &mut bound)?;
						let arm_scope = enc_base_scope.with_vars(bound);
						let mut ok_blk = arm_blk.sub();
						cx.encode_use(&mut ok_blk, ty, payload_expr, &arm_scope)
							.with_context(|| format!("variant {arm_name:?}"))?;
						let mut err_blk = arm_blk.sub();
						err_blk.fail(CodecError::runtime_ctx("TagMismatch", format!(
							"variant of {} disagrees with its tag, which selects {arm_name:?}",
							cx.name(cx.id)
						)));
						arm_blk.do_(Op::Match {
							scrutinee: enc_tag.clone(),
							arms: vec![
								(ir_pat, ok_blk.finish_unit()),
								(IrPattern::Wildcard, err_blk.finish_unit()),
							],
						});
					}
				}
				enc_arms.push((
					IrPattern::Variant {
						name: (*arm_name).clone(),
						payloads,
					},
					arm_blk.finish_unit(),
				));
			}
			if let Some((def_name, ty)) = live_default {
				let (payloads, payload_expr) = if cx.types.is_void(ty.target) {
					(
						vec![IrPattern::Wildcard],
						IrExpr::Construct {
							ty: ty.target,
							kind: ConstructKind::Record(vec![]),
						},
					)
				} else {
					let pv = cx.fresh_var();
					let mut payloads = vec![IrPattern::Bind(pv, IrType::Pds(ty.target))];
					if u.default_tag.is_none() {
						payloads.insert(0, IrPattern::Wildcard);
					}
					(payloads, IrExpr::Var(pv))
				};
				let mut def_blk = enc.sub();
				if is_external || u.default_tag.is_some() {
					let mut cond_iter = conds.iter();
					for (matcher, arm_name, _) in &u.arms {
						match matcher {
							ArmMatch::Const(_) => {
								let c = cond_iter
									.next()
									.ok_or_else(|| anyhow!("missing union condition"))?;
								let cond_scope =
									enc_scope.with_var(Ident::new(TAG), enc_tag.clone());
								let cond = cx.lower_mir(c, &cond_scope)?;
								def_blk.guard(
									IrExpr::Not(Box::new(cond)),
									CodecError::runtime_ctx("TagMismatch", format!(
										"variant of {} disagrees with its tag, which selects {arm_name:?}",
										cx.name(cx.id)
									)),
								);
							}
							ArmMatch::Pattern(pat) => {
								let mut bound = Vec::new();
								let ir_pat = cx.lower_pattern(pat, &mut bound)?;
								let mut err_blk = def_blk.sub();
								err_blk.fail(CodecError::runtime_ctx("TagMismatch", format!(
									"variant of {} disagrees with its tag, which selects {arm_name:?}",
									cx.name(cx.id)
								)));
								def_blk.do_(Op::Match {
									scrutinee: enc_tag.clone(),
									arms: vec![
										(ir_pat, err_blk.finish_unit()),
										(IrPattern::Wildcard, Block::empty()),
									],
								});
							}
						}
					}
				}
				cx.encode_use(&mut def_blk, ty, payload_expr, &enc_base_scope)
					.with_context(|| format!("variant {def_name:?}"))?;
				enc_arms.push((
					IrPattern::Variant {
						name: def_name.clone(),
						payloads,
					},
					def_blk.finish_unit(),
				));
			}
			enc.do_(Op::Match {
				scrutinee: IrExpr::SelfVal,
				arms: enc_arms,
			});
		}

		// Decode
		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let dec_tag = match u.tag {
			TagView::Inline(t) => cx
				.decode_use(&mut dec, "tag", t, &dec_scope)
				.context("tag")?,
			TagView::External(f) => {
				let tag_expr = cx
					.lower_mir(&Expr::Field(f.clone()), &dec_scope)
					.context("tag")?;
				dec.let_val("tag", IrType::Pds(u.tag_type), tag_expr)
			}
		};
		let dec_base_scope = dec_scope.with_var(Ident::new("tag"), dec_tag.clone());
		let mut dec_else = match u.default {
			Some((def_name, ty)) => {
				let tag = u.default_tag.is_none().then(|| dec_tag.clone());
				build_decode_arm(cx, def_name, ty, tag, &dec_base_scope)?
			}
			None => {
				let mut eb = cx.block();
				eb.fail(CodecError::runtime_ctx(
					"NoArmMatched",
					format!("{} has no variant for tag", cx.name(cx.id)),
				));
				eb.finish_unit()
			}
		};
		let mut cond_idx = conds.len();
		for (matcher, arm_name, ty) in u.arms.iter().rev() {
			match matcher {
				ArmMatch::Const(_) => {
					cond_idx = cond_idx
						.checked_sub(1)
						.ok_or_else(|| anyhow!("missing union condition"))?;
					let cond_scope = dec_scope.with_var(Ident::new(TAG), dec_tag.clone());
					let cond = cx.lower_mir(&conds[cond_idx], &cond_scope)?;
					let then_blk = build_decode_arm(cx, arm_name, ty, None, &dec_base_scope)?;
					let mut wrapper = cx.block();
					let res = wrapper.let_(
						"res",
						IrType::Pds(cx.id),
						Op::If {
							cond,
							then_blk,
							else_blk: dec_else,
						},
					);
					dec_else = wrapper.finish(res);
				}
				ArmMatch::Pattern(pat) => {
					let mut bound = Vec::new();
					let ir_pat = cx.lower_pattern(pat, &mut bound)?;
					let arm_scope = dec_base_scope.with_vars(bound);
					let then_blk = build_decode_arm(cx, arm_name, ty, None, &arm_scope)?;
					let mut wrapper = cx.block();
					let res = wrapper.let_(
						"res",
						IrType::Pds(cx.id),
						Op::Match {
							scrutinee: dec_tag.clone(),
							arms: vec![(ir_pat, then_blk), (IrPattern::Wildcard, dec_else)],
						},
					);
					dec_else = wrapper.finish(res);
				}
			}
		}
		let dec_ret = dec.let_(
			"union_val",
			IrType::Pds(cx.id),
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(true)),
				then_blk: dec_else,
				else_blk: Block::empty(),
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(dec_ret)))
	}
}
