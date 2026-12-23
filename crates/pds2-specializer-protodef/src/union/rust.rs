use std::collections::BTreeMap;

use anyhow::{Result, anyhow, bail};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use crate::natives::{is_constant, sized_count};
use pds2_core::ast::FieldRefSegment;
use pds2_core::codec::CodecRuntime;
use pds2_core::generator::layout;
use pds2_core::generator::rust::ahead;
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::struct_ir::resolve_struct_ir;
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, Scalar,
};

use super::{ArmMatch, TAG, TagView, Union, UnionView, arm_conds, binds_tag, view};

fn variant_read(v: &str, overflowed: rust::Tokens, plain: rust::Tokens) -> rust::Tokens {
	if "Ty::".len() + v.len() <= 10 {
		return quote!(Ty::$v($overflowed));
	}
	layout::call_at(
		quote!(Ty::$v),
		vec![plain],
		2 * layout::TAB + "return Ok();".len(),
	)
}

fn condition<L: layout::Layout>(cond: Tokens<L>) -> Tokens<L> {
	if L::text(&cond).contains('{') {
		quote!(($cond))
	} else {
		cond
	}
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MatchKind {
	Copy,
	Str,
	Ref,
}

fn match_patterns(
	ctx: &RustCodecCx,
	u: &UnionView,
) -> Result<Option<(MatchKind, Vec<rust::Tokens>, bool)>> {
	if u.arms.is_empty()
		|| !u
			.arms
			.iter()
			.all(|(m, _, _)| matches!(m, ArmMatch::Const(_)))
	{
		return Ok(None);
	}
	if ctx.code.exprs.len() != u.arms.len() {
		return Ok(None);
	}
	let types = ctx.core.types;
	let scalar = ctx.core.names.scalar(u.tag_type).or_else(|| {
		resolve_struct_ir(types, ctx.core.elab.reg, u.tag_type).ty.as_scalar().filter(|s| {
			*s == Scalar::String && types.nominal(u.tag_type).is_none()
		})
	});
	let kind = match scalar {
		Some(s)
			if s.is_number()
				&& !matches!(
					s,
					Scalar::F32 | Scalar::F64
				) =>
		{
			MatchKind::Copy
		}
		Some(Scalar::Bool) => MatchKind::Copy,
		Some(Scalar::String) => MatchKind::Str,
		None => MatchKind::Ref,
		_ => return Ok(None),
	};
	let mut pats = Vec::with_capacity(u.arms.len());
	let mut seen_true = false;
	let mut seen_false = false;
	for expr in ctx.code.exprs {
		let Expr::Eq(lhs, rhs) = expr else {
			return Ok(None);
		};
		if !matches!(lhs.as_ref(), Expr::Var(n, _) if n.as_str() == TAG) {
			return Ok(None);
		}
		let pat = match (kind, rhs.as_ref()) {
			(MatchKind::Copy, Expr::Construct(_, Construction::Literal(Value::Bool(b)))) => {
				if *b {
					seen_true = true;
					quote!(true)
				} else {
					seen_false = true;
					quote!(false)
				}
			}
			(MatchKind::Copy, Expr::Construct(_, Construction::Literal(_))) => {
				(ctx.core.lower)(rhs, false)?
			}
			(MatchKind::Str, Expr::Construct(_, Construction::Literal(Value::String(s)))) => {
				quote!($(quoted(s)))
			}
			(MatchKind::Ref, Expr::Construct(_, Construction::Variant(_, fields)))
				if fields.is_empty() =>
			{
				(ctx.core.lower)(rhs, false)?
			}
			_ => return Ok(None),
		};
		pats.push(pat);
	}
	let exhaustive = matches!(scalar, Some(Scalar::Bool))
		&& seen_true
		&& seen_false
		&& u.default.is_none();
	Ok(Some((kind, pats, exhaustive)))
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Union {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Union {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let this = &ctx.this();
		let is_inline = matches!(u.tag, TagView::Inline(_));
		let read_tag = match u.tag {
			TagView::External(f) => {
				let tag_param = match f.0.first().map(|i| &i.segment) {
					Some(FieldRefSegment::Arg(name)) => name.clone(),
					other => bail!("union tag should be an argument by codegen: {other:?}"),
				};
				quote!(let __tag = args.$(ctx.core.arg(tag_param.as_str()));)
			}
			TagView::Inline(t) => quote! {
				let __tagv = $(ctx.deserialize_call(t))?;
				let __tag = &__tagv;
			},
		};
		let write_tag = match u.tag {
			TagView::External(_) => quote!(),
			TagView::Inline(t) if u.default_tag.is_some() => quote! {
				let __tag = &virtual_tag(_0);
				$(names.serialize(t.target))(__tag, output)?;
			},
			TagView::Inline(t) => quote! {
				$(names.serialize(t.target))(&virtual_tag(_0), output)?;
			},
		};
		let tag_own_size = match u.tag {
			TagView::External(_) => None,
			TagView::Inline(t) => Some(quote!($(names.sized(t.target, quote!(&virtual_tag(_0)))))),
		};
		let tag_ty = u.tag_type;
		let tag_copy = names
			.scalar(tag_ty)
			.is_some_and(|s| s.is_number() || s == Scalar::Bool);
		let match_info = match_patterns(ctx, &u)?;
		let conds = if match_info.is_some() {
			Vec::new()
		} else {
			arm_conds(&ctx.core, &ctx.code, &u)?
		};
		let min = CodecRuntime::new(ctx.core.elab).min_size("bytes", ctx.core.id);
		let expect = (min > 0).then(|| quote!(input.expect($(min.to_string()))?;));
		let de_value = |u: &mir::Type, boxed: bool, used: usize| -> rust::Tokens {
			let wrap = if boxed { "Box::new()".len() } else { 0 };
			let read = quote!($(ctx.deserialize_at(u, used + wrap + 1))?);
			if boxed { quote!(Box::new($read)) } else { read }
		};
		let mut ser_arms: Vec<rust::Tokens> = Vec::new();
		let mut size_arms: Vec<rust::Tokens> = Vec::new();
		let mut de_branches: Vec<rust::Tokens> = Vec::new();
		let mut de_match_arms: Vec<rust::Tokens> = Vec::new();
		let arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 2);
		let size_indent = if is_inline { 3 } else { 2 };
		let size_arm =
			|pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, size_indent);
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(input, ty.target);
		for (idx, (matcher, variant, vty)) in u.arms.iter().enumerate() {
			let match_pat = match_info.as_ref().map(|(_, pats, _)| pats[idx].clone());
			if never(vty) {
				let thrown = quote!(match $(de_value(vty, false, 0)) {});
				if let Some(pat) = match_pat {
					de_match_arms.push(arm(pat, thrown));
				} else {
					let assert_cond = conds[idx].clone();
					de_branches.push(match matcher {
						ArmMatch::Const(_) => quote! {
							if $(condition(assert_cond)) {
								$thrown
							}
						},
						ArmMatch::Pattern(pat) => (ctx.core.match_branch)(quote!(__tag), pat, thrown)?,
					});
				}
				continue;
			}
			let v = ctx.core.variant(variant.as_str());
			if input.is_void(vty.target) {
				ser_arms.push(arm(quote!(Ty::$(&v)), quote!(Ok(()))));
				size_arms.push(size_arm(quote!(Ty::$(&v)), quote!(0)));
				if let Some(pat) = match_pat {
					de_match_arms.push(arm(pat, quote!(Ok(Ty::$(&v)))));
				} else {
					let assert_cond = conds[idx].clone();
					match matcher {
						ArmMatch::Const(_) => {
							de_branches.push(quote! {
								if $(condition(assert_cond)) {
									return Ok(Ty::$(&v));
								}
							});
						}
						ArmMatch::Pattern(pat) => {
							de_branches.push((ctx.core.match_branch)(
								quote!(__tag),
								pat,
								quote!(return Ok(Ty::$(&v));),
							)?);
						}
					}
				}
			} else {
				let boxed = ctx.core.boxed(variant);
				let check = match sized_count(ctx.core.types, vty).filter(|e| is_constant(e)) {
					Some(count) => {
						let call = layout::call(
							names.item(vty.target, "check_count"),
							vec![quote!(__v), (ctx.code.read)(count, false)],
						);
						quote!($call?;)
					}
					None => quote!(),
				};
				ser_arms.push(layout::arm(
					quote!(Ty::$(&v)(__v)),
					vec![check],
					quote!($(names.serialize(vty.target))(__v, output)),
					2,
				));
				size_arms.push(size_arm(
					quote!(Ty::$(&v)(__v)),
					quote!($(names.sized(vty.target, quote!(__v)))),
				));
				if let Some(pat) = match_pat {
					let read = variant_read(
						&v,
						de_value(
							vty,
							boxed,
							2 * layout::TAB + " => Ok(Ty::()),".len() + v.len(),
						),
						de_value(vty, boxed, 0),
					);
					de_match_arms.push(arm(pat, quote!(Ok($read))));
				} else {
					let assert_cond = conds[idx].clone();
					let read_ret = quote!(return Ok($(variant_read(&v, de_value(vty, boxed, 2 * layout::TAB + "return Ok(Ty::());".len() + v.len()), de_value(vty, boxed, 0)))););
					match matcher {
						ArmMatch::Const(_) => {
							de_branches.push(quote! {
								if $(condition(assert_cond)) {
									$read_ret
								}
							});
						}
						ArmMatch::Pattern(pat) => {
							de_branches.push((ctx.core.match_branch)(quote!(__tag), pat, read_ret)?);
						}
					}
				}
			}
		}
		let tag_clone = |t: &str| {
			if tag_copy {
				quote!(*$t)
			} else {
				quote!($t.clone())
			}
		};
		let default = u.default.filter(|(_, ty)| !never(ty));
		let de_default: rust::Tokens = if let Some((_, dty)) = u.default.filter(|(_, ty)| never(ty)) {
			quote!(match $(de_value(dty, false, 0)) {})
		} else if let Some((dname, dty)) = default {
			let d = ctx.core.variant(dname.as_str());
			let boxed = ctx.core.boxed(dname);
			let dpay = de_value(
				dty,
				boxed,
				layout::TAB + "Ok(Ty::(__tagv, ?))".len() + d.len(),
			);
			let tag_owned = if is_inline {
				quote!(__tagv)
			} else {
				tag_clone("__tag")
			};
			if input.is_void(dty.target) {
				ser_arms.push(arm(quote!(Ty::$(&d)(_)), quote!(Ok(()))));
				size_arms.push(size_arm(quote!(Ty::$(&d)(_)), quote!(0)));
				quote!(Ok(Ty::$(&d)($tag_owned)))
			} else if u.default_tag.is_some() {
				let taken = arm_conds(&ctx.core, &ctx.code, &u)?
					.into_iter()
					.map(|cond| {
						quote! {
							if $(condition(cond)) {
								return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "TagMismatch")) {}).into());
							}
						}
					})
					.collect();
				ser_arms.push(layout::arm(
					quote!(Ty::$(&d)(__v)),
					taken,
					quote!($(names.serialize(dty.target))(__v, output)),
					2,
				));
				size_arms.push(size_arm(
					quote!(Ty::$(&d)(__v)),
					quote!($(names.sized(dty.target, quote!(__v)))),
				));
				quote!(Ok($(layout::call(quote!(Ty::$(&d)), vec![dpay]))))
			} else {
				ser_arms.push(arm(
					quote!(Ty::$(&d)(_, __v)),
					quote!($(names.serialize(dty.target))(__v, output)),
				));
				size_arms.push(size_arm(
					quote!(Ty::$(&d)(_, __v)),
					quote!($(names.sized(dty.target, quote!(__v)))),
				));
				quote!(Ok($(layout::call(quote!(Ty::$(&d)), vec![tag_owned, dpay]))))
			}
		} else {
			quote!(Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "NoArmMatched")) {}).into()))
		};
		let reserve = ahead::reserve(ctx);
		let estimate = ahead::estimated(ctx, ctx.core.id).then(|| {
			let tag = match u.tag {
				TagView::External(_) => 0,
				TagView::Inline(t) => ahead::least_of(ctx, t.target),
			};
			let size_arm = |pat: rust::Tokens, ty: &mir::Type| {
				let mut size = ahead::estimate(ctx, ty.target, quote!(__v), quote!(__v));
				size.least += tag;
				(!size.more.is_empty()).then(|| quote!($pat => $(size.tokens()),))
			};
			let mut fixed: BTreeMap<usize, Vec<rust::Tokens>> = BTreeMap::new();
			let mut arms: Vec<rust::Tokens> = Vec::new();
			let variants = (u.arms.iter())
				.map(|(_, name, ty)| match input.is_void(ty.target) {
					true => (*name, *ty, quote!(), quote!()),
					false => (*name, *ty, quote!((__v)), quote!((_))),
				})
				.chain(u.default.map(|(name, ty)| match u.default_tag {
					_ if input.is_void(ty.target) => (name, ty, quote!((_)), quote!((_))),
					Some(_) => (name, ty, quote!((__v)), quote!((_))),
					None => (name, ty, quote!((_, __v)), quote!((_, _))),
				}));
			for (name, ty, bound, ignored) in variants.filter(|(_, ty, ..)| !never(ty)) {
				let v = ctx.core.variant(name.as_str());
				if let Some(arm) = size_arm(quote!(Ty::$(&v)$bound), ty) {
					arms.push(arm);
					continue;
				}
				let size = tag + ahead::least_of(ctx, ty.target);
				fixed.entry(size).or_default().push(quote!(Ty::$v$ignored));
			}
			arms.extend(fixed.into_iter().map(
				|(size, pats)| quote!($(for p in pats join( | ) => $p) => $(size.to_string()),),
			));
			quote! {
				pub fn $(ctx.func(ahead::ESTIMATE))$(ctx.lt())(_0: &$this) -> usize {
					match _0 $(layout::block(arms))
				}
			}
		});
		let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
		let match_head = &if is_empty {
			quote!(match *_0)
		} else {
			quote!(match _0)
		};
		let size = match tag_own_size {
			Some(tag) => layout::binary(
				vec![tag, quote!($match_head $(layout::block(size_arms)))],
				"+",
				100 - layout::TAB,
				quote!(),
			),
			None => quote!($match_head $(layout::block(size_arms))),
		};
		let has_binds_tag = binds_tag(ctx.core.native);
		let de_body = if let Some((kind, _, exhaustive)) = match_info {
			let stores_tag = default.is_some() && u.default_tag.is_none();
			let inline_bind_default =
				!has_binds_tag && is_inline && stores_tag && kind == MatchKind::Copy;
			if !exhaustive {
				let wild = if inline_bind_default {
					quote!(__tagv)
				} else {
					quote!(_)
				};
				de_match_arms.push(arm(wild, de_default));
			}
			let needs_prelude = has_binds_tag || (stores_tag && !inline_bind_default);
			if needs_prelude {
				let scrutinee = match kind {
					MatchKind::Copy => quote!(*__tag),
					MatchKind::Str if ctx.view => quote!(*__tag),
					MatchKind::Str => quote!(__tag.as_str()),
					MatchKind::Ref => quote!(__tag),
				};
				quote! {
					$read_tag
					$(if has_binds_tag => let b_tag = __tag;)
					match $scrutinee $(layout::block(de_match_arms))
				}
			} else {
				let scrutinee = match (&u.tag, kind) {
					(TagView::External(f), _) => {
						let tag_param = match f.0.first().map(|i| &i.segment) {
							Some(FieldRefSegment::Arg(name)) => name.clone(),
							other => bail!("union tag should be an argument by codegen: {other:?}"),
						};
						let arg = ctx.core.arg(tag_param.as_str());
						match kind {
							MatchKind::Copy => quote!(*args.$arg),
							MatchKind::Str if ctx.view => quote!(*args.$arg),
							MatchKind::Str => quote!(args.$arg.as_str()),
							MatchKind::Ref => quote!(args.$arg),
						}
					}
					(TagView::Inline(t), _) => {
						let read = quote!($(ctx.deserialize_call(t))?);
						match kind {
							MatchKind::Copy => read,
							MatchKind::Str if ctx.view => read,
							MatchKind::Str => quote!($read.as_str()),
							MatchKind::Ref => quote!(&$read),
						}
					}
				};
				quote!(match $scrutinee $(layout::block(de_match_arms)))
			}
		} else {
			quote! {
				$read_tag
				$(if has_binds_tag => let b_tag = __tag;)
				$(for b in &de_branches join($['\r']) => $b)
				$de_default
			}
		};
		let out_param = if is_empty { "_output" } else { "output" };
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &$this, $out_param: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty {
					$reserve
					$write_tag
					$match_head $(layout::block(ser_arms))
				})
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				$expect
				$de_body
			}

			$estimate

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty => $size)
			}
		})
	}
}
