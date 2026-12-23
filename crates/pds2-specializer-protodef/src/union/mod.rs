mod ir;
#[cfg(not(prefer_ir))]
mod rust;
#[cfg(not(prefer_ir))]
mod ts;

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Lang, rust as rust_lang};
use genco::prelude::*;
use pds2_core::lang::js;

use crate::upgrade::{NativeSig, Upgrade};
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::codec::{IrExpr, LoweringCx, MirScope};
use pds2_core::generator::common::sanitize;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe, value_eq};
use pds2_core::specializer::{
	AstHir, BoxCost, CodeCx, EncodeCheck, NativeCx, Projection, RustCx, Scalar, TsCx, ViewPolicy,
};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

#[derive(Clone, Copy)]
pub struct Union;

pub enum TagView<'a> {
	External(&'a mir::Field),
	Inline(&'a mir::Type),
}

pub enum ArmMatch<'a> {
	Const(Value),
	Pattern(&'a mir::Pattern),
}

pub struct UnionView<'a> {
	pub tag: TagView<'a>,
	pub tag_type: TypeId,
	pub arms: Vec<(ArmMatch<'a>, &'a Ident, &'a mir::Type)>,
	pub default: Option<(&'a Ident, &'a mir::Type)>,
	pub default_tag: Option<&'a Expr>,
}

pub(super) const TAG: &str = "__tag";

fn match_value(v: &Value) -> Value {
	let Value::String(s) = v else {
		return v.clone();
	};
	let parsed = match s.strip_prefix("0x") {
		Some(hex) => i128::from_str_radix(hex, 16),
		None => s.parse::<i128>(),
	};
	match parsed {
		Ok(n) => Value::Signed(n),
		Err(_) => Value::UnionDescriminator(Ident::new(s)),
	}
}

pub fn view(native: &mir::NativeType) -> Option<UnionView<'_>> {
	let (spec, variant) = native.specializer.as_ref()?;
	if spec.as_str() != "union" {
		return None;
	}
	let tag = match variant.as_str() {
		"external" => TagView::External(
			native
				.ref_args
				.iter()
				.find(|(n, _)| n.as_str() == "tag")
				.and_then(|(_, e)| e.as_field())?,
		),
		"inline" => TagView::Inline(
			native
				.specialization
				.iter()
				.find(|(n, _)| n.as_str() == "Tag")
				.map(|(_, t)| t)?,
		),
		_ => return None,
	};
	let tag_type = match &tag {
		TagView::External(f) => f.0.last().map(|i| i.to.get()).unwrap_or_default(),
		TagView::Inline(t) => t.target,
	};
	let mut arms = Vec::new();
	let mut default = None;
	let mut default_tag = None;
	for (item, (name, ty)) in native.body.iter().zip(native.fields.iter()) {
		match item.kind.as_str() {
			"variant" => {
				let matcher = match item.arg("match")? {
					Expr::Const(v) => ArmMatch::Const(match_value(v)),
					Expr::Pattern(p) => ArmMatch::Pattern(p),
					_ => return None,
				};
				arms.push((matcher, name, ty));
			}
			"default" => {
				default = Some((name, ty));
				default_tag = item.arg("value").filter(|e| !matches!(e, Expr::Const(_)));
			}
			_ => return None,
		}
	}
	Some(UnionView {
		tag,
		tag_type,
		arms,
		default,
		default_tag,
	})
}

pub fn view_of(types: &TypeMap, id: TypeId) -> Option<UnionView<'_>> {
	match &types[id].kind {
		TypeKind::Native(n) => view(n),
		_ => None,
	}
}

impl AstHir for Union {
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		let variants: BTreeSet<&str> = ctx
			.body
			.iter()
			.filter(|f| f.kind.as_str() == "variant")
			.filter_map(|f| f.name.as_ref())
			.map(Ident::as_str)
			.collect();
		if let Some(value) = ctx
			.body
			.iter()
			.find(|f| f.kind.as_str() == "default")
			.and_then(|f| f.args.get(&Ident::new("value")))
			.filter(|v| !matches!(v, hir::Expr::Const(hir::Value::UnionDescriminator(n)) if n.as_str() == "none"))
		{
			ensure!(
				!matches!(value, hir::Expr::Const(_)),
				"the `value` of `default` is computed from what the arm holds"
			);
			ensure!(
				ctx.variant.as_str() == "inline",
				"`default` takes a `value` when the union writes its own tag, `Tag: <type>`"
			);
		}
		let mut out = Projection::default();
		for f in ctx.body {
			let ty =
				f.ty.clone()
					.ok_or_else(|| anyhow!("union arm {:?} has no type", f.name))?;
			let name = match f.kind.as_str() {
				"variant" => f.expect_name()?.clone(),
				"default" => {
					let mut name = "default".to_owned();
					while variants.contains(name.as_str()) {
						name.push('_');
					}
					Ident::new(&name)
				}
				k => bail!("unexpected union item {k:?}"),
			};
			out.fields.push((name, ty));
		}
		match ctx.variant.as_str() {
			"inline" => {
				let tag = ctx
					.types
					.get(&Ident::new("Tag"))
					.ok_or_else(|| anyhow!("inline union needs a `Tag` type"))?;
				out.virtual_fields.push((Ident::new("tag"), tag.clone()));
			}
			"external" => {
				ensure!(
					ctx.args
						.iter()
						.any(|(n, e)| n.as_str() == "tag" && matches!(e, hir::Expr::Field(_))),
					"union `tag` should be a field reference"
				);
				out.arg_virtuals.push(Ident::new("tag"));
			}
			v => bail!("unknown union variant {v:?}"),
		}
		Ok(out)
	}
}

pub(super) fn arm_conds<L: Lang>(
	core: &NativeCx<L>,
	code: &CodeCx<L>,
	u: &UnionView,
) -> Result<Vec<Tokens<L>>> {
	let conds = code
		.exprs
		.iter()
		.map(|e| (core.lower)(e, false))
		.collect::<Result<Vec<_>>>()?;
	let const_arm_count = u
		.arms
		.iter()
		.filter(|(m, _, _)| matches!(m, ArmMatch::Const(_)))
		.count();
	ensure!(
		conds.len() == const_arm_count,
		"one condition per constant union arm"
	);
	let mut conds_iter = conds.into_iter();
	u.arms
		.iter()
		.map(|(matcher, _, _)| {
			Ok(match matcher {
				ArmMatch::Const(_) => conds_iter
					.next()
					.ok_or_else(|| anyhow!("missing union condition"))?,
				ArmMatch::Pattern(pat) => (core.match_test)(quote!(__tag), pat)?,
			})
		})
		.collect()
}

#[cfg(not(prefer_ir))]
pub(super) fn binds_tag(native: &mir::NativeType) -> bool {
	let mut used = false;
	for (_, ty) in &native.fields {
		for (_, arg) in &ty.args {
			arg.walk(&mut |e| {
				if let Expr::Field(f) = e
					&& let Some(first) = f.0.first()
					&& first.local.get()
					&& matches!(&first.segment, FieldRefSegment::Arg(name) if name.as_str() == "tag")
				{
					used = true;
				}
			});
		}
	}
	used
}

fn rust_extra(ctx: &RustCx) -> Result<Vec<rust_lang::Tokens>> {
	let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
	let input = ctx.core.types;
	let names = ctx.core.names;
	let lt = &ctx.lt();
	let this = &ctx.this();
	let is_inline = matches!(u.tag, TagView::Inline(_));
	let tag_ty = u.tag_type;
	let tag_copy = names
		.scalar(tag_ty)
		.is_some_and(|s| s.is_number() || s == Scalar::Bool);
	let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
	let expose_tag = is_inline || (ctx.code.virtual_used)("tag") || !ctx.code.cast_to.is_empty();
	let tag_value = |matcher: &ArmMatch| -> Result<rust_lang::Tokens> {
		match matcher {
			ArmMatch::Const(value) => match ctx.core.elab.construct(tag_ty, value) {
				Some(e) => (ctx.core.lower)(&e, false),
				None => Ok(quote!(todo!("reconstructing a non-scalar tag"))),
			},
			ArmMatch::Pattern(_) => {
				bail!("cannot reconstruct tag for pattern-matching union arm")
			}
		}
	};
	let mut vtag_arms: Vec<rust_lang::Tokens> = Vec::new();
	let mut assert_arms: Vec<rust_lang::Tokens> = Vec::new();
	let mut name_arms: Vec<rust_lang::Tokens> = Vec::new();
	let arm = |pat: rust_lang::Tokens, value: rust_lang::Tokens| layout::arm(pat, vec![], value, 2);
	let assert_arm =
		|pat: rust_lang::Tokens, value: rust_lang::Tokens| layout::arm(pat, vec![], value, 3);
	let mangled = ctx.core.types[ctx.core.id].mangle;
	let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(input, ty.target);
	for ((matcher, variant, vty), assert_cond) in u.arms.iter().zip(conds) {
		if never(vty) {
			continue;
		}
		let v = ctx.core.variant(variant.as_str());
		let label = if mangled { v.as_str() } else { variant.as_str() };
		if input.is_void(vty.target) {
			name_arms.push(arm(quote!(Ty::$(&v)), quote!($(quoted(label)))));
			if expose_tag {
				vtag_arms.push(arm(quote!(Ty::$(&v)), tag_value(matcher)?));
			}
			assert_arms.push(assert_arm(quote!(Ty::$(&v)), assert_cond));
		} else {
			name_arms.push(arm(quote!(Ty::$(&v)(_)), quote!($(quoted(label)))));
			if expose_tag {
				vtag_arms.push(arm(quote!(Ty::$(&v)(_)), tag_value(matcher)?));
			}
			assert_arms.push(assert_arm(quote!(Ty::$(&v)(_)), assert_cond));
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
	if let Some((dname, dty)) = default {
		let d = ctx.core.variant(dname.as_str());
		let label = if mangled { d.as_str() } else { dname.as_str() };
		name_arms.push(arm(quote!(Ty::$(&d)(..)), quote!($(quoted(label)))));
		if input.is_void(dty.target) {
			vtag_arms.push(arm(quote!(Ty::$(&d)(__t)), tag_clone("__t")));
			assert_arms.push(assert_arm(quote!(Ty::$(&d)(_)), quote!(true)));
		} else if let Some(tag) = u.default_tag {
			vtag_arms.push(arm(quote!(Ty::$(&d)(_0)), (ctx.core.lower)(tag, false)?));
		} else {
			vtag_arms.push(arm(quote!(Ty::$(&d)(__t, _)), tag_clone("__t")));
			assert_arms.push(assert_arm(quote!(Ty::$(&d)(..)), quote!(true)));
		}
	}
	let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
	let match_head = &if is_empty {
		quote!(match *_0)
	} else {
		quote!(match _0)
	};
	let mut items = Vec::new();
	items.push(quote! {
		pub fn name$lt(_0: &$this) -> &'static str {
			$match_head $(layout::block(name_arms))
		}
	});
	if !is_inline && !is_empty {
		let assert = layout::call(
			quote!(debug_assert!),
			vec![
				quote!($match_head $(layout::block(assert_arms))),
				quote!("union variant does not match its external tag"),
			],
		);
		items.push(quote! {
			pub fn debug_assert_tag$lt(_0: &$this, __tag: &$(names.ty(tag_ty))) {
				$assert;
			}
		});
	} else if !is_inline && is_empty && !(u.arms.is_empty() && u.default.is_none()) {
		items.push(quote! {
			pub fn debug_assert_tag$lt(_0: &$this, _tag: &$(names.ty(tag_ty))) {
				match *_0 {}
			}
		});
	}
	if expose_tag {
		items.push(quote! {
			pub fn virtual_tag$lt(_0: &$this) -> $(names.ty(tag_ty)) {
				$(if is_empty => match *_0 {})
				$(if !is_empty => $match_head $(layout::block(vtag_arms)))
			}
		});
	}
	Ok(items)
}

fn ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
	let input = ctx.core.types;
	let names = ctx.core.names;
	let perror = &ctx.core.runtime("errors");
	let is_inline = matches!(u.tag, TagView::Inline(_));
	let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(input, ty.target);
	let default = u.default.filter(|(_, ty)| !never(ty));
	let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
	let tag_ty = u.tag_type;
	let truthy = input[ctx.core.id].ts_bool.as_ref();
	let subject: js::Tokens = match truthy {
		Some(_) => quote!(_0),
		None => quote!(_0.kind),
	};
	let expose_tag = is_inline || (ctx.code.virtual_used)("tag") || !ctx.code.cast_to.is_empty();
	let error = |kind: &str| quote!(new $perror.$kind.Error());
	let mut items = Vec::new();
	if is_empty {
		if !is_inline && !(u.arms.is_empty() && u.default.is_none()) {
			items.push(quote! {
				export function assert_tag(_0: Ty, _tag: $(names.ty(tag_ty))): void {}
			});
		}
		if expose_tag {
			items.push(quote! {
				export function virtual_tag(_0: Ty): $(names.ty(tag_ty)) {
					throw $(error("EmptyUnion"));
				}
			});
		}
		return Ok(items);
	}
	let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
	let tag_value = |matcher: &ArmMatch| -> Result<js::Tokens> {
		match matcher {
			ArmMatch::Const(value) => match ctx.core.elab.construct(tag_ty, value) {
				Some(e) => (ctx.core.lower)(&e, false),
				None => Ok(quote! {
					(() => {
						throw $(error("NonScalarTag"));
					})()
				}),
			},
			ArmMatch::Pattern(_) => {
				bail!("cannot reconstruct tag for pattern-matching union arm")
			}
		}
	};
	let case = |kind: &js::Tokens, stmts: Vec<js::Tokens>| -> js::Tokens {
		let mut out = quote!(case $kind:);
		out.indent();
		for s in stmts {
			out.append(s);
			out.push();
		}
		out.unindent();
		out
	};
	let mut vtag = Vec::new();
	let mut asserts = Vec::new();
	for ((matcher, variant, vty), assert_cond) in u.arms.iter().zip(conds) {
		if never(vty) {
			continue;
		}
		let kind: js::Tokens = match truthy {
			Some(t) => quote!($((t == *variant).to_string())),
			None => quote!($(quoted(ctx.core.variant(variant.as_str())))),
		};
		if expose_tag {
			vtag.push(case(&kind, vec![quote!(return $(tag_value(matcher)?);)]));
		}
		asserts.push(case(
			&kind,
			vec![quote!(ok = $assert_cond;), quote!(break;)],
		));
	}
	if let Some((dname, _)) = default {
		let kind: js::Tokens = quote!($(quoted(ctx.core.variant(dname.as_str()))));
		let tag = match u.default_tag {
			Some(tag) => quote!(((_0) => $((ctx.core.lower)(tag, false)?))(_0.value)),
			None => quote!(_0.tag),
		};
		vtag.push(case(&kind, vec![quote!(return $tag;)]));
	}
	if !is_inline {
		items.push(quote! {
			export function assert_tag(_0: Ty, __tag: $(names.ty(tag_ty))): void {
				let ok = true;
				switch ($(&subject)) $(layout::block(asserts))
				if (!ok) {
					throw $(error("TagMismatch"));
				}
			}
		});
	}
	if expose_tag {
		items.push(quote! {
			export function virtual_tag(_0: Ty): $(names.ty(tag_ty)) {
				switch ($(&subject)) $(layout::block(vtag))
			}
		});
	}
	Ok(items)
}

impl StructLowering for Union {
	fn is_nominal(&self) -> bool {
		true
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let u = view(env.native).ok_or_else(|| anyhow!("malformed union"))?;
		let mut variants = Vec::with_capacity(u.arms.len() + usize::from(u.default.is_some()));
		for (_, name, ty) in &u.arms {
			if env.is_never(ty.target) {
				continue;
			}
			if env.is_void(ty.target) {
				variants.push(Variant::unit((*name).clone()));
			} else {
				variants.push(Variant::with_payload(
					(*name).clone(),
					Type::ref_boxable(ty.target, (*name).clone(), BoxCost::Low),
				));
			}
		}
		if let Some((dname, dty)) = u.default
			&& !env.is_never(dty.target)
		{
			let value = Type::ref_boxable(dty.target, dname.clone(), BoxCost::Low);
			if u.default_tag.is_some() {
				ensure!(
					!env.is_void(dty.target),
					"the `value` of `default` is computed from what the arm holds, which is nothing"
				);
				variants.push(Variant::with_payload(dname.clone(), value));
			} else {
				let mut fields = vec![Field::named(
					Ident::new("tag"),
					Type::ref_fixed(u.tag_type, Some(Ident::new("@tag"))),
				)];
				if !env.is_void(dty.target) {
					fields.push(Field::named(Ident::new("value"), value));
				}
				variants.push(Variant::with_payload(dname.clone(), Type::product(fields)));
			}
		}
		let check = if u.arms.is_empty() && u.default.is_none() {
			None
		} else {
			match u.tag {
				TagView::External(f) => match f.0.first().map(|i| &i.segment) {
					Some(FieldRefSegment::Arg(arg)) => {
						Some(EncodeCheck::AssertTag { arg: arg.clone() })
					}
					_ => None,
				},
				TagView::Inline(_) => None,
			}
		};
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::Tagged)).with_encode_check(check))
	}
	fn lower_virtual_field(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		_scope: &MirScope,
	) -> Result<IrExpr> {
		ensure!(
			name.as_str() == "tag",
			"{} has no virtual field {name:?}",
			cx.name(id)
		);
		let body = ir::lower_tag_of(cx, id, native, base.clone())?;
		Ok(IrExpr::VirtualCall {
			ty: id,
			name: name.clone(),
			base: Box::new(base),
			body: Box::new(body),
		})
	}
	fn lower_cast(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		to: TypeId,
	) -> Result<IrExpr> {
		let u = view(native).ok_or_else(|| anyhow!("malformed union"))?;
		ensure!(
			cx.resolve(u.tag_type) == cx.resolve(to),
			"{} can't be cast to {}",
			cx.name(id),
			cx.name(to)
		);
		ir::lower_tag_of(cx, id, native, base)
	}
}

pds2_core::delegate_rust_struct_ir!(Union, cast: "virtual_tag", extra: rust_extra);
pds2_core::delegate_ts_struct_ir!(Union, cast: "virtual_tag", extra: ts_extra);

impl Upgrade for Union {
	fn name(&self) -> String {
		"union".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			library: Some("protodef"),
			..Default::default()
		}
	}
}

impl ValueModel for Union {
	fn kept_tag(&self, native: &mir::NativeType, variant: &Ident) -> Option<TypeId> {
		let u = view(native)?;
		let (default, _) = u.default?;
		(default == variant && u.default_tag.is_none()).then(|| u.tag_type)
	}
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let u = view(native).ok_or_else(|| anyhow!("malformed union"))?;
		let void = |ty: &mir::Type| cx.types.is_void(ty.target);
		let arm = |name: &Ident| {
			u.arms
				.iter()
				.find(|(_, n, _)| sanitize(n.as_str()) == sanitize(name.as_str()))
				.map(|(_, n, ty)| (*n, *ty))
				.ok_or_else(|| {
					let known: Vec<&str> = u.arms.iter().map(|(_, n, _)| n.as_str()).collect();
					anyhow!(
						"{} has no variant {name:?}, expected one of {known:?}",
						cx.name(id)
					)
				})
		};
		match value {
			Expr::Const(Value::UnionDescriminator(name)) => {
				let (arm, ty) = arm(name)?;
				ensure!(
					void(ty),
					"variant {name:?} carries a value, write it as `({name:?}: ...)`"
				);
				Ok(Construction::Variant(arm.clone(), vec![]))
			}
			Expr::Const(value) => {
				if let Some((_, arm, ty)) = u.arms.iter().find(
					|(m, _, _)| matches!(m, ArmMatch::Const(v) if value_eq(v, value)),
				) {
					ensure!(
						void(ty),
						"variant {arm:?} carries a value, write it as `({arm:?}: ...)`"
					);
					return Ok(Construction::Variant((*arm).clone(), vec![]));
				}
				let (default, ty) = u
					.default
					.ok_or_else(|| anyhow!("{} has no variant matching {value:?}", cx.name(id)))?;
				ensure!(void(ty), "the default of {} carries a value", cx.name(id));
				let tag = cx.build(u.tag_type, &Expr::Const(value.clone()))?;
				Ok(Construction::Variant(default.clone(), vec![tag]))
			}
			Expr::Record(fields) => {
				let [(name, payload)] = fields.as_slice() else {
					bail!(
						"a {} value names one variant, `(variant: value)`, got {} fields",
						cx.name(id),
						fields.len()
					);
				};
				if let Some((default, ty)) = u.default.filter(|(d, _)| d == &name) {
					if u.default_tag.is_some() {
						let payload = cx
							.coerce(payload.clone(), ty.target)
							.with_context(|| format!("variant {name:?}"))?;
						return Ok(Construction::Variant(default.clone(), vec![payload]));
					}
					ensure!(
						void(ty),
						"a default carrying a value can't be written yet, {name:?} of {}",
						cx.name(id)
					);
					let tag = cx
						.coerce(payload.clone(), u.tag_type)
						.with_context(|| format!("{name:?} tag"))?;
					return Ok(Construction::Variant(default.clone(), vec![tag]));
				}
				let (arm, ty) = arm(name)?;
				ensure!(
					!void(ty),
					"variant {name:?} carries no value, write it as `{name:?}`"
				);
				let payload = cx
					.coerce(payload.clone(), ty.target)
					.with_context(|| format!("variant {name:?}"))?;
				Ok(Construction::Variant(arm.clone(), vec![payload]))
			}
			v => bail!(
				"{} can't be written as {}",
				cx.name(id),
				describe(v)
			),
		}
	}
	fn casts(&self, _cx: &Elaborator, _id: TypeId, native: &mir::NativeType) -> Vec<TypeId> {
		view(native)
			.filter(|u| u.arms.iter().all(|(m, _, _)| matches!(m, ArmMatch::Const(_))))
			.map(|u| vec![u.tag_type])
			.unwrap_or_default()
	}
	fn exprs(&self, _cx: &Elaborator, _id: TypeId, native: &mir::NativeType) -> Vec<Expr> {
		let Some(u) = view(native) else {
			return vec![];
		};
		u.arms
			.iter()
			.filter_map(|(m, _, _)| match m {
				ArmMatch::Const(value) => Some(Expr::Eq(
					Box::new(Expr::Var(Ident::new(TAG), u.tag_type)),
					Box::new(Expr::Const(value.clone())),
				)),
				ArmMatch::Pattern(_) => None,
			})
			.collect()
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Union);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Union);
