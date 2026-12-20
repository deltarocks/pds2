use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Lang, rust};
#[cfg(not(prefer_ir))]
use genco::lang::Rust;
use genco::prelude::*;
use pds2_core::lang::js;
#[cfg(not(prefer_ir))]
use pds2_core::lang::JavaScript;

#[cfg(not(prefer_ir))]
use crate::natives::{is_constant, sized_count};
use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::codec::{
	Block, CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrPattern, IrType,
	LoweringCx, MirScope, Op, SizeCx,
};
#[cfg(not(prefer_ir))]
use pds2_core::codec::CodecRuntime;
use pds2_core::generator::common::sanitize;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel, value_eq};
use pds2_core::specializer::{
	AstHir, BoxCost, CodeCx, EncodeCheck, NativeCx, Projection, RustCx, TsCx, ViewPolicy,
};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustRepr, RustWireCodec, TsCodecCx, TsDefault,
	TsWireCodec,
};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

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
}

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
			"default" => default = Some((name, ty)),
			_ => return None,
		}
	}
	Some(UnionView {
		tag,
		tag_type,
		arms,
		default,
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

fn union_check(
	_types: &TypeMap,
	_reg: &pds2_core::specializer::Registry,
	_id: TypeId,
	native: &mir::NativeType,
) -> Option<EncodeCheck> {
	let u = view(native)?;
	if u.arms.is_empty() && u.default.is_none() {
		return None;
	}
	match u.tag {
		TagView::External(f) => match f.0.first().map(|i| &i.segment) {
			Some(FieldRefSegment::Arg(arg)) => Some(EncodeCheck::AssertTag { arg: arg.clone() }),
			_ => None,
		},
		TagView::Inline(_) => None,
	}
}

fn rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
	let input = ctx.core.types;
	let names = ctx.core.names;
	let lt = &ctx.lt();
	let this = &ctx.this();
	let is_inline = matches!(u.tag, TagView::Inline(_));
	let tag_ty = u.tag_type;
	let tag_copy = names
		.scalar(tag_ty)
		.is_some_and(|s| s.is_number() || s == pds2_core::specializer::Scalar::Bool);
	let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
	let expose_tag = is_inline || (ctx.code.virtual_used)("tag") || !ctx.code.cast_to.is_empty();
	let tag_value = |matcher: &ArmMatch| -> Result<rust::Tokens> {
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
	let mut vtag_arms: Vec<rust::Tokens> = Vec::new();
	let mut assert_arms: Vec<rust::Tokens> = Vec::new();
	let mut name_arms: Vec<rust::Tokens> = Vec::new();
	let arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 2);
	let assert_arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 3);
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
		vtag.push(case(&kind, vec![quote!(return _0.tag;)]));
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
			let mut fields = vec![Field::named(
				Ident::new("tag"),
				Type::ref_fixed(u.tag_type, Some(Ident::new("@tag"))),
			)];
			if !env.is_void(dty.target) {
				fields.push(Field::named(
					Ident::new("value"),
					Type::ref_boxable(dty.target, dname.clone(), BoxCost::Low),
				));
			}
			variants.push(Variant::with_payload(dname.clone(), Type::product(fields)));
		}
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::Tagged)))
	}
}

pds2_core::delegate_layout_ir!(Union, check: union_check);
pds2_core::delegate_lean_struct_ir!(Union);
pds2_core::delegate_rust_struct_ir!(Union, cast: "virtual_tag", extra: rust_extra);
pds2_core::delegate_ts_struct_ir!(Union, cast: "virtual_tag", extra: ts_extra);

impl Upgrade for Union {
	fn name(&self) -> String {
		"union".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::union".to_owned()),
			default: NativeSigVariant {
				accepts_body: Some(
					"item(variant) { argument(match); type(Value) => void; }; item(default) { anonymous; type(Value) => void; };",
				),
				..Default::default()
			},
			variants: BTreeMap::from_iter([
				(
					"external".to_owned(),
					NativeSigVariant {
						args: BTreeSet::from_iter(["tag".to_owned()]),
						..Default::default()
					},
				),
				(
					"inline".to_owned(),
					NativeSigVariant {
						generics: BTreeSet::from_iter(["Tag".to_owned()]),
						..Default::default()
					},
				),
			]),
			..Default::default()
		}
	}
}

const TAG: &str = "__tag";

impl ValueModel for Union {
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
				pds2_core::specializer::expr::describe(v)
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
		let body = lower_tag_of(cx, id, native, base.clone())?;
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
		lower_tag_of(cx, id, native, base)
	}
}

fn lower_tag_of(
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
		let payloads = if cx.types.is_void(ty.target) {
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
			IrExpr::Var(tag_var),
		));
	}
	Ok(IrExpr::MatchExpr {
		scrutinee: Box::new(base),
		arms,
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
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		let Some(u) = view(native) else {
			return 0;
		};
		let tag = match u.tag {
			TagView::Inline(t) => cx.min_size(t.target),
			TagView::External(_) => 0,
		};
		let payload = u
			.arms
			.iter()
			.map(|(_, _, t)| *t)
			.chain(u.default.map(|(_, t)| t))
			.map(|t| cx.min_size(t.target))
			.min()
			.unwrap_or(0);
		tag.saturating_add(payload)
	}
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
					(vec![IrPattern::Bind(pv, IrType::Pds(ty.target))], IrExpr::Var(pv))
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
								CodecError::message(format!(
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
						err_blk.fail(CodecError::message(format!(
							"variant of {} disagrees with its tag, which selects {arm_name:?}",
							cx.name(cx.id)
						)));
						arm_blk.do_(Op::Match {
							scrutinee: enc_tag.clone(),
							arms: vec![(ir_pat, ok_blk.finish_unit()), (IrPattern::Wildcard, err_blk.finish_unit())],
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
					(
						vec![IrPattern::Wildcard, IrPattern::Bind(pv, IrType::Pds(ty.target))],
						IrExpr::Var(pv),
					)
				};
				let mut def_blk = enc.sub();
				if is_external {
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
									CodecError::message(format!(
										"variant of {} disagrees with its tag, which selects {arm_name:?}",
										cx.name(cx.id)
									)),
								);
							}
							ArmMatch::Pattern(pat) => {
								let mut bound = Vec::new();
								let ir_pat = cx.lower_pattern(pat, &mut bound)?;
								let mut err_blk = def_blk.sub();
								err_blk.fail(CodecError::message(format!(
									"variant of {} disagrees with its tag, which selects {arm_name:?}",
									cx.name(cx.id)
								)));
								def_blk.do_(Op::Match {
									scrutinee: enc_tag.clone(),
									arms: vec![(ir_pat, err_blk.finish_unit()), (IrPattern::Wildcard, Block::empty())],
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
				build_decode_arm(cx, def_name, ty, Some(dec_tag.clone()), &dec_base_scope)?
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

#[cfg(not(prefer_ir))]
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

#[cfg(not(prefer_ir))]
fn condition<L: layout::Layout>(cond: Tokens<L>) -> Tokens<L> {
	if L::text(&cond).contains('{') {
		quote!(($cond))
	} else {
		cond
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Union);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Union {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
fn binds_tag(native: &mir::NativeType) -> bool {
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

fn arm_conds<L: Lang>(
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
#[derive(Clone, Copy, PartialEq, Eq)]
enum MatchKind {
	Copy,
	Str,
	Ref,
}

#[cfg(not(prefer_ir))]
fn match_patterns(
	ctx: &RustCodecCx,
	u: &UnionView,
) -> Result<Option<(MatchKind, Vec<rust::Tokens>, bool)>> {
	if u.arms.is_empty() || !u.arms.iter().all(|(m, _, _)| matches!(m, ArmMatch::Const(_))) {
		return Ok(None);
	}
	if ctx.code.exprs.len() != u.arms.len() {
		return Ok(None);
	}
	let scalar = ctx.core.names.scalar(u.tag_type);
	let kind = match scalar {
		Some(s) if s.is_number() && !matches!(s, pds2_core::specializer::Scalar::F32 | pds2_core::specializer::Scalar::F64) => {
			MatchKind::Copy
		}
		Some(pds2_core::specializer::Scalar::Bool) => MatchKind::Copy,
		Some(pds2_core::specializer::Scalar::String) => MatchKind::Str,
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
	let exhaustive = matches!(scalar, Some(pds2_core::specializer::Scalar::Bool))
		&& seen_true
		&& seen_false
		&& u.default.is_none();
	Ok(Some((kind, pats, exhaustive)))
}

#[cfg(not(prefer_ir))]
impl Union {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let lt = &ctx.lt();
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
			.is_some_and(|s| s.is_number() || s == pds2_core::specializer::Scalar::Bool);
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
			let inline_bind_default =
				!has_binds_tag && is_inline && default.is_some() && kind == MatchKind::Copy;
			if !exhaustive {
				let wild = if inline_bind_default {
					quote!(__tagv)
				} else {
					quote!(_)
				};
				de_match_arms.push(arm(wild, de_default));
			}
			let needs_prelude = has_binds_tag || (default.is_some() && !inline_bind_default);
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
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, $out_param: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty {
					$write_tag
					$match_head $(layout::block(ser_arms))
				})
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				$expect
				$de_body
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty => $size)
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Union);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Union {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Union {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("errors");
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(ctx.core.types, ty.target);
		let default = u.default.filter(|(_, ty)| !never(ty));
		let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
		let truthy = input[ctx.core.id].ts_bool.as_ref();
		let subject: js::Tokens = match truthy {
			Some(_) => quote!(_0),
			None => quote!(_0.kind),
		};
		let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
		let error = |kind: &str, _message: &str| quote!(new $perror.$kind.Error());
		let read_tag = match u.tag {
			TagView::External(f) => {
				let tag_param = match f.0.first().map(|i| &i.segment) {
					Some(FieldRefSegment::Arg(name)) => name.clone(),
					other => bail!("union tag should be an argument by codegen: {other:?}"),
				};
				quote!(const __tag = $(ctx.core.arg(tag_param.as_str()));)
			}
			TagView::Inline(t) => quote! {
				const __tag = $(ctx.deserialize_call(t));
			},
		};
		let write_tag = match u.tag {
			TagView::External(_) => quote!(),
			TagView::Inline(t) => quote! {
				$(names.serialize(t.target))(virtual_tag(_0), output);
			},
		};
		let tag_own_size = match u.tag {
			TagView::External(_) => None,
			TagView::Inline(t) => Some(quote!($(names.sized(t.target, quote!(virtual_tag(_0)))))),
		};
		let size_value = |value: Option<js::Tokens>| match (&tag_own_size, value) {
			(Some(tag), Some(value)) => layout::fill(
				vec![tag.clone(), value],
				"+",
				3 * layout::TS_TAB + "return ".len(),
				3,
				quote!(;),
			),
			(Some(tag), None) => quote!($tag;),
			(None, Some(value)) => quote!($value;),
			(None, None) => quote!(0;),
		};

		let mut ser: Vec<js::Tokens> = Vec::new();
		let mut size: Vec<js::Tokens> = Vec::new();
		let mut de: Vec<js::Tokens> = Vec::new();
		let case = |kind: &js::Tokens, stmts: Vec<js::Tokens>| -> js::Tokens {
			let stmts: Vec<js::Tokens> = stmts.into_iter().filter(|s| !s.is_empty()).collect();
			let mut out = quote!(case $kind:);
			out.indent();
			for s in stmts {
				out.append(s);
				out.push();
			}
			out.unindent();
			out
		};
		for ((matcher, variant, vty), assert_cond) in u.arms.iter().zip(conds) {
			if never(vty) {
				let thrown = quote!(return $(ctx.deserialize_call(vty)););
				de.push(match matcher {
					ArmMatch::Const(_) => quote! {
						if ($(assert_cond.clone())) {
							$thrown
						}
					},
					ArmMatch::Pattern(pat) => (ctx.core.match_branch)(quote!(__tag), pat, thrown)?,
				});
				continue;
			}
			let kind: js::Tokens = match truthy {
				Some(t) => quote!($((t == *variant).to_string())),
				None => quote!($(quoted(ctx.core.variant(variant.as_str())))),
			};
			let unit: js::Tokens = match truthy {
				Some(_) => kind.clone(),
				None => quote!({ kind: $(&kind) }),
			};
			if input.is_void(vty.target) {
				ser.push(case(&kind, vec![quote!(return;)]));
				size.push(case(&kind, vec![quote!(return $(size_value(None)))]));
				match matcher {
					ArmMatch::Const(_) => {
						de.push(quote! {
							if ($(assert_cond.clone())) {
								return $(&unit);
							}
						});
					}
					ArmMatch::Pattern(pat) => {
						de.push((ctx.core.match_branch)(
							quote!(__tag),
							pat,
							quote!(return $(&unit);),
						)?);
					}
				}
			} else {
				let check = match sized_count(ctx.core.types, vty).filter(|e| is_constant(e)) {
					Some(count) => {
						let call = layout::call(
							names.item(vty.target, "check_count"),
							vec![quote!(_0.value), (ctx.code.read)(count, false)],
						);
						quote!($call;)
					}
					None => quote!(),
				};
				ser.push(case(
					&kind,
					vec![
						check,
						quote!($(names.serialize(vty.target))(_0.value, output);),
						quote!(return;),
					],
				));
				size.push(case(
					&kind,
					vec![
						quote!(return $(size_value(Some(quote!($(names.sized(vty.target, quote!(_0.value)))))))),
					],
				));
				let built = layout::record_within(
					quote!(),
					vec![
						quote!(kind: $(&kind)),
						quote!(value: $(ctx.deserialize_call(vty))),
					],
					layout::TS_WIDTH - 2 * layout::TS_TAB - "return {  };".len(),
				);
				match matcher {
					ArmMatch::Const(_) => {
						de.push(quote! {
							if ($(assert_cond.clone())) {
								return $built;
							}
						});
					}
					ArmMatch::Pattern(pat) => {
						de.push((ctx.core.match_branch)(quote!(__tag), pat, quote!(return $built;))?);
					}
				}
			}
		}
		let de_default = if let Some((_, dty)) = u.default.filter(|(_, ty)| never(ty)) {
			quote!(return $(ctx.deserialize_call(dty));)
		} else if let Some((dname, dty)) = default {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(dname.as_str()))));
			if input.is_void(dty.target) {
				ser.push(case(&kind, vec![quote!(return;)]));
				size.push(case(&kind, vec![quote!(return $(size_value(None)))]));
				quote!(return { kind: $(&kind), tag: __tag };)
			} else {
				ser.push(case(
					&kind,
					vec![
						quote!($(names.serialize(dty.target))(_0.value, output);),
						quote!(return;),
					],
				));
				size.push(case(
					&kind,
					vec![
						quote!(return $(size_value(Some(quote!($(names.sized(dty.target, quote!(_0.value)))))))),
					],
				));
				let built = layout::record_within(
					quote!(),
					vec![
						quote!(kind: $(&kind)),
						quote!(tag: __tag),
						quote!(value: $(ctx.deserialize_call(dty))),
					],
					layout::TS_WIDTH - layout::TS_TAB - "return {  };".len(),
				);
				quote!(return $built;)
			}
		} else {
			quote!(throw $(error("NoArmMatched", "no union arm matches the tag"));)
		};

		let de_params = ctx.de_params(quote!(input: $pinput));
		Ok(if is_empty {
			quote! {
				export function $(ctx.func("serialize"))(_0: Ty, _output: $poutput): void {
					throw $(error("EmptyUnion", "empty union"));
				}

				export function $(ctx.func("deserialize"))$(&de_params): Ty {
					$read_tag
					$(if binds_tag(ctx.core.native) => const b_tag = __tag;)
					$(for b in &de join($['\r']) => $b)
					$(&de_default)
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					throw $(error("EmptyUnion", "empty union"));
				}
			}
		} else {
			quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$write_tag
					switch ($(&subject)) $(layout::block(ser))
				}

				export function $(ctx.func("deserialize"))$(&de_params): Ty {
					$read_tag
					$(if binds_tag(ctx.core.native) => const b_tag = __tag;)
					$(for b in &de join($['\r']) => $b)
					$de_default
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					switch ($(&subject)) $(layout::block(size))
				}
			}
		})
	}
}
