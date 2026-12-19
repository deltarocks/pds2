use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use crate::natives::{is_constant, sized_count};
use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::generator::common::sanitize;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::eval::{Scope, Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel, value_eq};
use pds2_core::specializer::{
	AstHir, BoxCost, CodeCx, CodecCx, Embed, FunctionCodegen, LowerCx, Members, NativeCx, StructCodegen, TsCx, NativeLayout,
	Projection, SlotVisitor, ViewPolicy, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx, TsDefault, TsWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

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

impl NativeLayout for Union {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		let Some(u) = view(native) else {
			return;
		};
		for (_, name, ty) in &u.arms {
			v.slot(name, ty.target, Embed::Boxable(BoxCost::Low));
		}
		if let Some((name, ty)) = u.default {
			v.slot(&Ident::new("@tag"), u.tag_type, Embed::Fixed);
			v.slot(name, ty.target, Embed::Boxable(BoxCost::Low));
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		let Some(u) = view(native) else {
			return Members::default();
		};
		Members {
			variants: u
				.arms
				.iter()
				.map(|(_, name, _)| (*name).clone())
				.chain(u.default.map(|(name, _)| name.clone()))
				.collect(),
			..Default::default()
		}
	}
}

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
	fn virtual_field(&self, cx: &Elaborator, v: &Val, name: &Ident) -> Result<Expr> {
		ensure!(
			name.as_str() == "tag",
			"{} has no virtual field {name:?}",
			cx.name(v.id)
		);
		tag_of(cx, v)
	}
	fn cast_value(&self, cx: &Elaborator, v: &Val, to: TypeId) -> Result<Expr> {
		let tag = tag_of(cx, v)?;
		ensure!(
			tag.ty().map(|t| cx.resolve(t)) == Some(cx.resolve(to)),
			"{} can't be cast to {}",
			cx.name(v.id),
			cx.name(to)
		);
		Ok(tag)
	}
}

fn tag_of(cx: &Elaborator, v: &Val) -> Result<Expr> {
	let u = view(v.native).ok_or_else(|| anyhow!("malformed union"))?;
	let (name, payload) = variant_of(v.c)?;
	if u.default.is_some_and(|(d, _)| d == name) {
		return payload
			.first()
			.cloned()
			.ok_or_else(|| anyhow!("default of {} without its tag", cx.name(v.id)));
	}
	let (matcher, _, _) = u
		.arms
		.iter()
		.find(|(_, n, _)| *n == name)
		.ok_or_else(|| anyhow!("{} has no variant {name:?}", cx.name(v.id)))?;
	let ArmMatch::Const(value) = matcher else {
		bail!(
			"cannot reconstruct tag for pattern-matched variant {name:?} of {}",
			cx.name(v.id)
		);
	};
	cx.build(u.tag_type, &Expr::Const(value.clone()))
		.with_context(|| format!("tag of variant {name:?}"))
}

impl Encoder for Union {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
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
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let u = view(v.native).ok_or_else(|| anyhow!("malformed union"))?;
		let (name, payload) = variant_of(v.c)?;
		let scope = v.scope();
		let default = u.default.filter(|(d, _)| *d == name);
		let tag = match u.tag {
			TagView::Inline(t) => {
				let tag = tag_of(cx.elab, v)?;
				cx.encode_use(t, &tag, &scope, out).context("tag")?;
				tag
			}
			TagView::External(f) => cx.eval(&Expr::Field(f.clone()), &scope).context("tag")?,
		};
		let conds = cx.elab.exprs(v.id)?;
		let mut conds_iter = conds.iter();
		let vars = [(Ident::new(TAG), tag.clone())];
		let tagged = Scope {
			vars: &vars,
			..scope
		};
		let mut matching = None;
		let mut arm_vars: Vec<(Ident, Expr)> = Vec::new();
		for (matcher, arm, _) in &u.arms {
			let matched = match matcher {
				ArmMatch::Const(_) => {
					let cond = conds_iter
						.next()
						.ok_or_else(|| anyhow!("missing union condition"))?;
					cx.truthy(cond, &tagged)?
				}
				ArmMatch::Pattern(pat) => {
					arm_vars.clear();
					cx.elab.match_pattern(&tag, pat, &mut arm_vars)?
				}
			};
			if matched {
				matching = Some(*arm);
				break;
			}
		}
		ensure!(
			matching == Some(name) || (matching.is_none() && default.is_some()),
			"variant {name:?} of {} disagrees with its tag {}, which selects {}",
			cx.name(v.id),
			pds2_core::specializer::expr::describe(&tag),
			matching.map_or("the default".to_owned(), |m| format!("{m:?}"))
		);
		let ty = match default {
			Some((_, ty)) => ty,
			None => u
				.arms
				.iter()
				.find(|(_, n, _)| *n == name)
				.map(|(_, _, ty)| *ty)
				.ok_or_else(|| anyhow!("{} has no variant {name:?}", cx.name(v.id)))?,
		};
		let value = match (default, payload) {
			(Some(_), [_, value]) | (None, [value]) => value.clone(),
			_ => cx.elab.build(ty.target, &Expr::Record(vec![]))?,
		};
		let mut enc_vars = scope.vars.to_vec();
		enc_vars.push((Ident::new("tag"), tag.clone()));
		enc_vars.extend(arm_vars);
		let arm_scope = Scope {
			vars: &enc_vars,
			..scope
		};
		cx.encode_use(ty, &value, &arm_scope, out)
			.with_context(|| format!("variant {name:?}"))
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let u = view(t.native).ok_or_else(|| anyhow!("malformed union"))?;
		let scope = t.scope();
		let tag = match u.tag {
			TagView::Inline(ty) => cx.decode_use(ty, &scope, input).context("tag")?,
			TagView::External(f) => cx.eval(&Expr::Field(f.clone()), &scope).context("tag")?,
		};
		let conds = cx.elab.exprs(t.id)?;
		let mut conds_iter = conds.iter();
		let vars = [(Ident::new(TAG), tag.clone())];
		let tagged = Scope {
			vars: &vars,
			..scope
		};
		let mut matching = None;
		let mut arm_vars: Vec<(Ident, Expr)> = Vec::new();
		for (matcher, arm, ty) in &u.arms {
			let matched = match matcher {
				ArmMatch::Const(_) => {
					let cond = conds_iter
						.next()
						.ok_or_else(|| anyhow!("missing union condition"))?;
					cx.truthy(cond, &tagged)?
				}
				ArmMatch::Pattern(pat) => {
					arm_vars.clear();
					cx.elab.match_pattern(&tag, pat, &mut arm_vars)?
				}
			};
			if matched {
				matching = Some((*arm, *ty));
				break;
			}
		}
		let (name, ty, mut payload) = match (matching, u.default) {
			(Some((arm, ty)), _) => (arm, ty, vec![]),
			(None, Some((default, ty))) => (default, ty, vec![tag.clone()]),
			(None, None) => {
				return Err(cx.elab.throw_runtime("NoArmMatched").context(format!(
					"{} has no variant for tag {}",
					cx.name(t.id),
					pds2_core::specializer::expr::describe(&tag)
				)));
			}
		};
		if !cx.types().is_void(ty.target) {
			let partial = Construction::Variant(name.clone(), payload.clone());
			let mut dec_vars = scope.vars.to_vec();
			dec_vars.push((Ident::new("tag"), tag.clone()));
			dec_vars.extend(arm_vars);
			let scope = Scope {
				value: Some((t.id, &partial)),
				vars: &dec_vars,
				..scope
			};
			let value = cx
				.decode_use(ty, &scope, input)
				.with_context(|| format!("variant {name:?}"))?;
			payload.push(value);
		}
		Ok(Construction::Variant(name.clone(), payload))
	}
}

fn variant_of(c: &Construction) -> Result<(&Ident, &[Expr])> {
	match c {
		Construction::Variant(name, payload) => Ok((name, payload)),
		c => bail!("union is constructed from a variant, got {c:?}"),
	}
}

pub fn object_type(fields: Vec<js::Tokens>) -> js::Tokens {
	let fits = layout::flat_width(&fields, 2).is_some_and(|w| w + 9 <= layout::TS_WIDTH);
	let mut out = js::Tokens::new();
	out.append("{");
	if fits {
		for (i, f) in fields.into_iter().enumerate() {
			out.append(if i > 0 { ";" } else { "" });
			out.space();
			out.append(f);
		}
		out.space();
	} else {
		out.indent();
		for f in fields {
			out.append(f);
			out.append(";");
			out.push();
		}
		out.unindent();
	}
	out.append("}");
	out
}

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

fn variant_union(variants: Vec<js::Tokens>) -> js::Tokens {
	if let [only] = variants.as_slice()
		&& layout::width(only).is_some_and(|w| "export type Ty = ;".len() + w <= layout::TS_WIDTH)
	{
		return quote!($[' ']= $only;);
	}
	let mut out = quote!($[' ']=);
	out.indent();
	let count = variants.len();
	for (i, v) in variants.into_iter().enumerate() {
		out.append("|");
		out.space();
		out.append(v);
		if i + 1 == count {
			out.append(";");
		}
		out.push();
	}
	out.unindent();
	out
}

fn condition<L: layout::Layout>(cond: Tokens<L>) -> Tokens<L> {
	if L::text(&cond).contains('{') {
		quote!(($cond))
	} else {
		cond
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Union {
	fn nominal(&self) -> bool {
		true
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let names = ctx.core.names;
		let owned = &ctx.owned_this();
		let path = &ctx.into_path();
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(ctx.core.types, ty.target);
		let mut arms = Vec::new();
		for (_, variant, vty) in &u.arms {
			if never(vty) {
				continue;
			}
			let v = ctx.core.variant(variant.as_str());
			if ctx.core.types.is_void(vty.target) {
				arms.push(quote!($owned::$(&v) => $path::$(&v),));
			} else {
				let payload = ctx.core.slot_new(variant, quote!($(names.into_view_fn(vty.target))(__v)));
				arms.push(layout::arm(
					quote!($owned::$(&v)(__v)),
					vec![],
					quote!($path::$(&v)($payload)),
					2,
				));
			}
		}
		if let Some((dname, dty)) = u.default.filter(|(_, ty)| !never(ty)) {
			let d = ctx.core.variant(dname.as_str());
			let tag = quote!($(names.into_view_fn(u.tag_type))(__t));
			if ctx.core.types.is_void(dty.target) {
				arms.push(layout::arm(
					quote!($owned::$(&d)(__t)),
					vec![],
					quote!($path::$(&d)($tag)),
					2,
				));
			} else {
				let payload = ctx.core.slot_new(dname, quote!($(names.into_view_fn(dty.target))(__v)));
				arms.push(layout::arm(
					quote!($owned::$(&d)(__t, __v)),
					vec![],
					layout::call(quote!($path::$(&d)), vec![tag, payload]),
					2,
				));
			}
		}
		let head = if arms.is_empty() {
			quote!(match *_0)
		} else {
			quote!(match _0)
		};
		Ok(Some(ctx.into_view_fn(quote!($head $(layout::block(arms))))))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let (name, payload) = variant_of(c)?;
		let is_default = view(native)
			.and_then(|u| u.default)
			.is_some_and(|(d, _)| d == name);
		let payload = payload
			.iter()
			.map(|e| (cx.lower)(e))
			.collect::<Result<Vec<_>>>()?;
		let payload = match (is_default, payload.as_slice()) {
			(false, [value]) => vec![cx.names.slot_new(id, name, value.clone())],
			_ => payload,
		};
		let path = quote!($(cx.names.ty(id))::$(cx.names.variant(id, name.as_str())));
		Ok(if payload.is_empty() {
			path
		} else {
			layout::call(path, payload)
		})
	}
	fn cast(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		value: rust::Tokens,
		_to: TypeId,
	) -> Result<rust::Tokens> {
		Ok(quote!($(cx.names.item(id, "virtual_tag"))($value)))
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Union {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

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

impl Union {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let lt = &ctx.lt();
		let this = &ctx.this();
		let owned = &ctx.owned_this();
		let mut view_arms: Vec<rust::Tokens> = Vec::new();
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
		let payload_ty = |t: TypeId, boxed: bool| -> rust::Tokens {
			if boxed {
				quote!(Box<$(names.ty(t))>)
			} else {
				quote!($(names.ty(t)))
			}
		};
		let mut variants_decl: Vec<rust::Tokens> = Vec::new();
		let mut vtag_arms: Vec<rust::Tokens> = Vec::new();
		let mut assert_arms: Vec<rust::Tokens> = Vec::new();
		let mut name_arms: Vec<rust::Tokens> = Vec::new();
		let arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 2);
		let assert_arm =
			|pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 3);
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
				view_arms.push(arm(quote!($owned::$(&v)), quote!(Ty::$(&v))));
			} else {
				name_arms.push(arm(
					quote!(Ty::$(&v)(_)),
					quote!($(quoted(label))),
				));
				let payload = ctx.core.slot_new(variant, quote!($(names.view_fn(vty.target))(__v)));
				view_arms.push(arm(quote!($owned::$(&v)(__v)), quote!(Ty::$(&v)($payload))));
			}
			if input.is_void(vty.target) {
				variants_decl.push(quote!($(&v),));
				if expose_tag {
					vtag_arms.push(arm(quote!(Ty::$(&v)), tag_value(matcher)?));
				}
				assert_arms.push(assert_arm(quote!(Ty::$(&v)), assert_cond.clone()));
			} else {
				let boxed = ctx.core.boxed(variant);
				variants_decl.push(quote!($(&v)($(payload_ty(vty.target, boxed))),));
				if expose_tag {
					vtag_arms.push(arm(quote!(Ty::$(&v)(_)), tag_value(matcher)?));
				}
				assert_arms.push(assert_arm(quote!(Ty::$(&v)(_)), assert_cond.clone()));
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
			let view_tag = quote!($(names.view_fn(tag_ty))(__t));
			if input.is_void(dty.target) {
				view_arms.push(arm(
					quote!($owned::$(&d)(__t)),
					quote!(Ty::$(&d)($view_tag)),
				));
			} else {
				let payload = ctx.core.slot_new(dname, quote!($(names.view_fn(dty.target))(__v)));
				view_arms.push(arm(
					quote!($owned::$(&d)(__t, __v)),
					layout::call(quote!(Ty::$(&d)), vec![view_tag, payload]),
				));
			}
			let boxed = ctx.core.boxed(dname);
			if input.is_void(dty.target) {
				variants_decl.push(quote!($(&d)($(names.ty(tag_ty))),));
				vtag_arms.push(arm(quote!(Ty::$(&d)(__t)), tag_clone("__t")));
				assert_arms.push(assert_arm(quote!(Ty::$(&d)(_)), quote!(true)));
			} else {
				variants_decl
					.push(quote!($(&d)($(names.ty(tag_ty)), $(payload_ty(dty.target, boxed))),));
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
		let assert = layout::call(
			quote!(debug_assert!),
			vec![
				quote!($match_head $(layout::block(assert_arms))),
				quote!("union variant does not match its external tag"),
			],
		);
		Ok(quote! {
			$((ctx.code.args_struct)())

			$(ctx.derive())
			pub enum $(ctx.nominal()) $(layout::block(variants_decl))

			pub fn name$lt(_0: &$this) -> &'static str {
				$match_head $(layout::block(name_arms))
			}

			$(if !is_inline && !is_empty =>
				pub fn debug_assert_tag$lt(_0: &$this, __tag: &$(names.ty(tag_ty))) {
					$assert;
				}
			)

			$(if !is_inline && is_empty && !(u.arms.is_empty() && u.default.is_none()) =>
				pub fn debug_assert_tag$lt(_0: &$this, _tag: &$(names.ty(tag_ty))) {
					match *_0 {}
				}
			)

			$(if expose_tag =>
				pub fn virtual_tag$lt(_0: &$this) -> $(names.ty(tag_ty)) {
					$(if is_empty => match *_0 {})
					$(if !is_empty => $match_head $(layout::block(vtag_arms)))
				}
			)

			$(if ctx.converts =>
				pub fn view<'i>(_0: &'i $owned) -> Ty<'i> {
					$match_head $(layout::block(view_arms))
				}
			)
		})
	}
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
		let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
		let min = <Encoding>::new(ctx.core.elab).min_size(ctx.core.id);
		let expect = (min > 0).then(|| quote!(input.expect($(min.to_string()))?;));
		let de_value = |u: &mir::Type, boxed: bool, used: usize| -> rust::Tokens {
			let wrap = if boxed { "Box::new()".len() } else { 0 };
			let read = quote!($(ctx.deserialize_at(u, used + wrap + 1))?);
			if boxed { quote!(Box::new($read)) } else { read }
		};
		let mut ser_arms: Vec<rust::Tokens> = Vec::new();
		let mut size_arms: Vec<rust::Tokens> = Vec::new();
		let mut de_branches: Vec<rust::Tokens> = Vec::new();
		let arm = |pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, 2);
		let size_indent = if is_inline { 3 } else { 2 };
		let size_arm =
			|pat: rust::Tokens, value: rust::Tokens| layout::arm(pat, vec![], value, size_indent);
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(input, ty.target);
		for ((matcher, variant, vty), assert_cond) in u.arms.iter().zip(conds) {
			if never(vty) {
				let thrown = quote!(match $(de_value(vty, false, 0)) {});
				de_branches.push(match matcher {
					ArmMatch::Const(_) => quote! {
						if $(condition(assert_cond)) {
							$thrown
						}
					},
					ArmMatch::Pattern(pat) => (ctx.core.match_branch)(quote!(__tag), pat, thrown)?,
				});
				continue;
			}
			let v = ctx.core.variant(variant.as_str());
			if input.is_void(vty.target) {
				ser_arms.push(arm(quote!(Ty::$(&v)), quote!(Ok(()))));
				size_arms.push(size_arm(quote!(Ty::$(&v)), quote!(0)));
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
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty {
					$write_tag
					$match_head $(layout::block(ser_arms))
				})
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				$expect
				$read_tag
				$(if binds_tag(ctx.core.native) => let b_tag = __tag;)
				$(for b in &de_branches join($['\r']) => $b)
				$de_default
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(if is_empty => match *_0 {})
				$(if !is_empty => $size)
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Union {
	fn check_ts_bool(
		&self,
		types: &TypeMap,
		native: &mir::NativeType,
		truthy: &Ident,
	) -> Result<()> {
		let u = view(native).ok_or_else(|| anyhow!("malformed union"))?;
		ensure!(
			u.default.is_none()
				&& u.arms.len() == 2
				&& u.arms.iter().all(|(_, _, ty)| types.is_void(ty.target)),
			"ts_bool needs a union of two variants without values"
		);
		ensure!(
			u.arms.iter().any(|(_, name, _)| *name == truthy),
			"ts_bool names {truthy:?}, which is not a variant"
		);
		Ok(())
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let (name, payload) = variant_of(c)?;
		if let Some(b) = cx.types.ts_bool(id, name.as_str()) {
			return Ok(quote!($(b.to_string())));
		}
		let is_default = view(native)
			.and_then(|u| u.default)
			.is_some_and(|(d, _)| d == name);
		let kind = quote!(kind: $(quoted(cx.names.variant(id, name.as_str()))));
		Ok(match (is_default, payload) {
			(_, []) => layout::record(quote!(), vec![kind]),
			(true, [tag]) => layout::record(quote!(), vec![kind, quote!(tag: $((cx.lower)(tag)?))]),
			(false, [value]) => {
				layout::record(quote!(), vec![kind, quote!(value: $((cx.lower)(value)?))])
			}
			_ => bail!(
				"union variant {name:?} constructed with {} values",
				payload.len()
			),
		})
	}
	fn cast(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		value: js::Tokens,
		_to: TypeId,
	) -> Result<js::Tokens> {
		Ok(quote!($(cx.names.item(id, "virtual_tag"))($value)))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Union {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Union {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let perror = &ctx.core.runtime("errors");
		let is_inline = matches!(u.tag, TagView::Inline(_));
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(ctx.core.types, ty.target);
		let default = u.default.filter(|(_, ty)| !never(ty));
		let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
		let tag_ty = u.tag_type;
		let truthy = input[ctx.core.id].ts_bool.as_ref();
		let subject: js::Tokens = match truthy {
			Some(_) => quote!(_0),
			None => quote!(_0.kind),
		};
		let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
		let expose_tag = is_inline || (ctx.code.virtual_used)("tag") || !ctx.code.cast_to.is_empty();
		let error = |kind: &str, _message: &str| quote!(new $perror.$kind.Error());
		let tag_value = |matcher: &ArmMatch| -> Result<js::Tokens> {
			match matcher {
				ArmMatch::Const(value) => match ctx.core.elab.construct(tag_ty, value) {
					Some(e) => (ctx.core.lower)(&e, false),
					None => Ok(quote! {
						(() => {
							throw $(error("NonScalarTag", "reconstructing a non-scalar tag"));
						})()
					}),
				},
				ArmMatch::Pattern(_) => {
					bail!("cannot reconstruct tag for pattern-matching union arm")
				}
			}
		};

		let mut variants: Vec<js::Tokens> = Vec::new();
		let mut vtag: Vec<js::Tokens> = Vec::new();
		let mut asserts: Vec<js::Tokens> = Vec::new();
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
				continue;
			}
			let kind: js::Tokens = match truthy {
				Some(t) => quote!($((t == *variant).to_string())),
				None => quote!($(quoted(ctx.core.variant(variant.as_str())))),
			};
			if input.is_void(vty.target) {
				variants.push(object_type(vec![quote!(kind: $(&kind))]));
			} else {
				variants.push(object_type(vec![
					quote!(kind: $(&kind)),
					quote!(value: $(names.ty(vty.target))),
				]));
			}
			if expose_tag {
				vtag.push(case(&kind, vec![quote!(return $(tag_value(matcher)?);)]));
			}
			asserts.push(case(
				&kind,
				vec![quote!(ok = $assert_cond;), quote!(break;)],
			));
		}
		if let Some((dname, dty)) = default {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(dname.as_str()))));
			if input.is_void(dty.target) {
				variants.push(object_type(vec![
					quote!(kind: $(&kind)),
					quote!(tag: $(names.ty(tag_ty))),
				]));
				vtag.push(case(&kind, vec![quote!(return _0.tag;)]));
			} else {
				variants.push(object_type(vec![
					quote!(kind: $(&kind)),
					quote!(tag: $(names.ty(tag_ty))),
					quote!(value: $(names.ty(dty.target))),
				]));
				vtag.push(case(&kind, vec![quote!(return _0.tag;)]));
			}
		}

		Ok(if is_empty {
			quote! {
				$((ctx.code.args_struct)())

				export type Ty = never;

				$(if !is_inline && !(u.arms.is_empty() && u.default.is_none()) =>
					export function assert_tag(_0: Ty, _tag: $(names.ty(tag_ty))): void {}
				)

				$(if expose_tag =>
					export function virtual_tag(_0: Ty): $(names.ty(tag_ty)) {
						throw $(error("EmptyUnion", "empty union"));
					}
				)
			}
		} else {
			quote! {
				$((ctx.code.args_struct)())

				$(match truthy {
					Some(_) => export type Ty = boolean;,
					None => export type Ty$(variant_union(variants)),
				})

				$(if !is_inline =>
					export function assert_tag(_0: Ty, __tag: $(names.ty(tag_ty))): void {
						let ok = true;
						switch ($(&subject)) $(layout::block(asserts))
						if (!ok) {
							throw $(error("TagMismatch", "union variant does not match its external tag"));
						}
					}
				)

				$(if expose_tag =>
					export function virtual_tag(_0: Ty): $(names.ty(tag_ty)) {
						switch ($(&subject)) $(layout::block(vtag))
					}
				)
			}
		})
	}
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
