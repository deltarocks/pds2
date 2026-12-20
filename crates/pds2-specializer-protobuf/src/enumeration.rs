use anyhow::{Context as _, Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::lang::Rust;
use genco::lang::rust;
use genco::prelude::*;
#[cfg(not(prefer_ir))]
use pds2_core::lang::JavaScript;
use pds2_core::lang::js;

use pds2_core::ast::Ident;
use pds2_core::codec::{
	Block, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, IrPattern, IrType, LoweringCx,
	MirScope, Op, SizeCx,
};
use pds2_core::generator::common::scalar_of;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::int_of;
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::{AstHir, NativeCx, RustCx, TsCx, specialization_use};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustRepr, RustWireCodec, TsCodecCx, TsDefault,
	TsWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

pub struct Enum;

const TAG: &str = "Tag";

pub struct EnumView<'a> {
	pub tag: &'a mir::Type,
	pub values: Vec<(&'a Ident, i128)>,
	pub unknown: Ident,
}

pub fn view(native: &mir::NativeType) -> Option<EnumView<'_>> {
	if !matches!(&native.specializer, Some((s, _)) if s.as_str() == "enum") {
		return None;
	}
	let tag = specialization_use(native, TAG)?;
	let values = native
		.body
		.iter()
		.map(|item| {
			let n = match item.constant("number")? {
				Value::Signed(n) => *n,
				Value::Unsigned(n) => i128::try_from(*n).ok()?,
				_ => return None,
			};
			Some((item.name.as_ref()?, n))
		})
		.collect::<Option<Vec<_>>>()?;
	let mut unknown = "Unknown".to_owned();
	while values.iter().any(|(n, _)| n.as_str() == unknown) {
		unknown.push('_');
	}
	Some(EnumView {
		tag,
		values,
		unknown: Ident::new(&unknown),
	})
}

fn view_of(native: &mir::NativeType) -> Result<EnumView<'_>> {
	view(native).ok_or_else(|| anyhow!("malformed enum"))
}

impl AstHir for Enum {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.types.contains_key(&Ident::new(TAG)),
			"enum needs a `Tag:` type binding"
		);
		for f in ctx.body {
			let name = f.expect_name()?;
			ensure!(
				matches!(f.constant("number"), Some(hir::Value::Number(_))),
				"enum value {name:?} needs an integer `number`"
			);
			ensure!(f.ty.is_none(), "enum value {name:?} carries no type");
		}
		Ok(vec![])
	}
}

fn rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let e = view_of(ctx.core.native)?;
	let lits = literals(&ctx.core, &e)?;
	let tag = e.tag.target;
	let tag_ty = ctx.core.names.ty(tag);
	let unknown = ctx.core.variant(e.unknown.as_str());
	let v = |v: &Ident| ctx.core.variant(v.as_str());
	let zero = (ctx.core.lower)(
		&ctx.core.elab.build(tag, &Expr::Const(Value::Signed(0)))?,
		false,
	)?;
	Ok(vec![
		quote! {
			impl Default for Ty {
				fn default() -> Ty {
					from_number($zero)
				}
			}
		},
		quote! {
			pub fn number(_0: &Ty) -> $(&tag_ty) {
				match _0 {
					$(for ((n, _), lit) in e.values.iter().zip(&lits) join($['\r']) => Ty::$(v(n)) => $lit,)
					Ty::$(&unknown)(n) => *n,
				}
			}
		},
		quote! {
			pub fn from_number(n: $(&tag_ty)) -> Ty {
				match n {
					$(for ((n, _), lit) in e.values.iter().zip(&lits) join($['\r']) => $lit => Ty::$(v(n)),)
					n => Ty::$(&unknown)(n),
				}
			}
		},
	])
}

fn ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let e = view_of(ctx.core.native)?;
	let lits = literals(&ctx.core, &e)?;
	let tag_ty = ctx.core.names.ty(e.tag.target);
	let v = |v: &Ident| ctx.core.variant(v.as_str());
	Ok(vec![
		quote! {
			export function number(_0: Ty): $(&tag_ty) {
				switch (_0) {
					$(for ((n, _), lit) in e.values.iter().zip(&lits) join($['\r']) =>
						case $(quoted(v(n))):
							return $lit;
					)
					default:
						return _0;
				}
			}
		},
		quote! {
			export function from_number(n: $(&tag_ty)): Ty {
				switch (n) {
					$(for ((n, _), lit) in e.values.iter().zip(&lits) join($['\r']) =>
						case $lit:
							return $(quoted(v(n)));
					)
					default:
						return n;
				}
			}
		},
	])
}

impl StructLowering for Enum {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let e = view_of(env.native)?;
		let mut variants: Vec<Variant> = e
			.values
			.iter()
			.map(|(v, _)| Variant::unit((*v).clone()))
			.collect();
		variants.push(Variant::with_payload(
			e.unknown,
			Type::ref_fixed(e.tag.target, Some(Ident::new(TAG))),
		));
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::UntaggedTs)))
	}
}

pds2_core::delegate_layout_ir!(Enum);
pds2_core::delegate_lean_struct_ir!(Enum);
pds2_core::delegate_rust_struct_ir!(Enum, cast: "number", extra: rust_extra);
pds2_core::delegate_ts_struct_ir!(Enum, cast: "number", extra: ts_extra);

impl ValueModel for Enum {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let e = view_of(native)?;
		match value {
			Expr::Const(Value::UnionDescriminator(name)) => {
				let (v, _) = e.values.iter().find(|(v, _)| *v == name).ok_or_else(|| {
					let known: Vec<&str> = e.values.iter().map(|(v, _)| v.as_str()).collect();
					anyhow!(
						"{} has no value {name:?}, expected one of {known:?}",
						cx.name(id)
					)
				})?;
				Ok(Construction::Variant((*v).clone(), vec![]))
			}
			Expr::Const(_) => {
				let n = int_of(value).ok_or_else(|| {
					anyhow!("{} can't be written as {}", cx.name(id), describe(value))
				})?;
				if let Some((v, _)) = e.values.iter().find(|(_, m)| *m == n) {
					return Ok(Construction::Variant((*v).clone(), vec![]));
				}
				let tag = cx.build(e.tag.target, value)?;
				Ok(Construction::Variant(e.unknown.clone(), vec![tag]))
			}
			v => bail!(
				"{} is written as a value name or number, got {}",
				cx.name(id),
				describe(v)
			),
		}
	}
	fn casts(&self, _cx: &Elaborator, _id: TypeId, native: &mir::NativeType) -> Vec<TypeId> {
		view(native).map(|e| vec![e.tag.target]).unwrap_or_default()
	}
	fn literal(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<Expr> {
		let e = view_of(native)?;
		match c {
			Construction::Variant(n, payload) if *n == e.unknown => match payload.as_slice() {
				[number] => cx.literal(number),
				_ => bail!("unknown enum value without its number"),
			},
			c => cx.construction_literal(c),
		}
	}
	fn lower_cast(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		to: TypeId,
	) -> Result<IrExpr> {
		let e = view_of(native)?;
		ensure!(
			cx.resolve(to) == cx.resolve(e.tag.target),
			"{} can't be cast to {}",
			cx.name(id),
			cx.name(to)
		);
		lower_enum_number(cx, &e, base)
	}
}

fn lower_enum_number(cx: &LoweringCx, e: &EnumView, base: IrExpr) -> Result<IrExpr> {
	let mut arms = Vec::with_capacity(e.values.len() + 1);
	for (v, number) in &e.values {
		let built = cx
			.elab
			.build(e.tag.target, &Expr::Const(Value::Signed(*number)))?;
		arms.push((
			IrPattern::Variant {
				name: (*v).clone(),
				payloads: vec![],
			},
			IrExpr::Const(IrConst::Pds(mir::ConstVal::from_expr(&built)?)),
		));
	}
	let n_var = cx.fresh_var();
	arms.push((
		IrPattern::Variant {
			name: e.unknown.clone(),
			payloads: vec![IrPattern::Bind(n_var, IrType::Pds(e.tag.target))],
		},
		IrExpr::Var(n_var),
	));
	Ok(IrExpr::MatchExpr {
		scrutinee: Box::new(base),
		arms,
	})
}

impl CodecLowering for Enum {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, TAG).map_or(0, |t| cx.min_size(t.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let e = view_of(cx.native)?;
		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let n = lower_enum_number(cx, &e, IrExpr::SelfVal)?;
		cx.encode_use(&mut enc, e.tag, n, &enc_scope)
			.context("enum number")?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let tag = cx
			.decode_use(&mut dec, "tag", e.tag, &dec_scope)
			.context("enum number")?;
		let num = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(tag.clone())));
		let mut arms = Vec::with_capacity(e.values.len() + 1);
		for (v, m) in &e.values {
			arms.push((
				IrPattern::Const(IrConst::Int(*m)),
				Block::ret(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Variant((*v).clone(), vec![]),
				}),
			));
		}
		arms.push((
			IrPattern::Wildcard,
			Block::ret(IrExpr::Construct {
				ty: cx.id,
				kind: ConstructKind::Variant(e.unknown.clone(), vec![tag]),
			}),
		));
		let ret = dec.let_(
			"enum_val",
			IrType::Pds(cx.id),
			Op::Match {
				scrutinee: num,
				arms,
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

fn literals<L: Lang>(core: &NativeCx<L>, e: &EnumView) -> Result<Vec<Tokens<L>>> {
	ensure!(
		scalar_of(core.types, e.tag.target).is_some_and(|s| s.is_number()),
		"enum `Tag` should be an integer scalar"
	);
	e.values
		.iter()
		.map(|(_, n)| {
			let lit = core
				.elab
				.build(e.tag.target, &Expr::Const(Value::Signed(*n)))?;
			(core.lower)(&lit, false)
		})
		.collect()
}

#[cfg(not(prefer_ir))]
impl Enum {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let e = view_of(ctx.core.native)?;
		let tag = e.tag.target;
		let names = ctx.core.names;
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(names.serialize(tag))(&number(_0), output)
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				Ok(from_number($(ctx.deserialize_call(e.tag))?))
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(names.sized(tag, quote!(&number(_0))))
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Enum);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Enum {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Enum);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Enum {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Enum {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let e = view_of(ctx.core.native)?;
		let tag = e.tag.target;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(names.serialize(tag))(number(_0), output);
			}

			export function $(ctx.func("deserialize"))(input: $pinput): Ty {
				return from_number($(ctx.deserialize_call(e.tag)));
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $(names.sized(tag, quote!(number(_0))));
			}
		})
	}
}
