use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::generator::common::sanitize;
use pds2_core::generator::layout;
use pds2_core::hir::{HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::{CodecCx, FunctionCodegen, 
	AstHir, BoxCost, Embed, LowerCx, Members, StructCodegen, NativeLayout,
	Projection, SlotVisitor, RustCx, RustCodecCx, RustRepr, RustWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::Asn1Codec;
use crate::code::{asn1, check, error, tag_pattern};
use crate::tags::{Tags, distinct, show};
use crate::wire::peek;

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

impl NativeLayout for Choice {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		for (name, ty) in &native.fields {
			v.slot(name, ty.target, Embed::Boxable(BoxCost::Low));
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		Members {
			variants: native.fields.iter().map(|(n, _)| n.clone()).collect(),
			..Default::default()
		}
	}
}

impl ValueModel for Choice {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::Record(fields) = value else {
			bail!(
				"{} is written as `(variant: value)`, got {}",
				cx.name(id),
				describe(value)
			);
		};
		let [(name, payload)] = fields.as_slice() else {
			bail!(
				"a {} value names one variant, got {} fields",
				cx.name(id),
				fields.len()
			);
		};
		let (arm, ty) = native
			.fields
			.iter()
			.find(|(n, _)| sanitize(n.as_str()) == sanitize(name.as_str()))
			.ok_or_else(|| {
				let known: Vec<&str> = native.fields.iter().map(|(n, _)| n.as_str()).collect();
				anyhow!(
					"{} has no variant {name:?}, expected one of {known:?}",
					cx.name(id)
				)
			})?;
		let payload = cx
			.coerce(payload.clone(), ty.target)
			.with_context(|| format!("variant {name:?}"))?;
		Ok(Construction::Variant(arm.clone(), vec![payload]))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Choice {
	fn nominal(&self) -> bool {
		true
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let Construction::Variant(name, payload) = c else {
			bail!("choice is constructed from a variant, got {c:?}");
		};
		let [value] = payload.as_slice() else {
			bail!("variant {name:?} holds one value");
		};
		let value = cx.names.slot_new(id, name, (cx.lower)(value)?);
		Ok(layout::call(
			quote!($(cx.names.ty(id))::$(cx.names.variant(id, name.as_str()))),
			vec![value],
		))
	}

	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Choice {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Choice {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		check(ctx)?;
		let arms = arms(ctx.core.types, ctx.core.native)?;
		let v = |arm: &Arm| ctx.core.variant(arm.name.as_str());
		let decl = arms
			.iter()
			.map(|arm| quote!($(v(arm))($(ctx.core.slot_ty(arm.name, arm.ty.target))),))
			.collect();
		Ok(quote! {
			$(ctx.derive())
			pub enum $(ctx.nominal()) $(layout::block(decl))
		})
	}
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

impl<C: Asn1Codec> Encoder<C> for Choice {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let Construction::Variant(name, payload) = v.c else {
			bail!("{} is constructed from a variant", cx.name(v.id));
		};
		let [value] = payload.as_slice() else {
			bail!("variant {name:?} holds one value");
		};
		let arms = arms(cx.types(), v.native)?;
		let arm = arms
			.iter()
			.find(|a| a.name == name)
			.ok_or_else(|| anyhow!("{} has no variant {name:?}", cx.name(v.id)))?;
		cx.encode_use(arm.ty, value, &v.scope(), out)
			.with_context(|| format!("variant {name:?}"))
	}

	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction> {
		let at = input.position();
		let name = cx.name(t.id);
		let arms = arms(cx.types(), t.native)?;
		let tag = peek(input)?.ok_or_else(|| anyhow!("byte {at}: the input ends before {name}"))?;
		let arm = arms
			.iter()
			.find(|a| {
				matches!(&a.tags, Tags::Any) || matches!(&a.tags, Tags::Of(of) if of.contains(&tag))
			})
			.ok_or_else(|| anyhow!("byte {at}: {name} has no variant tagged {}", show(tag)))?;
		let value = cx
			.decode_use(arm.ty, &t.scope(), input)
			.with_context(|| format!("variant {:?}", arm.name))?;
		Ok(Construction::Variant(arm.name.clone(), vec![value]))
	}
}
