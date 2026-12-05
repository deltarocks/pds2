use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds_bytes_runtime::Input as Rt;
use pds_bytes_runtime::asn1;
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{
	AstHir, Embed, LowerCx, Names, NativeCodegen, NativeCodegenCtx, NativeLayout, SlotVisitor,
	VALUE, specialization_use, visit_specialization,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::Rules;
use crate::code::{Body, asn1, check, tlv_module};
use crate::tags::{own, show, value};
use crate::wire::{done, element, expect, put, rt};

#[derive(Clone, Copy)]
pub struct Tagged {
	pub explicit: bool,
	pub rules: Rules,
}

impl AstHir for Tagged {}

impl NativeLayout for Tagged {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Fixed, v);
	}
}

impl ValueModel for Tagged {
	fn construct(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let inner = crate::tags::value(native)?.target;
		Ok(Construction::Wrap(Box::new(
			cx.coerce(value.clone(), inner)?,
		)))
	}
}

fn wrapped(c: &Construction) -> Result<&Expr> {
	match c {
		Construction::Wrap(inner) => Ok(inner),
		c => bail!("a tagged value is constructed from its value, got {c:?}"),
	}
}

impl NativeCodegen<Rust> for Tagged {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		Some(names.ty(specialization_use(native, VALUE)?.target))
	}

	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		(cx.lower)(wrapped(c)?)
	}

	fn generate(&self, ctx: &NativeCodegenCtx<Rust>) -> Result<rust::Tokens> {
		check(ctx)?;
		let own = own(ctx.types, ctx.id)?.context("a tagged type has a tag")?;
		let inner = value(ctx.native)?;
		let t = inner.target;
		let names = ctx.names;
		let body = match self.explicit {
			true => Body {
				ser: quote!($(names.serialize(t))(_0, output)),
				de: quote! {
					$(asn1())::constructed(constructed)?;
					$(ctx.deserialize_call(inner))
				},
				size: quote!($(names.size_of(t))(_0)),
			},
			false => {
				let guard = match names.guarded(t) {
					true => quote!($(rust::import("crate::pds", "stack"))::check()?;),
					false => quote!(),
				};
				Body {
					ser: quote! {
						$(&guard)
						$(names.item(t, "serialize_content"))(_0, output)
					},
					de: quote! {
						$(&guard)
						$(names.item(t, "deserialize_content"))(input, constructed)
					},
					size: quote!($(names.item(t, "content_size"))(_0)),
				}
			}
		};
		Ok(tlv_module(
			self.rules,
			own,
			quote!(pub type Ty = $(names.ty(t));),
			body,
		))
	}
}

impl Encoder for Tagged {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let own = own(cx.types(), v.id)?.context("a tagged type has a tag")?;
		let mut inner = Vec::new();
		cx.encode_use(value(v.native)?, wrapped(v.c)?, &v.scope(), &mut inner)?;
		if self.explicit {
			put(out, own, &inner);
			return Ok(());
		}
		let header = Rt::new(&inner);
		let (_, constructed) = rt(0, asn1::read_identifier(&header))?;
		out.extend(asn1::identifier(own.tag, constructed));
		out.extend_from_slice(&inner[header.offset()..]);
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let der = self.rules.der();
		let name = cx.name(t.id);
		let own = own(cx.types(), t.id)?.context("a tagged type has a tag")?;
		let inner = value(t.native)?;
		let value = if self.explicit {
			let el = expect(input, own, der, &name)?;
			ensure!(
				el.constructed,
				"{name} is explicitly tagged, but is encoded primitive"
			);
			let mut content = el.content();
			let value = cx.decode_use(inner, &t.scope(), &mut content)?;
			done(&content, &name)?;
			value
		} else {
			let at = input.position();
			let el = element(input, der)?;
			ensure!(
				el.tag == own.tag,
				"byte {at}: {name} starts with {}, got {}",
				show(own.tag),
				show(el.tag)
			);
			let inner_own = crate::tags::own(cx.types(), inner.target)?.ok_or_else(|| {
				anyhow!("{} has no tag of its own to replace", cx.name(inner.target))
			})?;
			let header = Rt::new(el.raw);
			rt(at, asn1::read_identifier(&header))?;
			let mut retagged = asn1::identifier(inner_own.tag, el.constructed);
			retagged.extend_from_slice(&el.raw[header.offset()..]);
			let mut retagged_input = Input::at(&retagged, at);
			let value = cx.decode_use(inner, &t.scope(), &mut retagged_input)?;
			done(&retagged_input, &name)?;
			value
		};
		Ok(Construction::Wrap(Box::new(value)))
	}
}
