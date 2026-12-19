use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds_bytes_runtime::asn1;
use pds2_core::ast::Ident;
use pds2_core::generator::common::sanitize;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::{FunctionCodegen, 
	AstHir, LowerCx, Members, StructCodegen, NativeLayout, SlotVisitor, RustCx, RustCodecCx, RustRepr, RustWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, tlv_functions};
use crate::tags::own;
use crate::wire::{expect, put, written};

#[derive(Clone, Copy)]
pub struct Enumerated;

fn values(native: &mir::NativeType) -> Result<Vec<(&Ident, i128)>> {
	let values = native
		.body
		.iter()
		.map(|item| {
			let name = item.expect_name()?;
			let n = match item.constant("number") {
				Some(Value::Signed(n)) => *n,
				Some(Value::Unsigned(n)) => i128::try_from(*n)?,
				other => {
					bail!("enumerated value {name:?} needs an integer `number`, got {other:?}")
				}
			};
			Ok((name, n))
		})
		.collect::<Result<Vec<_>>>()?;
	ensure!(
		!values.is_empty(),
		"an enumerated type needs at least one value"
	);
	for (i, (a, n)) in values.iter().enumerate() {
		if let Some((b, _)) = values[i + 1..].iter().find(|(_, m)| m == n) {
			bail!("enumerated values {a:?} and {b:?} are both {n}");
		}
	}
	Ok(values)
}

fn number_of(
	cx: &Elaborator,
	id: TypeId,
	native: &mir::NativeType,
	c: &Construction,
) -> Result<i128> {
	let Construction::Variant(name, _) = c else {
		bail!(
			"{} is constructed from a value name, got {c:?}",
			cx.name(id)
		);
	};
	values(native)?
		.into_iter()
		.find(|(v, _)| *v == name)
		.map(|(_, n)| n)
		.ok_or_else(|| anyhow!("{} has no value {name:?}", cx.name(id)))
}

impl AstHir for Enumerated {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		for f in ctx.body {
			let name = f.expect_name()?;
			ensure!(
				matches!(f.constant("number"), Some(hir::Value::Number(_))),
				"enumerated value {name:?} needs an integer `number`"
			);
			ensure!(f.ty.is_none(), "enumerated value {name:?} carries no type");
		}
		Ok(vec![])
	}
}

impl NativeLayout for Enumerated {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
	fn members(&self, native: &mir::NativeType) -> Members {
		Members {
			variants: native.body.iter().filter_map(|i| i.name.clone()).collect(),
			..Default::default()
		}
	}
}

impl ValueModel for Enumerated {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let values = values(native)?;
		let found = match value {
			Expr::Const(Value::UnionDescriminator(name)) => values
				.iter()
				.find(|(v, _)| sanitize(v.as_str()) == sanitize(name.as_str())),
			v => bail!(
				"{} is written as a value name, got {}",
				cx.name(id),
				describe(v)
			),
		};
		let (v, _) = found.ok_or_else(|| {
			let known: Vec<&str> = values.iter().map(|(v, _)| v.as_str()).collect();
			anyhow!(
				"{} has no value {}, expected one of {known:?}",
				cx.name(id),
				describe(value)
			)
		})?;
		Ok(Construction::Variant((*v).clone(), vec![]))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Enumerated {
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
		let Construction::Variant(name, _) = c else {
			bail!("enumerated is constructed from a value name, got {c:?}");
		};
		Ok(quote!($(cx.names.ty(id))::$(cx.names.variant(id, name.as_str()))))
	}

	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Enumerated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Enumerated {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		check(ctx)?;
		let values = values(ctx.core.native)?;
		own(ctx.core.types, ctx.core.id)?.context("enumerated has a tag")?;
		let v = |n: &Ident| ctx.core.variant(n.as_str());
		Ok(quote! {
			$(ctx.derive())
			pub enum $(ctx.nominal()) {
				$(for (n, _) in &values join($['\r']) => $(v(n)),)
			}

			pub fn number(_0: &Ty) -> i128 {
				match _0 {
					$(for (n, num) in &values join($['\r']) => Ty::$(v(n)) => $(num.to_string()),)
				}
			}
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let values = values(ctx.core.native)?;
		let own = own(ctx.core.types, ctx.core.id)?.context("enumerated has a tag")?;
		let a = &asn1();
		let v = |n: &Ident| ctx.core.variant(n.as_str());
		let body = Body {
			ser: quote!($a::write_integer(output, number(_0)); Ok(())),
			de: quote! {
				Ok(match $a::integer(input, constructed)? {
					$(for (n, num) in &values join($['\r']) => $(num.to_string()) => Ty::$(v(n)),)
					value => return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "UnknownEnumValue")) {
						value: value.clamp(i64::MIN.into(), i64::MAX.into()) as i64,
					}).into()),
				})
			},
			size: quote!($a::integer_size(number(_0))),
		};
		Ok(tlv_functions(ctx, rules_of, own, body))
	}
}

impl<C: Asn1Codec> Encoder<C> for Enumerated {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let n = number_of(cx.elab, v.id, v.native, v.c)?;
		let own = own(cx.types(), v.id)?.context("enumerated has a tag")?;
		let content = written(|o| {
			asn1::write_integer(o, n);
			Ok(())
		})?;
		put(out, own, &content);
		Ok(())
	}

	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction> {
		let name = cx.name(t.id);
		let own = own(cx.types(), t.id)?.context("enumerated has a tag")?;
		let el = expect(input, own, C::RULES.der(), &name)?;
		let n = el.read(asn1::integer)?;
		let (v, _) = values(t.native)?
			.into_iter()
			.find(|(_, m)| *m == n)
			.ok_or_else(|| {
				let value = n.clamp(i64::MIN.into(), i64::MAX.into());
				cx.elab
					.throw_runtime_with("UnknownEnumValue", vec![("value", pds2_core::mir::Value::Signed(value))])
					.context(format!("{name} has no value numbered {n}"))
			})?;
		Ok(Construction::Variant(v.clone(), vec![]))
	}
}
