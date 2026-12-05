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
use pds2_core::specializer::{
	AstHir, LowerCx, Members, NativeCodegen, NativeCodegenCtx, NativeLayout, SlotVisitor,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::Rules;
use crate::code::{Body, asn1, check, error, tlv_module};
use crate::tags::own;
use crate::wire::{expect, put, written};

#[derive(Clone, Copy)]
pub struct Enumerated {
	pub rules: Rules,
}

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

impl NativeCodegen<Rust> for Enumerated {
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

	fn generate(&self, ctx: &NativeCodegenCtx<Rust>) -> Result<rust::Tokens> {
		check(ctx)?;
		let values = values(ctx.native)?;
		let own = own(ctx.types, ctx.id)?.context("enumerated has a tag")?;
		let a = &asn1();
		let v = |n: &Ident| ctx.variant(n.as_str());
		let decl = quote! {
			$(ctx.derive())
			pub enum $(ctx.nominal()) {
				$(for (n, _) in &values join($['\r']) => $(v(n)),)
			}

			pub fn number(_0: &Ty) -> i128 {
				match _0 {
					$(for (n, num) in &values join($['\r']) => Ty::$(v(n)) => $(num.to_string()),)
				}
			}
		};
		let body = Body {
			ser: quote!($a::write_integer(output, number(_0)); Ok(())),
			de: quote! {
				Ok(match $a::integer(input, constructed)? {
					$(for (n, num) in &values join($['\r']) => $(num.to_string()) => Ty::$(v(n)),)
					_ => return Err($(error("InvalidValue"))),
				})
			},
			size: quote!($a::integer_size(number(_0))),
		};
		Ok(tlv_module(self.rules, own, decl, body))
	}
}

impl Encoder for Enumerated {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let n = number_of(cx.elab, v.id, v.native, v.c)?;
		let own = own(cx.types(), v.id)?.context("enumerated has a tag")?;
		let content = written(|o| {
			asn1::write_integer(o, n);
			Ok(())
		})?;
		put(out, own, &content);
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let name = cx.name(t.id);
		let own = own(cx.types(), t.id)?.context("enumerated has a tag")?;
		let el = expect(input, own, self.rules.der(), &name)?;
		let n = el.read(asn1::integer)?;
		let (v, _) = values(t.native)?
			.into_iter()
			.find(|(_, m)| *m == n)
			.ok_or_else(|| anyhow!("{name} has no value numbered {n}"))?;
		Ok(Construction::Variant(v.clone(), vec![]))
	}
}
