use anyhow::{Context as _, Result, bail};
use genco::lang::rust;
use pds2_core::hir::TypeId;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{Construction, Expr, Value};
use pds2_core::specializer::expr::{Elaborator, Traced, describe};
use pds2_core::specializer::{CheckCx, Function, Wire, check};

use crate::Encoding;

pub struct Serialized;

impl Function for Serialized {
	fn call(&self, cx: &Elaborator, _ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let [value] = args else {
			bail!("`serialized(value)` takes one value");
		};
		let value = cx.elaborate(value.clone())?;
		let bytes = Encoding::new(cx)
			.encode_root(&value)
			.context("serialized(...)")?;
		Ok(Some(Expr::Const(Value::Bytes(bytes))))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<rust::Tokens>> {
		check::rust_serialized(cx, call, Wire::Bytes)
	}
	fn ts_check(&self, cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
		check::ts_serialized(cx, call)
	}
}

pub struct Deserialized;

impl Function for Deserialized {
	fn call(&self, cx: &Elaborator, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let Some(ty) = ty else {
			return Ok(None);
		};
		let [bytes] = args else {
			bail!("`deserialized(bytes)` takes one value");
		};
		let bytes = match bytes {
			Expr::Call(..) => cx.elaborate(bytes.clone())?,
			e => cx.operand(e.clone())?,
		};
		let bytes = match bytes {
			Expr::Const(v) | Expr::Construct(_, Construction::Literal(v))
				if let Some(b) = v.bytes() =>
			{
				b
			}
			e => bail!("deserialized(...) takes bytes, got {}", describe(&e)),
		};
		let enc = Encoding::new(cx);
		let value = enc
			.decode_root(ty, &bytes)
			.with_context(|| format!("deserialized(...) as {}", cx.name(ty)))?;
		let skipped = enc.skipped();
		if !skipped.is_empty() {
			let list: Vec<String> = skipped
				.iter()
				.map(|(what, n)| format!("{what} ({n}x)"))
				.collect();
			tracing::warn!(
				"deserialized(...) as {} skipped {}",
				cx.name(ty),
				list.join(", ")
			);
		}
		Ok(Some(value))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<rust::Tokens>> {
		check::rust_deserialized(cx, call, Wire::Bytes)
	}
	fn ts_check(&self, cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
		check::ts_deserialized(cx, call)
	}
}
