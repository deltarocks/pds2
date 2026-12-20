use anyhow::{Context as _, Result, bail};
use genco::lang::rust;
use pds2_core::hir::TypeId;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{Construction, Expr, Value};
use pds2_core::specializer::expr::{Elaborator, Traced, describe};
use pds2_core::specializer::{CheckCx, Function, check};

use crate::Bytes;
use pds2_core::specializer::WireCodec;

fn codec_for<'a>(
	cx: &'a Elaborator,
	codec: Option<String>,
	ty: Option<TypeId>,
) -> Result<&'static str> {
	let name = match (codec, ty) {
		(Some(codec), _) => codec,
		(None, Some(ty)) => default_codec(cx, ty)?,
		(None, None) => Bytes::NAME.to_owned(),
	};
	cx.reg
		.codec_name(&name)
		.filter(|c| cx.reg.codec_wire(c) == pds2_core::specializer::Wire::Bytes)
		.with_context(|| format!("no codec {name:?} encodes bytes"))
}

fn default_codec(cx: &Elaborator, ty: TypeId) -> Result<String> {
	let is_bytes_codec = |codec: &str| {
		cx.reg
			.codec_name(codec)
			.is_some_and(|c| cx.reg.codec_wire(c) == pds2_core::specializer::Wire::Bytes)
	};
	let mut declared: Vec<&str> = cx.types()[ty]
		.reprs
		.values()
		.flatten()
		.map(|codec| codec.as_str())
		.filter(|codec| is_bytes_codec(codec))
		.collect();
	declared.sort_unstable();
	declared.dedup();
	match declared.as_slice() {
		[] => {}
		[codec] => return Ok((*codec).to_owned()),
		several => anyhow::bail!(
			"{} has the codecs {several:?}, name one: `serialized(value, {})`",
			cx.name(ty),
			several[0]
		),
	}
	let id = cx.resolve(ty);
	Ok(cx
		.encoder_name(id)
		.ok()
		.and_then(|(native, name)| {
			cx.reg
				.encoder_codecs_of(native, name.as_str())
				.into_iter()
				.find(|codec| is_bytes_codec(codec))
		})
		.unwrap_or(Bytes::NAME)
		.to_owned())
}

pub struct Serialized;

impl Function for Serialized {
	fn call(&self, cx: &Elaborator, _ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let (value, codec) = match args {
			[value] => (value, None),
			[value, codec] => (value, Some(check::codec_name(codec)?)),
			_ => bail!("`serialized(value)` takes one value and an optional codec"),
		};
		let value = cx.elaborate(value.clone())?;
		let codec = codec_for(cx, codec, value.ty())?;
		let bytes = pds2_core::codec::CodecRuntime::new(cx)
			.encode_root(codec, &value)
			.map_err(|e| cx.runtime_failure(e))
			.context("serialized(...)")?;
		Ok(Some(Expr::Const(Value::Bytes(bytes))))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<rust::Tokens>> {
		check::rust_serialized::<Bytes>(cx, call)
	}
	fn ts_check(&self, cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
		check::ts_serialized::<Bytes>(cx, call)
	}
}

pub struct Deserialized;

impl Function for Deserialized {
	fn call(&self, cx: &Elaborator, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let Some(ty) = ty else {
			return Ok(None);
		};
		let (bytes, codec) = match args {
			[bytes] => (bytes, None),
			[bytes, codec] => (bytes, Some(check::codec_name(codec)?)),
			_ => bail!("`deserialized(bytes)` takes one value and an optional codec"),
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
		let codec = codec_for(cx, codec, Some(ty))?;
		let (value, skipped) = pds2_core::codec::CodecRuntime::new(cx)
			.decode_root(codec, ty, &bytes)
			.map_err(|e| cx.runtime_failure(e))
			.with_context(|| format!("deserialized(...) as {}", cx.name(ty)))?;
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
		check::rust_deserialized::<Bytes>(cx, call)
	}
	fn ts_check(&self, cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
		check::ts_deserialized::<Bytes>(cx, call)
	}
}
