use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::generator::common::scalar_of;
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val, bits_of, float_of, int_of, width, wrap};
use pds2_core::specializer::{Facets, Registry, Scalar};

pub mod error;
mod encoding;
mod functions;
mod input;
pub mod reflect;

pub use encoding::{
	Bytes, CodecRoots, Encoder, Encoding, register_codec, register_encoder, write_varint,
};
pub use functions::{Deserialized, Serialized};
pub use input::Input;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Endian {
	Be,
	Le,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedNumeric {
	pub scalar: Scalar,
	pub bytes: usize,
	pub endian: Endian,
}

/// If `id` resolves to a fixed-width big- or little-endian numeric scalar in `bytes`
/// (`u8`..`u64`, `i8`..`i64`, `f32`, `f64`), returns its scalar, byte width, and endianness.
pub fn fixed_numeric(types: &mir::TypeMap, mut id: TypeId) -> Option<FixedNumeric> {
	if types.nominal(id).is_some() {
		return None;
	}
	while let mir::TypeKind::Alias(t) = &types[id].kind {
		id = t.target;
	}
	if !types[id].params.is_empty() {
		return None;
	}
	let mir::TypeKind::Native(n) = &types[id].kind else {
		return None;
	};
	if n.specializer.is_some() || n.library.as_ref().map(|l| l.as_str()) != Some("bytes") {
		return None;
	}
	let endian = match n.attr("encoding")?.first()?.as_str() {
		"be" => Endian::Be,
		"le" => Endian::Le,
		_ => return None,
	};
	let scalar = scalar_of(types, id)?;
	if !scalar.is_number() {
		return None;
	}
	let bytes = (width(scalar)? / 8) as usize;
	Some(FixedNumeric {
		scalar,
		bytes,
		endian,
	})
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarEncoding {
	Varint,
	Varint64,
	Zigzag,
	Le,
	Be,
	Raw,
}

impl ScalarEncoding {
	pub const ALL: [ScalarEncoding; 6] = [
		ScalarEncoding::Varint,
		ScalarEncoding::Varint64,
		ScalarEncoding::Zigzag,
		ScalarEncoding::Le,
		ScalarEncoding::Be,
		ScalarEncoding::Raw,
	];

	pub fn name(&self) -> &'static str {
		match self {
			ScalarEncoding::Varint => "varint",
			ScalarEncoding::Varint64 => "varint64",
			ScalarEncoding::Zigzag => "zigzag",
			ScalarEncoding::Le => "le",
			ScalarEncoding::Be => "be",
			ScalarEncoding::Raw => "raw",
		}
	}
}

impl Encoder for ScalarEncoding {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let Construction::Literal(value) = v.c else {
			bail!("{} is not a literal", cx.name(v.id));
		};
		let s = scalar_of(cx.types(), v.id).ok_or_else(|| {
			anyhow!(
				"{} needs `@scalar` for `@encoding {}`",
				cx.name(v.id),
				self.name()
			)
		})?;
		let e = Expr::Construct(v.id, v.c.clone());
		let int = || int_of(&e).ok_or_else(|| anyhow!("{value:?} is not an integer"));
		match (self, s) {
			(ScalarEncoding::Raw, Scalar::String | Scalar::Bytes) => match value {
				Value::String(s) => out.extend_from_slice(s.as_bytes()),
				Value::Bytes(b) => out.extend_from_slice(b),
				v => bail!("{v:?} is not a string or bytes"),
			},
			(ScalarEncoding::Le | ScalarEncoding::Be, s) => {
				let bits = width(s).ok_or_else(|| anyhow!("{s:?} has no fixed width"))?;
				let raw = match s {
					Scalar::F32 => {
						(float_of(&e).ok_or_else(|| anyhow!("{value:?} is not a number"))? as f32)
							.to_bits() as u64
					}
					Scalar::F64 => float_of(&e)
						.ok_or_else(|| anyhow!("{value:?} is not a number"))?
						.to_bits(),
					_ => bits_of(int()?, bits),
				};
				let bytes = raw.to_le_bytes();
				let bytes = &bytes[..(bits / 8) as usize];
				if *self == ScalarEncoding::Le {
					out.extend_from_slice(bytes);
				} else {
					out.extend(bytes.iter().rev());
				}
			}
			(ScalarEncoding::Varint | ScalarEncoding::Varint64 | ScalarEncoding::Zigzag, s)
				if s.is_number() || s == Scalar::Bool =>
			{
				ensure!(
					!matches!(s, Scalar::F32 | Scalar::F64),
					"{} can't be a varint",
					cx.name(v.id)
				);
				let bits = width(s).expect("integer scalar");
				let n = int()?;
				let u = match self {
					ScalarEncoding::Varint => bits_of(n, bits),
					ScalarEncoding::Varint64 => bits_of(n, 64),
					_ => bits_of((n << 1) ^ (n >> (bits - 1)), bits),
				};
				write_varint(out, u);
			}
			(e, s) => bail!(
				"`@encoding {}` can't encode {s:?} ({})",
				e.name(),
				cx.name(v.id)
			),
		}
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let s = scalar_of(cx.types(), t.id).ok_or_else(|| {
			anyhow!(
				"{} needs `@scalar` for `@encoding {}`",
				cx.name(t.id),
				self.name()
			)
		})?;
		let int = |n: i128| {
			if s == Scalar::Bool {
				Value::Bool(n != 0)
			} else {
				Value::Signed(wrap(n, s))
			}
		};
		let value = match (self, s) {
			(ScalarEncoding::Raw, Scalar::String) => Value::String(
				String::from_utf8(input.rest().to_vec())
					.map_err(|e| anyhow!("{} is not UTF-8: {e}", cx.name(t.id)))?,
			),
			(ScalarEncoding::Raw, Scalar::Bytes) => Value::Bytes(input.rest().to_vec()),
			(ScalarEncoding::Le | ScalarEncoding::Be, s) => {
				let bits = width(s).ok_or_else(|| anyhow!("{s:?} has no fixed width"))?;
				let bytes = input.take((bits / 8) as usize)?;
				let mut buf = [0u8; 8];
				if *self == ScalarEncoding::Le {
					buf[..bytes.len()].copy_from_slice(bytes);
				} else {
					for (to, b) in buf.iter_mut().zip(bytes.iter().rev()) {
						*to = *b;
					}
				}
				let raw = u64::from_le_bytes(buf);
				match s {
					Scalar::F32 => Value::Float(f64::from(f32::from_bits(raw as u32))),
					Scalar::F64 => Value::Float(f64::from_bits(raw)),
					_ => int(i128::from(raw)),
				}
			}
			(ScalarEncoding::Varint | ScalarEncoding::Varint64 | ScalarEncoding::Zigzag, s)
				if s.is_number() || s == Scalar::Bool =>
			{
				ensure!(
					!matches!(s, Scalar::F32 | Scalar::F64),
					"{} can't be a varint",
					cx.name(t.id)
				);
				let bits = width(s).expect("integer scalar");
				let at = input.position();
				let u = input.varint()?;
				let fits = |u: u64| bits == 64 || u >> bits == 0;
				int(match self {
					ScalarEncoding::Varint64 => i128::from(u as i64),
					ScalarEncoding::Varint => {
						ensure!(fits(u), "byte {at}: varint {u} does not fit {bits} bits");
						i128::from(u)
					}
					_ => {
						ensure!(fits(u), "byte {at}: zigzag {u} does not fit {bits} bits");
						i128::from(u >> 1) ^ -i128::from(u & 1)
					}
				})
			}
			(e, s) => bail!(
				"`@encoding {}` can't decode {s:?} ({})",
				e.name(),
				cx.name(t.id)
			),
		};
		Ok(Construction::Literal(value))
	}

	fn min_size(&self, cx: &Encoding, id: TypeId, _native: &mir::NativeType) -> usize {
		match self {
			ScalarEncoding::Le | ScalarEncoding::Be => scalar_of(cx.types(), id)
				.and_then(width)
				.map_or(0, |bits| (bits / 8) as usize),
			ScalarEncoding::Varint | ScalarEncoding::Varint64 | ScalarEncoding::Zigzag => 1,
			ScalarEncoding::Raw => 0,
		}
	}
}

fn register_facets(reg: &mut Facets) {
	for e in ScalarEncoding::ALL {
		register_encoder(reg, e.name(), e);
	}
}

pub struct BytesFile;

impl pds2_core::specializer::Parser for BytesFile {
	fn parse(&self, data: &[u8]) -> Result<pds2_core::ast::Value> {
		Ok(pds2_core::ast::Value::Bytes(data.to_vec()))
	}
}

pub fn register(reg: &mut Registry) {
	reg.register_definition("error", error::ErrorDef);
	reg.register_parser("bytes", BytesFile);
	let library = reg.library("bytes");
	library
		.set_prelude(Box::leak(
			format!(
				"{}\n{}",
				include_str!("../prelude.pds"),
				pds_bytes_runtime::ERRORS_IMPORT
			)
			.into_boxed_str(),
		))
		.set_wire(pds2_core::specializer::Wire::Bytes)
		.register_function("serialized", Serialized)
		.register_function("deserialized", Deserialized);
	register_facets(library);
	register_codec::<Bytes>(reg);
	reg.register_rust_wire_codec::<Bytes, pds2_core::specializer::RustDefault>();
	reg.register_rust_wire_codec::<Bytes, pds2_core::specializer::RustShared>();
	reg.register_rust_wire_codec::<Bytes, pds2_core::specializer::RustView>();
	reg.register_ts_wire_codec::<Bytes>();
}
