use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds_bytes_runtime::Input as Rt;
use pds_bytes_runtime::asn1::{self, Kind};
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val, int_of, wrap};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::reflect::{bytes_of, string_of};
use pds2_core::specializer::{CodecCx, FunctionCodegen, 
	AstHir, Function, LowerCx, StructCodegen, NativeLayout, Scalar, SlotVisitor,
	RustCx, RustCodecCx, RustRepr, RustWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, error, rules, tlv_functions};
use crate::tags::{own, string_kind};
use crate::wire::{element, expect, put, rt, written};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prim {
	Boolean,
	Integer,
	Null,
	BitString,
	OctetString,
	Oid,
	RelativeOid,
	UtcTime,
	GeneralizedTime,
	String,
	Any,
}

#[derive(Clone, Copy)]
pub struct Primitive {
	pub prim: Prim,
}

fn scalar(native: &mir::NativeType) -> Option<Scalar> {
	native
		.scalar
		.as_ref()
		.and_then(|s| Scalar::parse(s.as_str()))
}

#[derive(Clone, Copy)]
enum Shape {
	Boolean,
	Integer(Scalar),
	BigInteger,
	Null,
	BitString,
	Octets,
	Oid,
	RelativeOid,
	UtcTime,
	GeneralizedTime,
	Text(Kind),
	Any,
}

fn prim_ty(s: Scalar) -> &'static str {
	match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::Bool => "bool",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		Scalar::String => "String",
		Scalar::Bytes => "Vec<u8>",
	}
}

fn kind_name(k: Kind) -> &'static str {
	match k {
		Kind::Utf8 => "Utf8",
		Kind::Numeric => "Numeric",
		Kind::Printable => "Printable",
		Kind::Ia5 => "Ia5",
		Kind::Visible => "Visible",
		Kind::Universal => "Universal",
		Kind::Bmp => "Bmp",
	}
}

fn time_ty(prim: Prim) -> &'static str {
	match prim {
		Prim::UtcTime => "UtcTime",
		_ => "GeneralizedTime",
	}
}

fn parsed<T: std::str::FromStr>(s: &str, name: &str) -> Result<T> {
	s.parse()
		.map_err(|_| anyhow!("{s:?} is not a valid {name}"))
}

fn arc(e: &Expr) -> Option<u128> {
	match e {
		Expr::Const(Value::Unsigned(n)) => Some(*n),
		Expr::Const(Value::Signed(n)) => u128::try_from(*n).ok(),
		_ => None,
	}
}

fn arc_list(arcs: &[u128]) -> Construction {
	Construction::List(
		arcs.iter()
			.map(|a| Expr::Const(Value::Unsigned(*a)))
			.collect(),
	)
}

fn arcs_of(c: &Construction) -> Result<Vec<u128>> {
	let Construction::List(items) = c else {
		bail!("an object identifier is a list of arcs, got {c:?}");
	};
	items
		.iter()
		.map(|e| arc(e).ok_or_else(|| anyhow!("{} is not an arc", describe(e))))
		.collect()
}

pub struct OidFunction;

impl Function for OidFunction {
	fn call(&self, cx: &Elaborator, _ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let [dotted] = args else {
			bail!("`oid(\"1.2.3\")` takes one string");
		};
		let dotted = match cx.operand(dotted.clone())? {
			Expr::Const(Value::String(s)) => s,
			e => bail!("oid(...) takes a dotted string, got {}", describe(&e)),
		};
		let arcs = dotted
			.parse::<asn1::RelativeOid>()
			.map_err(|_| anyhow!("{dotted:?} is not dotted arcs like \"1.2.3\""))?;
		let arcs = arcs.arcs().iter().map(|a| Expr::Const(Value::Unsigned(*a)));
		Ok(Some(Expr::List(arcs.collect())))
	}
}

impl Primitive {
	fn shape(&self, native: &mir::NativeType) -> Result<Shape> {
		let s = scalar(native);
		Ok(match (self.prim, s) {
			(Prim::Boolean, Some(Scalar::Bool)) => Shape::Boolean,
			(Prim::Integer, Some(Scalar::Bytes)) => Shape::BigInteger,
			(Prim::Integer, Some(s))
				if s.is_number() && !matches!(s, Scalar::F32 | Scalar::F64) =>
			{
				Shape::Integer(s)
			}
			(Prim::Null, None) => Shape::Null,
			(Prim::BitString, None) => Shape::BitString,
			(Prim::OctetString, Some(Scalar::Bytes)) | (Prim::String, Some(Scalar::Bytes)) => {
				Shape::Octets
			}
			(Prim::Oid, None) => Shape::Oid,
			(Prim::RelativeOid, None) => Shape::RelativeOid,
			(Prim::UtcTime, None) => Shape::UtcTime,
			(Prim::GeneralizedTime, None) => Shape::GeneralizedTime,
			(Prim::String, Some(Scalar::String)) => {
				Shape::Text(string_kind(native)?.kind.ok_or_else(|| {
					anyhow!(
						"this ASN.1 string type has no fixed character set, declare it `@scalar bytes`"
					)
				})?)
			}
			(Prim::Any, Some(Scalar::Bytes)) => Shape::Any,
			(p, s) => bail!(
				"ASN.1 {p:?} can't be {}",
				s.map_or("without `@scalar`".to_owned(), |s| format!(
					"`@scalar {s:?}`"
				))
			),
		})
	}
}

impl AstHir for Primitive {}

impl NativeLayout for Primitive {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl ValueModel for Primitive {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		match (self.prim, value) {
			(Prim::Null, Expr::Record(fields)) if fields.is_empty() => {
				Ok(Construction::Record(vec![]))
			}
			(Prim::BitString, Expr::Const(v)) if let Some(bits) = v.bits() => {
				Ok(Construction::Literal(Value::Bits(bits)))
			}
			(Prim::Oid | Prim::RelativeOid, Expr::List(items)) => {
				let arcs = items
					.iter()
					.enumerate()
					.map(|(i, e)| {
						arc(&cx.operand(e.clone())?).ok_or_else(|| {
							anyhow!(
								"arc {i} of {} is not a non-negative integer, got {}",
								cx.name(id),
								describe(e)
							)
						})
					})
					.collect::<Result<Vec<_>>>()?;
				let valid = match self.prim {
					Prim::Oid => asn1::Oid::new(arcs.clone()).is_ok(),
					_ => asn1::RelativeOid::new(arcs.clone()).is_ok(),
				};
				ensure!(valid, "{arcs:?} is not a valid {}", cx.name(id));
				Ok(arc_list(&arcs))
			}
			(Prim::Oid | Prim::RelativeOid, v) => bail!(
				"{} is written as `oid(\"1.2.3\")` or a list of arcs, got {}",
				cx.name(id),
				describe(v)
			),
			(Prim::UtcTime | Prim::GeneralizedTime, Expr::Const(Value::String(s))) => {
				let name = cx.name(id);
				let canonical = match self.prim {
					Prim::UtcTime => parsed::<asn1::UtcTime>(s, &name)?.to_string(),
					_ => parsed::<asn1::GeneralizedTime>(s, &name)?.to_string(),
				};
				Ok(Construction::Literal(Value::String(canonical)))
			}
			(Prim::UtcTime | Prim::GeneralizedTime, v) => bail!(
				"{} is written as its text, like {:?}, got {}",
				cx.name(id),
				match self.prim {
					Prim::UtcTime => "250102030405Z",
					_ => "20250102030405Z",
				},
				describe(v)
			),
			(Prim::Null, v) => bail!("{} is written as `()`, got {}", cx.name(id), describe(v)),
			(_, v) => bail!(
				"{} is written as a bit string like 'b0101, got {}",
				cx.name(id),
				describe(v)
			),
		}
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Primitive {
	fn construct(
		&self,
		_cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		match (self.prim, c) {
			(Prim::Null, _) => Ok(quote!(())),
			(Prim::BitString, Construction::Literal(v)) if let Some(bits) = v.bits() => {
				let text: String = bits.iter().map(|b| if b { '1' } else { '0' }).collect();
				let string = rust::import("crate::pds", "BitVec");
				let macro_ = rust::import("crate::pds", "bits");
				Ok(quote!($string::from($macro_!($(quoted(text))))))
			}
			(Prim::Oid | Prim::RelativeOid, c) => {
				let arcs: Vec<String> = arcs_of(c)?.iter().map(u128::to_string).collect();
				let ty = match self.prim {
					Prim::Oid => "Oid",
					_ => "RelativeOid",
				};
				Ok(quote!($(asn1())::$ty::new(vec![$(arcs.join(", "))]).unwrap()))
			}
			(Prim::UtcTime | Prim::GeneralizedTime, Construction::Literal(Value::String(s))) => {
				let ty = time_ty(self.prim);
				Ok(quote!($(asn1())::$ty::try_from($(quoted(s.as_str()))).unwrap()))
			}
			(p, c) => bail!("ASN.1 {p:?} has no construction {c:?}"),
		}
	}

	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Primitive {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Primitive {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		check(ctx)?;
		let a = &asn1();
		let shape = self.shape(ctx.core.native)?;
		if !matches!(shape, Shape::Any) {
			own(ctx.core.types, ctx.core.id)?.context("a primitive has a tag")?;
		}
		let ty = match shape {
			Shape::Any | Shape::BigInteger | Shape::Octets => quote!(Vec<u8>),
			Shape::Boolean => quote!(bool),
			Shape::Integer(s) => quote!($(prim_ty(s))),
			Shape::Null => quote!(()),
			Shape::BitString => quote!($(rust::import("crate::pds", "BitVec"))),
			Shape::Oid => quote!($a::Oid),
			Shape::RelativeOid => quote!($a::RelativeOid),
			Shape::UtcTime => quote!($a::UtcTime),
			Shape::GeneralizedTime => quote!($a::GeneralizedTime),
			Shape::Text(_) => quote!(String),
		};
		Ok(quote!(pub type Ty = $ty;))
	}
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let a = &asn1();
		let r = &rules(rules_of);
		let shape = self.shape(ctx.core.native)?;
		if let Shape::Any = shape {
			let (pinput, poutput, presult) = ctx.io();
			return Ok(quote! {
				pub fn $(ctx.func("serialize"))(_0: &Ty, output: &mut $poutput) -> $(&presult)<()> {
					Ok($r::write_any(output, _0)?)
				}

				pub fn $(ctx.func("deserialize"))(input: &mut $pinput) -> $(&presult)<Ty> {
					Ok($r::any(input)?)
				}

				pub fn $(ctx.func("size_of"))(_0: &Ty) -> usize {
					_0.len()
				}
			});
		}
		let own = own(ctx.core.types, ctx.core.id)?.context("a primitive has a tag")?;
		let body = match shape {
			Shape::Boolean => Body {
				ser: quote!($a::write_boolean(output, *_0); Ok(())),
				de: quote!(Ok($r::boolean(input, constructed)?)),
				size: quote!(1),
			},
			Shape::Integer(s) => {
				let ty = prim_ty(s);
				Body {
					ser: quote!($a::write_integer(output, i128::from(*_0)); Ok(())),
					de: quote!(Ok($ty::try_from($a::integer(input, constructed)?).map_err(|_| $(error("IntegerOverflow")))?)),
					size: quote!($a::integer_size(i128::from(*_0))),
				}
			}
			Shape::BigInteger => Body {
				ser: quote!(Ok($a::write_big_integer(output, _0)?)),
				de: quote!(Ok($a::big_integer(input, constructed)?)),
				size: quote!(_0.len()),
			},
			Shape::Null => Body {
				ser: quote!(Ok(())),
				de: quote!(Ok($a::null(input, constructed)?)),
				size: quote!(0),
			},
			Shape::BitString => Body {
				ser: quote!($a::write_bit_string(output, _0); Ok(())),
				de: quote!(Ok($r::bit_string(input, constructed)?)),
				size: quote!($a::bit_string_size(_0)),
			},
			Shape::Octets => Body {
				ser: quote!(output.write(_0); Ok(())),
				de: quote!(Ok($r::octets(input, constructed)?)),
				size: quote!(_0.len()),
			},
			Shape::Oid => Body {
				ser: quote!($a::write_oid(output, _0); Ok(())),
				de: quote!(Ok($a::oid(input, constructed)?)),
				size: quote!($a::oid_size(_0)),
			},
			Shape::RelativeOid => Body {
				ser: quote!($a::write_relative_oid(output, _0); Ok(())),
				de: quote!(Ok($a::relative_oid(input, constructed)?)),
				size: quote!($a::relative_oid_size(_0)),
			},
			Shape::UtcTime => Body {
				ser: quote!(Ok($r::write_utc_time(output, _0)?)),
				de: quote!(Ok($r::utc_time(input, constructed)?)),
				size: quote!($a::utc_time_size(_0)),
			},
			Shape::GeneralizedTime => Body {
				ser: quote!(Ok($r::write_generalized_time(output, _0)?)),
				de: quote!(Ok($r::generalized_time(input, constructed)?)),
				size: quote!($a::generalized_time_size(_0)),
			},
			Shape::Text(k) => {
				let kind = &quote!($a::Kind::$(kind_name(k)));
				Body {
					ser: quote!(Ok($a::write_string(output, _0, $kind)?)),
					de: quote!(Ok($r::string(input, constructed, $kind)?)),
					size: quote!($a::string_size(_0, $kind)),
				}
			}
			Shape::Any => unreachable!("handled above"),
		};
		Ok(tlv_functions(ctx, rules_of, own, body))
	}
}

impl<C: Asn1Codec> Encoder<C> for Primitive {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let der = C::RULES.der();
		let name = cx.name(v.id);
		let shape = self.shape(v.native)?;
		if let Shape::Any = shape {
			let b = bytes_of(v.c)?;
			let w = written(|o| asn1::write_any_with(o, b, der))
				.with_context(|| format!("{name} holds one whole ASN.1 element"))?;
			out.extend(w);
			return Ok(());
		}
		let own = own(cx.types(), v.id)?.context("a primitive has a tag")?;
		let content = match shape {
			Shape::Boolean => match v.c {
				Construction::Literal(Value::Bool(b)) => vec![if *b { 0xff } else { 0 }],
				c => bail!("{name} is a bool, got {c:?}"),
			},
			Shape::Integer(_) => {
				let e = Expr::Construct(v.id, v.c.clone());
				let n = int_of(&e).ok_or_else(|| anyhow!("{} is not a number", describe(&e)))?;
				written(|o| {
					asn1::write_integer(o, n);
					Ok(())
				})?
			}
			Shape::BigInteger => {
				let b = bytes_of(v.c)?;
				written(|o| asn1::write_big_integer(o, b))
					.with_context(|| format!("{name} is a minimal big endian two's complement"))?
			}
			Shape::Null => vec![],
			Shape::BitString => match v.c {
				Construction::Literal(val) if let Some(bits) = val.bits() => written(|o| {
					asn1::write_bit_string(o, &bits);
					Ok(())
				})?,
				c => bail!("{name} is a bit string, got {c:?}"),
			},
			Shape::Octets => bytes_of(v.c)?.to_vec(),
			Shape::Oid => {
				let arcs = arcs_of(v.c)?;
				let oid = asn1::Oid::new(arcs.clone())
					.map_err(|_| anyhow!("{arcs:?} is not an object identifier"))?;
				written(|o| {
					asn1::write_oid(o, &oid);
					Ok(())
				})?
			}
			Shape::RelativeOid => {
				let arcs = arcs_of(v.c)?;
				let oid = asn1::RelativeOid::new(arcs.clone())
					.map_err(|_| anyhow!("{arcs:?} is not a relative object identifier"))?;
				written(|o| {
					asn1::write_relative_oid(o, &oid);
					Ok(())
				})?
			}
			Shape::UtcTime => {
				let s = string_of(v.c)?;
				let t = parsed::<asn1::UtcTime>(s, &name)?;
				written(|o| asn1::write_utc_time_with(o, &t, der))
					.with_context(|| format!("{s:?} is not a valid {name}"))?
			}
			Shape::GeneralizedTime => {
				let s = string_of(v.c)?;
				let t = parsed::<asn1::GeneralizedTime>(s, &name)?;
				written(|o| asn1::write_generalized_time_with(o, &t, der))
					.with_context(|| format!("{s:?} is not a valid {name}"))?
			}
			Shape::Text(k) => {
				let s = string_of(v.c)?;
				written(|o| asn1::write_string(o, s, k))
					.with_context(|| format!("{s:?} is not a valid {name}"))?
			}
			Shape::Any => unreachable!("handled above"),
		};
		put(out, own, &content);
		Ok(())
	}

	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction> {
		let der = C::RULES.der();
		let name = cx.name(t.id);
		let shape = self.shape(t.native)?;
		if let Shape::Any = shape {
			let at = input.position();
			let el = element(input, der)?;
			let raw = rt(at, asn1::any_with(&Rt::new(el.raw), der))?;
			return Ok(Construction::Literal(Value::Bytes(raw)));
		}
		let own = own(cx.types(), t.id)?.context("a primitive has a tag")?;
		let el = expect(input, own, der, &name)?;
		let value = match shape {
			Shape::Boolean => Value::Bool(el.read(|i, c| asn1::boolean_with(i, c, der))?),
			Shape::Integer(s) => {
				let n = el.read(asn1::integer)?;
				if wrap(n, s) != n {
					return Err(cx
						.elab
						.throw_runtime("IntegerOverflow")
						.context(format!("{n} doesn't fit {name} ({s:?})")));
				}
				Value::Signed(n)
			}
			Shape::BigInteger => Value::Bytes(el.read(asn1::big_integer)?),
			Shape::Null => {
				el.read(asn1::null)?;
				return Ok(Construction::Record(vec![]));
			}
			Shape::BitString => Value::Bits(el.read(|i, c| asn1::bit_string_with(i, c, der))?),
			Shape::Octets => Value::Bytes(el.read(|i, c| asn1::octets_with(i, c, der))?),
			Shape::Oid => return Ok(arc_list(el.read(asn1::oid)?.arcs())),
			Shape::RelativeOid => return Ok(arc_list(el.read(asn1::relative_oid)?.arcs())),
			Shape::UtcTime => {
				Value::String(el.read(|i, c| asn1::utc_time_with(i, c, der))?.to_string())
			}
			Shape::GeneralizedTime => Value::String(
				el.read(|i, c| asn1::generalized_time_with(i, c, der))?
					.to_string(),
			),
			Shape::Text(k) => Value::String(el.read(|i, c| asn1::string_with(i, c, k, der))?),
			Shape::Any => unreachable!("handled above"),
		};
		Ok(Construction::Literal(value))
	}
}
