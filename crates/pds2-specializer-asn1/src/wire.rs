use std::sync::Arc;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds_bytes_runtime::asn1::{self, Tag};
use pds_bytes_runtime::{Input as Rt, Output};
use pds2_core::codec::{BytesInput, ExternCodecOp, IrExpr, IrVal, Op, WireIo};
use pds2_core::hir::TypeId;
use pds2_core::mir::{ConstVal, Construction, Expr, Value};
use pds2_core::specializer::eval::{int_of, wrap};
use pds2_core::specializer::expr::{Elaborator, describe};
use pds2_core::specializer::reflect::{bytes_of, string_of};

use crate::Rules;
use crate::code::{asn1, rules, tag_list, tag_pattern};
use crate::primitive::{Shape, arc_list, arcs_of, parsed};
use crate::tags::{Own, Tags, show};

pub fn rt<T>(at: usize, r: pds_bytes_runtime::Result<T>) -> Result<T> {
	r.map_err(|e| {
		let text = format!("byte {at}: {e}");
		anyhow::Error::new(e).context(text)
	})
}

pub fn written(f: impl FnOnce(&mut Output) -> pds_bytes_runtime::Result<()>) -> Result<Vec<u8>> {
	asn1::encoded(f).map_err(anyhow::Error::new)
}

pub fn put(out: &mut Vec<u8>, own: Own, content: &[u8]) {
	let mut header = Output::new();
	asn1::write_header(
		&mut header,
		&asn1::identifier(own.tag, own.constructed),
		content.len(),
	);
	out.extend(header.into_inner());
	out.extend_from_slice(content);
}

pub fn tag_ord(tag: Tag) -> i128 {
	((tag.class as i128) << 32) | i128::from(tag.number)
}

#[derive(Debug)]
pub enum Asn1Op {
	PutTlv {
		own: Own,
	},
	ExpectTlv {
		own: Own,
		der: bool,
		constructed: Option<bool>,
		name: String,
	},
	ReadElement {
		der: bool,
	},
	PeekArm {
		arms: Vec<Tags>,
		name: String,
	},
	StartsWith {
		tags: Tags,
	},
	WriteSet {
		der: bool,
		set_of: bool,
	},
	RetagEncode {
		own: Own,
	},
	RetagDecode {
		own: Own,
		inner_own: Own,
		der: bool,
		name: String,
	},
	EncodeInt,
	DecodeInt,
	EncodePrim {
		shape: Shape,
		der: bool,
		name: String,
	},
	DecodePrim {
		shape: Shape,
		der: bool,
		name: String,
		ty: TypeId,
	},
	CheckDone {
		name: String,
	},
}

fn rules_of(der: bool) -> Rules {
	match der {
		true => Rules::Der,
		false => Rules::Ber,
	}
}

pub fn extern_op(op: Asn1Op, args: Vec<IrExpr>) -> Op {
	Op::Extern {
		op: Arc::new(op),
		args,
	}
}

fn read_element_bytes<'b>(input: &mut BytesInput<'b>, der: bool) -> Result<(Tag, bool, &'b [u8], &'b [u8], usize)> {
	let at = input.position();
	let raw = rt(at, asn1::raw_with(&Rt::new(input.peek()), der))?;
	let whole = Rt::new(raw);
	let (tag, constructed) = rt(at, asn1::read_identifier(&whole))?;
	whole.rewind(0);
	let (_, content) = rt(at, asn1::tlv_with(&whole, tag, der))?;
	let content = content.rest();
	let content_at = at + (content.as_ptr() as usize - raw.as_ptr() as usize);
	input.take(raw.len())?;
	Ok((tag, constructed, raw, content, content_at))
}

fn read_content<T>(
	content: &[u8],
	constructed: bool,
	f: impl FnOnce(&Rt<'_>, bool) -> pds_bytes_runtime::Result<T>,
) -> Result<T> {
	let input = Rt::new(content);
	let v = rt(0, f(&input, constructed))?;
	rt(0, asn1::done(&input))?;
	Ok(v)
}

impl ExternCodecOp for Asn1Op {
	fn name(&self) -> &'static str {
		match self {
			Self::PutTlv { .. } => "asn1.put_tlv",
			Self::ExpectTlv { .. } => "asn1.expect_tlv",
			Self::ReadElement { .. } => "asn1.read_element",
			Self::PeekArm { .. } => "asn1.peek_arm",
			Self::StartsWith { .. } => "asn1.starts_with",
			Self::WriteSet { .. } => "asn1.write_set",
			Self::RetagEncode { .. } => "asn1.retag_encode",
			Self::RetagDecode { .. } => "asn1.retag_decode",
			Self::EncodeInt => "asn1.encode_int",
			Self::DecodeInt => "asn1.decode_int",
			Self::EncodePrim { .. } => "asn1.encode_prim",
			Self::DecodePrim { .. } => "asn1.decode_prim",
			Self::CheckDone { .. } => "asn1.check_done",
		}
	}

	fn emit_rust(&self, io: &str, args: &[rust::Tokens]) -> Result<rust::Tokens> {
		let a = &asn1();
		Ok(match self {
			Self::StartsWith { tags: Tags::Any } => quote!($io.remaining() > 0),
			Self::StartsWith { tags: Tags::Of(of) } => quote!($a::peek_in($io, $(tag_list(of)))?),
			Self::WriteSet { der, set_of } => {
				let write = match set_of {
					true => "write_set_of",
					false => "write_set",
				};
				quote!($(rules(rules_of(*der)))::$write($io, $(&args[0])))
			}
			op => bail!("{} is not a part of the content of an element", op.name()),
		})
	}

	fn rust_arms(&self, io: &str) -> Option<(rust::Tokens, Vec<rust::Tokens>)> {
		let Self::PeekArm { arms, .. } = self else {
			return None;
		};
		let patterns = (arms.iter())
			.map(|tags| match tags {
				Tags::Any => quote!(_),
				Tags::Of(of) => tag_pattern(of),
			})
			.collect();
		Some((quote!($(asn1())::tag($io)?), patterns))
	}

	fn eval(&self, elab: &Elaborator, io: &mut WireIo<'_, '_>, args: &[IrVal]) -> Result<IrVal> {
		match self {
			Self::PutTlv { own } => {
				let content = args[0].as_bytes()?;
				let WireIo::BytesEncode(out) = io else {
					bail!("asn1.put_tlv requires bytes encode output");
				};
				put(out, *own, &content);
				Ok(IrVal::Unit)
			}
			Self::ExpectTlv {
				own,
				der,
				constructed: want_constructed,
				name,
			} => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.expect_tlv requires bytes decode input");
				};
				let at = input.position();
				let (tag, constructed, raw, content, _) = read_element_bytes(input, *der)?;
				ensure!(
					tag == own.tag,
					"byte {at}: {name} starts with {}, got {}",
					show(own.tag),
					show(tag)
				);
				if let Some(true) = want_constructed {
					ensure!(
						constructed,
						"{name} is constructed, but is encoded primitive"
					);
				}
				Ok(IrVal::Tuple(vec![
					IrVal::Bytes(content.to_vec()),
					IrVal::Bytes(raw.to_vec()),
					IrVal::Bool(constructed),
				]))
			}
			Self::ReadElement { der } => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.read_element requires bytes decode input");
				};
				let (_, constructed, raw, content, _) = read_element_bytes(input, *der)?;
				Ok(IrVal::Tuple(vec![
					IrVal::Bytes(content.to_vec()),
					IrVal::Bytes(raw.to_vec()),
					IrVal::Bool(constructed),
				]))
			}
			Self::PeekArm { arms, name } => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.peek_arm requires bytes decode input");
				};
				let at = input.position();
				let tag = rt(at, asn1::peek(&Rt::new(input.peek())))?
					.ok_or_else(|| anyhow!("byte {at}: the input ends before {name}"))?;
				let idx = arms
					.iter()
					.position(|tags| {
						matches!(tags, Tags::Any)
							|| matches!(tags, Tags::Of(of) if of.contains(&tag))
					})
					.ok_or_else(|| {
						anyhow!("byte {at}: {name} has no variant/member tagged {}", show(tag))
					})?;
				Ok(IrVal::Tuple(vec![
					IrVal::Int(i128::try_from(idx)?),
					IrVal::Int(tag_ord(tag)),
				]))
			}
			Self::StartsWith { tags } => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.starts_with requires bytes decode input");
				};
				let found = rt(input.position(), asn1::peek(&Rt::new(input.peek())))?;
				Ok(IrVal::Bool(match (found, tags) {
					(None, _) => false,
					(Some(_), Tags::Any) => true,
					(Some(t), Tags::Of(of)) => of.contains(&t),
				}))
			}
			Self::WriteSet { der, set_of } => {
				let parts: Vec<Vec<u8>> = args[0]
					.as_list()?
					.into_iter()
					.map(|v| v.as_bytes())
					.collect::<Result<_>>()?;
				let content = written(|o| {
					if *set_of {
						asn1::write_set_of_with(o, parts, *der);
					} else {
						asn1::write_set_with(o, parts, *der);
					}
					Ok(())
				})?;
				Ok(IrVal::Bytes(content))
			}
			Self::RetagEncode { own } => {
				let inner = args[0].as_bytes()?;
				let WireIo::BytesEncode(out) = io else {
					bail!("asn1.retag_encode requires bytes encode output");
				};
				let header = Rt::new(&inner);
				let (_, constructed) = rt(0, asn1::read_identifier(&header))?;
				out.extend(asn1::identifier(own.tag, constructed));
				out.extend_from_slice(&inner[header.offset()..]);
				Ok(IrVal::Unit)
			}
			Self::RetagDecode {
				own,
				inner_own,
				der,
				name,
			} => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.retag_decode requires bytes decode input");
				};
				let at = input.position();
				let (tag, constructed, raw, _, _) = read_element_bytes(input, *der)?;
				ensure!(
					tag == own.tag,
					"byte {at}: {name} starts with {}, got {}",
					show(own.tag),
					show(tag)
				);
				let header = Rt::new(raw);
				rt(at, asn1::read_identifier(&header))?;
				let mut retagged = asn1::identifier(inner_own.tag, constructed);
				retagged.extend_from_slice(&raw[header.offset()..]);
				Ok(IrVal::Bytes(retagged))
			}
			Self::EncodeInt => {
				let n = args[0].as_int()?;
				let content = written(|o| {
					asn1::write_integer(o, n);
					Ok(())
				})?;
				Ok(IrVal::Bytes(content))
			}
			Self::DecodeInt => {
				let content = args[0].as_bytes()?;
				let constructed = args[1].as_bool()?;
				let n = read_content(&content, constructed, asn1::integer)?;
				Ok(IrVal::Int(n))
			}
			Self::EncodePrim { shape, der, name } => {
				let expr = args[0].clone().into_pds()?;
				let Expr::Construct(_, c) = &expr else {
					bail!("{name} is not a constructed value");
				};
				let content = match shape {
					Shape::Any => {
						let b = bytes_of(c)?;
						written(|o| asn1::write_any_with(o, b, *der))
							.with_context(|| format!("{name} holds one whole ASN.1 element"))?
					}
					Shape::Boolean => match c {
						Construction::Literal(Value::Bool(b)) => {
							vec![if *b { 0xff } else { 0 }]
						}
						c => bail!("{name} is a bool, got {c:?}"),
					},
					Shape::Integer(_) => {
						let n = int_of(&expr)
							.ok_or_else(|| anyhow!("{} is not a number", describe(&expr)))?;
						written(|o| {
							asn1::write_integer(o, n);
							Ok(())
						})?
					}
					Shape::BigInteger => {
						let b = bytes_of(c)?;
						written(|o| asn1::write_big_integer(o, b)).with_context(|| {
							format!("{name} is a minimal big endian two's complement")
						})?
					}
					Shape::Null => vec![],
					Shape::BitString => match c {
						Construction::Literal(val) if let Some(bits) = val.bits() => written(|o| {
							asn1::write_bit_string(o, &bits);
							Ok(())
						})?,
						c => bail!("{name} is a bit string, got {c:?}"),
					},
					Shape::Octets => bytes_of(c)?.to_vec(),
					Shape::Oid => {
						let arcs = arcs_of(c)?;
						let oid = asn1::Oid::new(arcs.clone())
							.map_err(|_| anyhow!("{arcs:?} is not an object identifier"))?;
						written(|o| {
							asn1::write_oid(o, &oid);
							Ok(())
						})?
					}
					Shape::RelativeOid => {
						let arcs = arcs_of(c)?;
						let oid = asn1::RelativeOid::new(arcs.clone())
							.map_err(|_| anyhow!("{arcs:?} is not a relative object identifier"))?;
						written(|o| {
							asn1::write_relative_oid(o, &oid);
							Ok(())
						})?
					}
					Shape::UtcTime => {
						let s = string_of(c)?;
						let t = parsed::<asn1::UtcTime>(s, name)?;
						written(|o| asn1::write_utc_time_with(o, &t, *der))
							.with_context(|| format!("{s:?} is not a valid {name}"))?
					}
					Shape::GeneralizedTime => {
						let s = string_of(c)?;
						let t = parsed::<asn1::GeneralizedTime>(s, name)?;
						written(|o| asn1::write_generalized_time_with(o, &t, *der))
							.with_context(|| format!("{s:?} is not a valid {name}"))?
					}
					Shape::Text(k) => {
						let s = string_of(c)?;
						written(|o| asn1::write_string(o, s, *k))
							.with_context(|| format!("{s:?} is not a valid {name}"))?
					}
				};
				Ok(IrVal::Bytes(content))
			}
			Self::DecodePrim {
				shape,
				der,
				name,
				ty,
			} => {
				let content = args[0].as_bytes()?;
				let constructed = args[1].as_bool()?;
				let c = match shape {
					Shape::Any => {
						let raw = rt(0, asn1::any_with(&Rt::new(&content), *der))?;
						Construction::Literal(Value::Bytes(raw))
					}
					Shape::Boolean => Construction::Literal(Value::Bool(read_content(
						&content,
						constructed,
						|i, c| asn1::boolean_with(i, c, *der),
					)?)),
					Shape::Integer(s) => {
						let n = read_content(&content, constructed, asn1::integer)?;
						if wrap(n, *s) != n {
							return Err(elab
								.throw_runtime("IntegerOverflow")
								.context(format!("{n} doesn't fit {name} ({s:?})")));
						}
						Construction::Literal(Value::Signed(n))
					}
					Shape::BigInteger => Construction::Literal(Value::Bytes(read_content(
						&content,
						constructed,
						asn1::big_integer,
					)?)),
					Shape::Null => {
						read_content(&content, constructed, asn1::null)?;
						Construction::Record(vec![])
					}
					Shape::BitString => Construction::Literal(Value::Bits(read_content(
						&content,
						constructed,
						|i, c| asn1::bit_string_with(i, c, *der),
					)?)),
					Shape::Octets => Construction::Literal(Value::Bytes(read_content(
						&content,
						constructed,
						|i, c| asn1::octets_with(i, c, *der),
					)?)),
					Shape::Oid => arc_list(read_content(&content, constructed, asn1::oid)?.arcs()),
					Shape::RelativeOid => {
						arc_list(read_content(&content, constructed, asn1::relative_oid)?.arcs())
					}
					Shape::UtcTime => Construction::Literal(Value::String(
						read_content(&content, constructed, |i, c| {
							asn1::utc_time_with(i, c, *der)
						})?
						.to_string(),
					)),
					Shape::GeneralizedTime => Construction::Literal(Value::String(
						read_content(&content, constructed, |i, c| {
							asn1::generalized_time_with(i, c, *der)
						})?
						.to_string(),
					)),
					Shape::Text(k) => Construction::Literal(Value::String(read_content(
						&content,
						constructed,
						|i, c| asn1::string_with(i, c, *k, *der),
					)?)),
				};
				Ok(IrVal::Pds(ConstVal::from_expr(&Expr::Construct(*ty, c))?))
			}
			Self::CheckDone { name } => {
				let WireIo::BytesDecode(input) = io else {
					bail!("asn1.check_done requires bytes decode input");
				};
				if input.remaining() != 0 {
					let trailing = pds_bytes_runtime::Error::from(
						pds_bytes_runtime::TrailingData {
							remaining: input.remaining() as u64,
						},
					);
					return Err(anyhow::Error::new(trailing).context(format!(
						"byte {}: {} bytes are left in {name}",
						input.position(),
						input.remaining()
					)));
				}
				Ok(IrVal::Unit)
			}
		}
	}
}
