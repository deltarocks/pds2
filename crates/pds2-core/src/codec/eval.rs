use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds_bits_runtime::{BitVec, Input as BitsInput, Output as BitsOutput, csn1};

use crate::ast::{BinOp, Ident};
use crate::generator::common::scalar_of;
use crate::hir::TypeId;
use crate::mir::{self, ConstKind, ConstVal, Expr, Value};
use crate::specializer::eval::{bits_of, width, wrap};
use crate::specializer::expr::Elaborator;
use crate::specializer::{Scalar, Wire};

use super::CodecLowering;
use super::analysis::block_min_decode_size;
use super::builder::LoweringCx;
use super::ir::*;

pub struct BytesInput<'b> {
	bytes: &'b [u8],
	pos: usize,
	base: usize,
}

impl<'b> BytesInput<'b> {
	pub fn new(bytes: &'b [u8]) -> Self {
		Self::at(bytes, 0)
	}
	pub fn at(bytes: &'b [u8], base: usize) -> Self {
		Self {
			bytes,
			pos: 0,
			base,
		}
	}
	pub fn offset(&self) -> usize {
		self.pos
	}
	pub fn position(&self) -> usize {
		self.base + self.pos
	}
	pub fn rewind(&mut self, at: usize) {
		self.pos = at;
	}
	pub fn remaining(&self) -> usize {
		self.bytes.len() - self.pos
	}
	pub fn peek(&self) -> &'b [u8] {
		&self.bytes[self.pos..]
	}
	pub fn take(&mut self, n: usize) -> Result<&'b [u8]> {
		if n > self.remaining() {
			let short = pds_bytes_runtime::Error::from(pds_bytes_runtime::NotEnoughData {});
			return Err(anyhow::Error::new(short).context(format!(
				"byte {}: {n} bytes needed, {} left",
				self.position(),
				self.remaining()
			)));
		}
		let out = &self.bytes[self.pos..self.pos + n];
		self.pos += n;
		Ok(out)
	}
	pub fn byte(&mut self) -> Result<u8> {
		Ok(self.take(1)?[0])
	}
	pub fn rest(&mut self) -> &'b [u8] {
		let out = self.peek();
		self.pos = self.bytes.len();
		out
	}
	pub fn sub(&mut self, n: usize) -> Result<BytesInput<'b>> {
		let base = self.position();
		Ok(BytesInput::at(self.take(n)?, base))
	}
	pub fn varint(&mut self) -> Result<u64> {
		let start = self.position();
		let mut out = 0u64;
		for i in 0..10 {
			let b = self.byte()?;
			let bits = u64::from(b & 0x7f);
			ensure!(i < 9 || bits <= 1, "byte {start}: varint overflows 64 bits");
			out |= bits << (7 * i);
			if b & 0x80 == 0 {
				return Ok(out);
			}
		}
		bail!("byte {start}: varint is longer than 10 bytes")
	}
}

pub fn write_varint(out: &mut Vec<u8>, mut v: u64) {
	while v >= 0x80 {
		out.push((v as u8) | 0x80);
		v >>= 7;
	}
	out.push(v as u8);
}

#[derive(Debug, Clone)]
pub enum IrVal {
	Pds(ConstVal),
	Int(i128),
	Float(f64),
	Bool(bool),
	Bytes(Vec<u8>),
	Bits(BitVec),
	String(String),
	List(Vec<IrVal>),
	Option(Option<Box<IrVal>>),
	Tuple(Vec<IrVal>),
	Unit,
}

impl IrVal {
	pub fn as_int(&self) -> Result<i128> {
		match self {
			Self::Int(n) => Ok(*n),
			Self::Bool(b) => Ok(*b as i128),
			Self::Pds(c) => c
				.unwrap_transparent()
				.as_int()
				.ok_or_else(|| anyhow!("{} is not an integer", c.describe())),
			other => bail!("{other:?} is not an integer"),
		}
	}
	pub fn as_usize(&self) -> Result<usize> {
		let n = self.as_int()?;
		usize::try_from(n).map_err(|_| anyhow!("count {n} is negative or out of range"))
	}
	pub fn as_float(&self) -> Result<f64> {
		match self {
			Self::Float(f) => Ok(*f),
			Self::Int(n) => Ok(*n as f64),
			Self::Pds(c) => c
				.unwrap_transparent()
				.as_float()
				.ok_or_else(|| anyhow!("{} is not a number", c.describe())),
			other => bail!("{other:?} is not a float"),
		}
	}
	pub fn as_bool(&self) -> Result<bool> {
		match self {
			Self::Bool(b) => Ok(*b),
			Self::Pds(c) => {
				let u = c.unwrap_transparent();
				if let Some(b) = u.as_bool() {
					Ok(b)
				} else if let Some(n) = u.as_int() {
					Ok(n != 0)
				} else {
					bail!("{} is not a bool", c.describe())
				}
			}
			other => bail!("{other:?} is not a bool"),
		}
	}
	pub fn as_bytes(&self) -> Result<Vec<u8>> {
		match self {
			Self::Bytes(b) => Ok(b.clone()),
			Self::String(s) => Ok(s.as_bytes().to_vec()),
			Self::Pds(c) => c
				.unwrap_transparent()
				.as_bytes()
				.ok_or_else(|| anyhow!("{} is not bytes", c.describe())),
			other => bail!("{other:?} is not bytes"),
		}
	}
	pub fn as_bits(&self) -> Result<BitVec> {
		match self {
			Self::Bits(b) => Ok(b.clone()),
			Self::Bytes(b) => Ok(BitVec::from_bytes(b.clone())),
			Self::Pds(c) => c
				.unwrap_transparent()
				.as_bits()
				.ok_or_else(|| anyhow!("{} is not bits", c.describe())),
			other => bail!("{other:?} is not bits"),
		}
	}
	pub fn as_string(&self) -> Result<String> {
		match self {
			Self::String(s) => Ok(s.clone()),
			Self::Pds(c) => c
				.unwrap_transparent()
				.as_string()
				.map(str::to_owned)
				.ok_or_else(|| anyhow!("{} is not a string", c.describe())),
			other => bail!("{other:?} is not a string"),
		}
	}
	pub fn as_list(&self) -> Result<Vec<IrVal>> {
		match self {
			Self::List(items) => Ok(items.clone()),
			Self::Pds(ConstVal {
				kind: ConstKind::List(items),
				..
			}) => Ok(items.iter().cloned().map(IrVal::Pds).collect()),
			other => bail!("{other:?} is not a list"),
		}
	}
	pub fn into_const_val(self) -> Result<ConstVal> {
		match self {
			Self::Pds(c) => Ok(c),
			Self::Int(n) => Ok(ConstVal::literal(Value::Signed(n))),
			Self::Float(f) => Ok(ConstVal::literal(Value::Float(f))),
			Self::Bool(b) => Ok(ConstVal::literal(Value::Bool(b))),
			Self::Bytes(b) => Ok(ConstVal::literal(Value::Bytes(b))),
			Self::Bits(b) => Ok(ConstVal::literal(Value::Bits(b))),
			Self::String(s) => Ok(ConstVal::literal(Value::String(s))),
			Self::List(items) | Self::Tuple(items) => Ok(ConstVal::untyped(ConstKind::List(
				items
					.into_iter()
					.map(IrVal::into_const_val)
					.collect::<Result<_>>()?,
			))),
			other => bail!("{other:?} is not a PDS value"),
		}
	}
	pub fn into_pds(self) -> Result<Expr> {
		Ok(self.into_const_val()?.into_expr())
	}
	pub fn into_mir_value(self) -> Result<Value> {
		match self {
			Self::Int(n) => Ok(Value::Signed(n)),
			Self::Float(f) => Ok(Value::Float(f)),
			Self::Bool(b) => Ok(Value::Bool(b)),
			Self::Bytes(b) => Ok(Value::Bytes(b)),
			Self::Bits(b) => Ok(Value::Bits(b)),
			Self::String(s) => Ok(Value::String(s)),
			Self::Pds(ConstVal {
				kind: ConstKind::Literal(v),
				..
			}) => Ok(v),
			other => bail!("{other:?} is not a scalar value"),
		}
	}
}

pub fn val_eq(a: &IrVal, b: &IrVal) -> bool {
	match (a, b) {
		(IrVal::Pds(x), IrVal::Pds(y)) => x.val_eq(y),
		(IrVal::Pds(x), IrVal::Int(y)) | (IrVal::Int(y), IrVal::Pds(x)) => x.as_int() == Some(*y),
		(IrVal::Pds(x), IrVal::Bool(y)) | (IrVal::Bool(y), IrVal::Pds(x)) => {
			x.as_bool() == Some(*y)
		}
		(IrVal::Int(x), IrVal::Int(y)) => x == y,
		(IrVal::Float(x), IrVal::Float(y)) => x == y,
		(IrVal::Bool(x), IrVal::Bool(y)) => x == y,
		(IrVal::Bytes(x), IrVal::Bytes(y)) => x == y,
		(IrVal::Bits(x), IrVal::Bits(y)) => x == y,
		(IrVal::String(x), IrVal::String(y)) => x == y,
		(IrVal::List(x), IrVal::List(y)) => {
			x.len() == y.len() && x.iter().zip(y).all(|(a, b)| val_eq(a, b))
		}
		(IrVal::Option(x), IrVal::Option(y)) => match (x, y) {
			(Some(a), Some(b)) => val_eq(a, b),
			(None, None) => true,
			_ => false,
		},
		(IrVal::Tuple(x), IrVal::Tuple(y)) => {
			x.len() == y.len() && x.iter().zip(y).all(|(a, b)| val_eq(a, b))
		}
		(IrVal::Unit, IrVal::Unit) => true,
		_ => false,
	}
}

pub enum WireIo<'a, 'b> {
	BytesEncode(&'a mut Vec<u8>),
	BytesDecode(&'a mut BytesInput<'b>),
	BitsEncode(&'a mut BitsOutput),
	BitsDecode(&'a BitsInput<'b>),
}

impl WireIo<'_, '_> {
	pub fn wire(&self) -> Wire {
		match self {
			Self::BytesEncode(_) | Self::BytesDecode(_) => Wire::Bytes,
			Self::BitsEncode(_) | Self::BitsDecode(_) => Wire::Bits,
		}
	}
}

enum Flow {
	Return(IrVal),
	Break(IrVal),
	Continue,
}

struct Env<'a> {
	self_val: Option<IrVal>,
	params: BTreeMap<Ident, IrVal>,
	locals: BTreeMap<VarId, IrVal>,
	rt: &'a CodecRuntime<'a>,
}

impl<'a> Env<'a> {
	fn new(
		rt: &'a CodecRuntime<'a>,
		self_val: Option<IrVal>,
		params: BTreeMap<Ident, IrVal>,
	) -> Self {
		Self {
			self_val,
			params,
			locals: BTreeMap::new(),
			rt,
		}
	}

	fn eval_expr(&mut self, expr: &IrExpr) -> Result<IrVal> {
		Ok(match expr {
			IrExpr::Var(v) => self
				.locals
				.get(v)
				.cloned()
				.ok_or_else(|| anyhow!("unbound IR variable {v:?}"))?,
			IrExpr::Param(name) => self
				.params
				.get(name)
				.cloned()
				.ok_or_else(|| anyhow!("argument {name:?} is not bound"))?,
			IrExpr::SelfVal => self
				.self_val
				.clone()
				.ok_or_else(|| anyhow!("self value is not bound"))?,
			IrExpr::Const(c) => match c {
				IrConst::Int(n) => IrVal::Int(*n),
				IrConst::Float(f) => IrVal::Float(*f),
				IrConst::Bool(b) => IrVal::Bool(*b),
				IrConst::Bytes(b) => IrVal::Bytes(b.clone()),
				IrConst::Bits(b) => IrVal::Bits(b.clone()),
				IrConst::String(s) => IrVal::String(s.clone()),
				IrConst::Discriminant(n) => {
					IrVal::Pds(ConstVal::literal(Value::UnionDescriminator(n.clone())))
				}
				IrConst::None(_) => IrVal::Option(None),
				IrConst::EmptyList(_) => IrVal::List(Vec::new()),
				IrConst::Unit => IrVal::Unit,
				IrConst::Pds(c) => IrVal::Pds(c.clone()),
			},
			IrExpr::Construct { ty, kind } => {
				let c = match kind {
					ConstructKind::Literal(e) => {
						let v = self.eval_expr(e)?.into_mir_value()?;
						return Ok(IrVal::Pds(ConstVal::typed_literal(*ty, v)));
					}
					ConstructKind::Wrap(e) => {
						ConstKind::Wrap(Box::new(self.eval_expr(e)?.into_const_val()?))
					}
					ConstructKind::Record(fields) => ConstKind::Record(
						fields
							.iter()
							.map(|(n, e)| Ok((n.clone(), self.eval_expr(e)?.into_const_val()?)))
							.collect::<Result<_>>()?,
					),
					ConstructKind::SparseRecord(fields) => {
						let mut out = Vec::new();
						for (n, e) in fields {
							match self.eval_expr(e)? {
								IrVal::Option(Some(v)) => {
									out.push((n.clone(), v.into_const_val()?))
								}
								IrVal::Option(None) => {}
								other => {
									bail!(
										"sparse record field {n:?} expected Option, got {other:?}"
									)
								}
							}
						}
						ConstKind::Record(out)
					}
					ConstructKind::Variant(name, args) => ConstKind::Variant(
						name.clone(),
						args.iter()
							.map(|e| self.eval_expr(e)?.into_const_val())
							.collect::<Result<_>>()?,
					),
					ConstructKind::List(items) => ConstKind::List(
						items
							.iter()
							.map(|e| self.eval_expr(e)?.into_const_val())
							.collect::<Result<_>>()?,
					),
					ConstructKind::ListExpr(list) => ConstKind::List(
						self.eval_expr(list)?
							.as_list()?
							.into_iter()
							.map(IrVal::into_const_val)
							.collect::<Result<_>>()?,
					),
				};
				IrVal::Pds(ConstVal::typed(*ty, c))
			}
			IrExpr::Number { ty, val } => {
				let n = self.eval_expr(val)?.as_int()?;
				let id = self.rt.elab.resolve(*ty);
				let nominal = self.rt.elab.types.nominal(*ty).unwrap_or(id);
				let value = match scalar_of(self.rt.elab.types, id) {
					Some(Scalar::Bool) => Value::Bool(n != 0),
					Some(s) => Value::Signed(wrap(n, s)),
					None => {
						return Ok(IrVal::Pds(ConstVal::from_expr(
							&self.rt.elab.number(*ty, n)?,
						)?));
					}
				};
				IrVal::Pds(ConstVal::typed_literal(nominal, value))
			}
			IrExpr::FloatVal { ty, val } => {
				let f = self.eval_expr(val)?.as_float()?;
				let id = self.rt.elab.resolve(*ty);
				let nominal = self.rt.elab.types.nominal(*ty).unwrap_or(id);
				IrVal::Pds(ConstVal::typed_literal(nominal, Value::Float(f)))
			}
			IrExpr::StringVal { ty, val } => {
				let s = self.eval_expr(val)?.as_string()?;
				let id = self.rt.elab.resolve(*ty);
				let nominal = self.rt.elab.types.nominal(*ty).unwrap_or(id);
				IrVal::Pds(ConstVal::typed_literal(nominal, Value::String(s)))
			}
			IrExpr::BytesVal { ty, val } => {
				let b = self.eval_expr(val)?.as_bytes()?;
				let id = self.rt.elab.resolve(*ty);
				let nominal = self.rt.elab.types.nominal(*ty).unwrap_or(id);
				IrVal::Pds(ConstVal::typed_literal(nominal, Value::Bytes(b)))
			}
			IrExpr::BoolVal { ty, val } => {
				let b = self.eval_expr(val)?.as_bool()?;
				let id = self.rt.elab.resolve(*ty);
				let nominal = self.rt.elab.types.nominal(*ty).unwrap_or(id);
				IrVal::Pds(ConstVal::typed_literal(nominal, Value::Bool(b)))
			}
			IrExpr::RecordField { base, field } => {
				let b = self.eval_expr(base)?.into_const_val()?;
				let ConstVal {
					ty: id,
					kind: ConstKind::Record(fields),
				} = b
				else {
					bail!("{} has no field {field:?}", b.describe());
				};
				fields
					.into_iter()
					.find(|(n, _)| n == field)
					.map(|(_, v)| IrVal::Pds(v))
					.ok_or_else(|| {
						let owner =
							id.map_or_else(|| "record".to_owned(), |id| self.rt.elab.name(id));
						anyhow!("{owner} has no field {field:?}")
					})?
			}
			IrExpr::OptRecordField { base, field } => {
				let b = self.eval_expr(base)?.into_const_val()?;
				let ConstKind::Record(fields) = b.kind else {
					bail!("{} is not a record", b.describe());
				};
				match fields.into_iter().find(|(n, _)| n == field) {
					Some((_, v)) => IrVal::Option(Some(Box::new(IrVal::Pds(v)))),
					None => IrVal::Option(None),
				}
			}
			IrExpr::Unwrap(e) => {
				let inner = self.eval_expr(e)?.into_const_val()?;
				match inner.kind {
					ConstKind::Wrap(v) => IrVal::Pds(*v),
					_ => bail!("expected wrapped value, got {}", inner.describe()),
				}
			}
			IrExpr::AsInt(e) => IrVal::Int(self.eval_expr(e)?.as_int()?),
			IrExpr::AsFloat(e) => IrVal::Float(self.eval_expr(e)?.as_float()?),
			IrExpr::AsBool(e) => IrVal::Bool(self.eval_expr(e)?.as_bool()?),
			IrExpr::AsBytes(e) => IrVal::Bytes(self.eval_expr(e)?.as_bytes()?),
			IrExpr::AsString(e) => IrVal::String(self.eval_expr(e)?.as_string()?),
			IrExpr::AsList(e) => IrVal::List(self.eval_expr(e)?.as_list()?),
			IrExpr::WrapScalar { val, scalar } => {
				let n = self.eval_expr(val)?.as_int()?;
				IrVal::Int(wrap(n, *scalar))
			}
			IrExpr::Coerce { val, ty } => {
				let v = self.eval_expr(val)?.into_pds()?;
				let val = ConstVal::from_expr(&self.rt.elab.typed(v, *ty)?)?;
				let types = self.rt.elab.types;
				let unwrapped = val.ty.is_some_and(|t| types.nominal(t).is_some());
				IrVal::Pds(match types.nominal(*ty) {
					Some(nominal) => val.with_ty(nominal),
					None if unwrapped => val.with_ty(self.rt.elab.resolve(*ty)),
					None => val,
				})
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let x = self.eval_expr(lhs)?.as_float()?;
				let y = self.eval_expr(rhs)?.as_float()?;
				let r = match op {
					BinOp::Add => x + y,
					BinOp::Sub => x - y,
					BinOp::Mul => x * y,
					BinOp::Div => x / y,
					BinOp::Rem => x % y,
					_ => bail!("{} is not float arithmetic", op.symbol()),
				};
				IrVal::Float(r)
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let x = self.eval_expr(lhs)?.as_float()?;
				let y = self.eval_expr(rhs)?.as_float()?;
				let r = match op {
					CmpOp::Eq => x == y,
					CmpOp::Ne => x != y,
					CmpOp::Lt => x < y,
					CmpOp::Le => x <= y,
					CmpOp::Gt => x > y,
					CmpOp::Ge => x >= y,
				};
				IrVal::Bool(r)
			}
			IrExpr::FloatToInt(e) => IrVal::Int(self.eval_expr(e)?.as_float()?.trunc() as i128),
			IrExpr::IntToFloat(e) => IrVal::Float(self.eval_expr(e)?.as_int()? as f64),
			IrExpr::IntBin { op, lhs, rhs } => {
				let x = self.eval_expr(lhs)?.as_int()?;
				let y = self.eval_expr(rhs)?.as_int()?;
				let r = match op {
					IntBinOp::Add => x
						.checked_add(y)
						.ok_or_else(|| anyhow!("{x} + {y} overflows"))?,
					IntBinOp::Sub => x
						.checked_sub(y)
						.ok_or_else(|| anyhow!("{x} - {y} overflows"))?,
					IntBinOp::Mul => x
						.checked_mul(y)
						.ok_or_else(|| anyhow!("{x} * {y} overflows"))?,
					IntBinOp::Div => x
						.checked_div(y)
						.ok_or_else(|| anyhow!("{x} / {y} overflows"))?,
					IntBinOp::Rem => x
						.checked_rem(y)
						.ok_or_else(|| anyhow!("{x} % {y} overflows"))?,
					IntBinOp::NextMultipleOf => {
						let (xu, yu) = (usize::try_from(x)?, usize::try_from(y)?);
						i128::try_from(xu.next_multiple_of(yu))?
					}
					IntBinOp::DivCeil => {
						let (xu, yu) = (usize::try_from(x)?, usize::try_from(y)?);
						i128::try_from(xu.div_ceil(yu))?
					}
					IntBinOp::BitAnd => x & y,
					IntBinOp::BitOr => x | y,
					IntBinOp::BitXor => x ^ y,
					IntBinOp::Shl => x << (y as u32),
					IntBinOp::Shr => x >> (y as u32),
				};
				IrVal::Int(r)
			}
			IrExpr::IntNeg(e) => {
				let x = self.eval_expr(e)?.as_int()?;
				IrVal::Int(x.checked_neg().ok_or_else(|| anyhow!("-{x} overflows"))?)
			}
			IrExpr::SignExtend { val, bits } => {
				let raw = self.eval_expr(val)?.as_int()?;
				let n = if *bits > 0 && ((raw >> (*bits - 1)) & 1) == 1 {
					raw - (1i128 << *bits)
				} else {
					raw
				};
				IrVal::Int(n)
			}
			IrExpr::MaskBits { val, bits } => {
				let n = self.eval_expr(val)?.as_int()?;
				IrVal::Int(i128::from(bits_of(n, *bits)))
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let x = self.eval_expr(lhs)?.as_int()?;
				let y = self.eval_expr(rhs)?.as_int()?;
				IrVal::Bool(op.eval_ord(x.cmp(&y)))
			}
			IrExpr::Eq(a, b) => {
				let a = self.eval_expr(a)?;
				let b = self.eval_expr(b)?;
				IrVal::Bool(val_eq(&a, &b))
			}
			IrExpr::And(a, b) => {
				let x = self.eval_expr(a)?.as_bool()?;
				IrVal::Bool(if x {
					self.eval_expr(b)?.as_bool()?
				} else {
					false
				})
			}
			IrExpr::Or(a, b) => {
				let x = self.eval_expr(a)?.as_bool()?;
				IrVal::Bool(if x {
					true
				} else {
					self.eval_expr(b)?.as_bool()?
				})
			}
			IrExpr::Not(a) => IrVal::Bool(!self.eval_expr(a)?.as_bool()?),
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				if self.eval_expr(cond)?.as_bool()? {
					self.eval_expr(then_val)?
				} else {
					self.eval_expr(else_val)?
				}
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let val = self.eval_expr(scrutinee)?;
				for (pat, rhs) in arms {
					let mut bound = Vec::new();
					if self.match_pat(&val, pat, &mut bound)? {
						let saved: Vec<_> = bound
							.into_iter()
							.map(|(v, b)| (v, self.locals.insert(v, b)))
							.collect();
						let res = self.eval_expr(rhs);
						for (v, old) in saved {
							match old {
								Some(o) => {
									self.locals.insert(v, o);
								}
								None => {
									self.locals.remove(&v);
								}
							}
						}
						return res;
					}
				}
				bail!("no match arm matched {val:?}")
			}
			IrExpr::LetExpr { var, val, body, .. } => {
				let v = self.eval_expr(val)?;
				let old = self.locals.insert(*var, v);
				let res = self.eval_expr(body);
				match old {
					Some(o) => {
						self.locals.insert(*var, o);
					}
					None => {
						self.locals.remove(var);
					}
				}
				res?
			}
			IrExpr::Len(e) => {
				let len = match self.eval_expr(e)? {
					IrVal::List(l) => l.len(),
					IrVal::Bytes(b) => b.len(),
					IrVal::Bits(b) => b.len(),
					IrVal::String(s) => s.len(),
					IrVal::Pds(ConstVal {
						kind: ConstKind::List(l),
						..
					}) => l.len(),
					IrVal::Pds(ConstVal {
						kind: ConstKind::Literal(Value::Bytes(b)),
						..
					}) => b.len(),
					IrVal::Pds(ConstVal {
						kind: ConstKind::Literal(Value::String(s)),
						..
					}) => s.len(),
					other => bail!("can't take length of {other:?}"),
				};
				IrVal::Int(i128::try_from(len)?)
			}
			IrExpr::Index { target, index } => {
				let i = self.eval_expr(index)?.as_usize()?;
				match self.eval_expr(target)? {
					IrVal::List(l) => l
						.get(i)
						.cloned()
						.ok_or_else(|| anyhow!("index {i} out of bounds for len {}", l.len()))?,
					IrVal::Bytes(b) => IrVal::Int(i128::from(*b.get(i).ok_or_else(|| {
						anyhow!("byte index {i} out of bounds for len {}", b.len())
					})?)),
					other => bail!("can't index {other:?}"),
				}
			}
			IrExpr::Slice { target, start, end } => {
				let s = self.eval_expr(start)?.as_usize()?;
				let e = self.eval_expr(end)?.as_usize()?;
				match self.eval_expr(target)? {
					IrVal::Bytes(b) => IrVal::Bytes(
						b.get(s..e)
							.ok_or_else(|| {
								anyhow!("slice {s}..{e} out of bounds for len {}", b.len())
							})?
							.to_vec(),
					),
					IrVal::List(l) => IrVal::List(
						l.get(s..e)
							.ok_or_else(|| {
								anyhow!("slice {s}..{e} out of bounds for len {}", l.len())
							})?
							.to_vec(),
					),
					other => bail!("can't slice {other:?}"),
				}
			}
			IrExpr::Concat(a, b) => {
				let mut x = self.eval_expr(a)?.as_bytes()?;
				let y = self.eval_expr(b)?.as_bytes()?;
				x.extend_from_slice(&y);
				IrVal::Bytes(x)
			}
			IrExpr::StartsWith { bytes, prefix } => {
				let b = self.eval_expr(bytes)?.as_bytes()?;
				let p = self.eval_expr(prefix)?.as_bytes()?;
				IrVal::Bool(b.starts_with(&p))
			}
			IrExpr::AnyNonZero(bytes) => {
				let b = self.eval_expr(bytes)?.as_bytes()?;
				IrVal::Bool(b.iter().any(|x| *x != 0))
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				let b = self.eval_expr(bytes)?.as_bytes()?;
				IrVal::Bool(b.iter().any(|x| (*x & *mask) != 0))
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let mut b = self.eval_expr(bytes)?.as_bytes()?;
				let i = self.eval_expr(index)?.as_usize()?;
				let v = u8::try_from(self.eval_expr(val)?.as_int()?)
					.map_err(|_| anyhow!("byte value out of range"))?;
				let slot = b
					.get_mut(i)
					.ok_or_else(|| anyhow!("byte index {i} out of bounds"))?;
				*slot = v;
				IrVal::Bytes(b)
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let a = self.eval_expr(lhs)?.as_bytes()?;
				let b = self.eval_expr(rhs)?.as_bytes()?;
				IrVal::Bool(op.eval_ord(a.cmp(&b)))
			}
			IrExpr::ZeroBytes(len) => {
				let n = self.eval_expr(len)?.as_usize()?;
				IrVal::Bytes(vec![0u8; n])
			}
			IrExpr::MakeList { items, .. } => IrVal::List(
				items
					.iter()
					.map(|e| self.eval_expr(e))
					.collect::<Result<_>>()?,
			),
			IrExpr::ListPush { list, item } => {
				let mut l = self.eval_expr(list)?.as_list()?;
				l.push(self.eval_expr(item)?);
				IrVal::List(l)
			}
			IrExpr::ListContains { list, item } => {
				let l = self.eval_expr(list)?.as_list()?;
				let needle = self.eval_expr(item)?;
				IrVal::Bool(l.iter().any(|x| val_eq(x, &needle)))
			}
			IrExpr::Tuple(items) => IrVal::Tuple(
				items
					.iter()
					.map(|e| self.eval_expr(e))
					.collect::<Result<_>>()?,
			),
			IrExpr::TupleGet { tuple, index } => match self.eval_expr(tuple)? {
				IrVal::Tuple(items) => items
					.get(*index)
					.cloned()
					.ok_or_else(|| anyhow!("tuple index {index} out of bounds"))?,
				IrVal::Pds(ConstVal {
					kind: ConstKind::List(items),
					..
				}) => IrVal::Pds(
					items
						.get(*index)
						.cloned()
						.ok_or_else(|| anyhow!("tuple index {index} out of bounds"))?,
				),
				other => bail!("expected tuple, got {other:?}"),
			},
			IrExpr::Some(e) => IrVal::Option(Some(Box::new(self.eval_expr(e)?))),
			IrExpr::IsSome(e) => match self.eval_expr(e)? {
				IrVal::Option(o) => IrVal::Bool(o.is_some()),
				other => bail!("expected option, got {other:?}"),
			},
			IrExpr::UnwrapOr { opt, default } => match self.eval_expr(opt)? {
				IrVal::Option(Some(v)) => *v,
				IrVal::Option(None) => self.eval_expr(default)?,
				other => bail!("expected option, got {other:?}"),
			},
			IrExpr::Utf8Encode(e) => IrVal::Bytes(self.eval_expr(e)?.as_string()?.into_bytes()),
			IrExpr::BitsToBytes(e) => IrVal::Bytes(self.eval_expr(e)?.as_bits()?.bytes().to_vec()),
			IrExpr::BytesToBits(e) => {
				IrVal::Bits(BitVec::from_bytes(self.eval_expr(e)?.as_bytes()?))
			}
			IrExpr::VirtualCall { body, .. } => self.eval_expr(body)?,
			IrExpr::PdsList(e) => {
				let items = self.eval_expr(e)?.as_list()?;
				IrVal::Pds(ConstVal::untyped(ConstKind::List(
					items
						.into_iter()
						.map(IrVal::into_const_val)
						.collect::<Result<_>>()?,
				)))
			}
		})
	}

	fn match_pat(
		&mut self,
		val: &IrVal,
		pat: &IrPattern,
		bound: &mut Vec<(VarId, IrVal)>,
	) -> Result<bool> {
		// Unwrap transparent PDS wrappers unless explicitly matching `Wrap` / `Some` / `None`.
		fn unwrap_pds(v: &IrVal) -> Option<&ConstVal> {
			let IrVal::Pds(c) = v else {
				return None;
			};
			Some(c.unwrap_transparent())
		}
		Ok(match pat {
			IrPattern::Wildcard => true,
			IrPattern::Bind(var, _) => {
				bound.push((*var, val.clone()));
				true
			}
			IrPattern::At(var, _, inner) => {
				let start = bound.len();
				bound.push((*var, val.clone()));
				if self.match_pat(val, inner, bound)? {
					true
				} else {
					bound.truncate(start);
					false
				}
			}
			IrPattern::Const(c) => {
				let target = self.eval_expr(&IrExpr::Const(c.clone()))?;
				match unwrap_pds(val) {
					Some(v) => val_eq(&IrVal::Pds(v.clone()), &target),
					None => val_eq(val, &target),
				}
			}
			IrPattern::Lit(e) => {
				let target = self.eval_expr(e)?;
				match unwrap_pds(val) {
					Some(v) => val_eq(&IrVal::Pds(v.clone()), &target),
					None => val_eq(val, &target),
				}
			}
			IrPattern::Wrap(inner_pat) => {
				let IrVal::Pds(ConstVal {
					kind: ConstKind::Wrap(inner),
					..
				}) = val
				else {
					return Ok(false);
				};
				self.match_pat(&IrVal::Pds((**inner).clone()), inner_pat, bound)?
			}
			IrPattern::Some(inner_pat) => {
				let IrVal::Option(Some(inner)) = val else {
					return Ok(false);
				};
				self.match_pat(inner, inner_pat, bound)?
			}
			IrPattern::None => matches!(val, IrVal::Option(None)),
			IrPattern::Variant { name, payloads } => {
				let Some(ConstVal {
					kind: ConstKind::Variant(actual, args),
					..
				}) = unwrap_pds(val)
				else {
					return Ok(false);
				};
				if actual != name {
					return Ok(false);
				}
				let start = bound.len();
				match (payloads.as_slice(), args.as_slice()) {
					([], _) => true,
					([sub], [inner]) => {
						if !self.match_pat(&IrVal::Pds(inner.clone()), sub, bound)? {
							bound.truncate(start);
							return Ok(false);
						}
						true
					}
					// Union `default` variant stores `[tag, payload]`; MIR patterns bind `payload`.
					([sub], [_, inner]) => {
						if !self.match_pat(&IrVal::Pds(inner.clone()), sub, bound)? {
							bound.truncate(start);
							return Ok(false);
						}
						true
					}
					(pats, vals) if pats.len() == vals.len() => {
						for (p, v) in pats.iter().zip(vals) {
							if !self.match_pat(&IrVal::Pds(v.clone()), p, bound)? {
								bound.truncate(start);
								return Ok(false);
							}
						}
						true
					}
					_ => false,
				}
			}
			IrPattern::Record { fields } => {
				let Some(ConstVal {
					kind: ConstKind::Record(actual),
					..
				}) = unwrap_pds(val)
				else {
					return Ok(false);
				};
				let start = bound.len();
				for (name, sub) in fields {
					let Some((_, fval)) = actual.iter().find(|(n, _)| n == name) else {
						bound.truncate(start);
						return Ok(false);
					};
					if !self.match_pat(&IrVal::Pds(fval.clone()), sub, bound)? {
						bound.truncate(start);
						return Ok(false);
					}
				}
				true
			}
		})
	}

	fn make_error(&mut self, err: &CodecError) -> anyhow::Error {
		match err {
			CodecError::VirtualFieldMismatch {
				field,
				got,
				expected,
			} => {
				let got = match self.eval_expr(got).and_then(IrVal::into_const_val) {
					Ok(v) => v,
					Err(err) => return err,
				};
				let expected = match self.eval_expr(expected).and_then(IrVal::into_const_val) {
					Ok(v) => v,
					Err(err) => return err,
				};
				anyhow!(
					"virtual field {field:?} reads {}, but its value source gives {}",
					got.describe(),
					expected.describe()
				)
			}
			CodecError::Message(msg) => anyhow!("{msg}"),
			CodecError::Runtime {
				name,
				fields,
				context,
			} => {
				let mut eval_fields = Vec::with_capacity(fields.len());
				for (k, e) in fields {
					match self.eval_expr(e).and_then(IrVal::into_mir_value) {
						Ok(v) => eval_fields.push((*k, v)),
						Err(err) => return err,
					}
				}
				let base = if *name == "NotEnoughData" {
					anyhow::Error::new(pds_bytes_runtime::Error::from(
						pds_bytes_runtime::NotEnoughData {},
					))
				} else {
					self.rt.elab.throw_runtime_with(name, eval_fields)
				};
				match context {
					Some(ctx) => base.context(ctx.clone()),
					None => base,
				}
			}
			CodecError::Thrown { ty, value, context } => {
				let expr = match value {
					Some(e) => match self.eval_expr(e).and_then(IrVal::into_pds) {
						Ok(v) => v,
						Err(err) => return err,
					},
					None => match self.rt.elab.build(*ty, &Expr::Record(vec![])) {
						Ok(v) => v,
						Err(err) => return err,
					},
				};
				let text = format!(
					"thrown {}{}",
					self.rt.elab.name(*ty),
					crate::mir::test::shown(self.rt.elab, &expr)
				);
				*self.rt.elab.thrown.borrow_mut() = Some(expr);
				let base = anyhow!(text);
				match context {
					Some(ctx) => base.context(ctx.clone()),
					None => base,
				}
			}
		}
	}

	fn eval_block(&mut self, blk: &Block, io: &mut WireIo<'_, '_>) -> Result<Flow> {
		for stmt in &blk.stmts {
			match stmt {
				Stmt::Let { var, op, .. } => match self.eval_op(op, io)? {
					Flow::Return(v) => {
						self.locals.insert(*var, v);
					}
					other => return Ok(other),
				},
				Stmt::LetMut { var, init, .. } => {
					let v = self.eval_expr(init)?;
					self.locals.insert(*var, v);
				}
				Stmt::Assign { var, val } => {
					let v = self.eval_expr(val)?;
					self.locals.insert(*var, v);
				}
				Stmt::Do(op) => match self.eval_op(op, io)? {
					Flow::Return(_) => {}
					other => return Ok(other),
				},
				Stmt::Break(val) => return Ok(Flow::Break(self.eval_expr(val)?)),
				Stmt::Continue => return Ok(Flow::Continue),
			}
		}
		Ok(Flow::Return(self.eval_expr(&blk.ret)?))
	}

	fn eval_op(&mut self, op: &Op, io: &mut WireIo<'_, '_>) -> Result<Flow> {
		Ok(Flow::Return(match op {
			Op::Eval(e) => self.eval_expr(e)?,
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				return if self.eval_expr(cond)?.as_bool()? {
					self.eval_block(then_blk, io)
				} else {
					self.eval_block(else_blk, io)
				};
			}
			Op::Match { scrutinee, arms } => {
				let val = self.eval_expr(scrutinee)?;
				for (pat, blk) in arms {
					let mut bound = Vec::new();
					if self.match_pat(&val, pat, &mut bound)? {
						for (v, b) in bound {
							self.locals.insert(v, b);
						}
						return self.eval_block(blk, io);
					}
				}
				bail!("no match arm matched {val:?}")
			}
			Op::ForEach {
				list,
				item,
				index,
				body,
				..
			} => {
				let items = self.eval_expr(list)?.as_list()?;
				for (i, elem) in items.into_iter().enumerate() {
					self.locals.insert(*item, elem);
					self.locals.insert(*index, IrVal::Int(i128::try_from(i)?));
					match self.eval_block(body, io)? {
						Flow::Return(_) | Flow::Continue => {}
						Flow::Break(v) => return Ok(Flow::Return(v)),
					}
				}
				IrVal::Unit
			}
			Op::Repeat { count, index, body } => {
				let n = self.eval_expr(count)?.as_usize()?;
				for i in 0..n {
					self.locals.insert(*index, IrVal::Int(i128::try_from(i)?));
					match self.eval_block(body, io)? {
						Flow::Return(_) | Flow::Continue => {}
						Flow::Break(v) => return Ok(Flow::Return(v)),
					}
				}
				IrVal::Unit
			}
			Op::While { cond, body } => {
				while self.eval_expr(cond)?.as_bool()? {
					match self.eval_block(body, io)? {
						Flow::Return(_) | Flow::Continue => {}
						Flow::Break(v) => return Ok(Flow::Return(v)),
					}
				}
				IrVal::Unit
			}
			Op::Loop { body } => loop {
				match self.eval_block(body, io)? {
					Flow::Return(_) | Flow::Continue => {}
					Flow::Break(v) => return Ok(Flow::Return(v)),
				}
			},
			Op::Fail(err) => return Err(self.make_error(err)),
			Op::Guard { cond, err } => {
				if !self.eval_expr(cond)?.as_bool()? {
					return Err(self.make_error(err));
				}
				IrVal::Unit
			}
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => match self.eval_block(body, io) {
				Ok(flow) => return Ok(flow),
				Err(e) => {
					if matches_runtime_error(&e, match_runtime) {
						return Err(self.make_error(new_err).context(format!("{e:#}")));
					}
					return Err(e);
				}
			},
			Op::WithContext { label, body } => {
				return self.eval_block(body, io).with_context(|| label.clone());
			}
			Op::CheckPart {
				ty,
				codec,
				args,
				part,
				missing,
			} => {
				let part = self.eval_expr(part)?.as_bytes()?;
				if !self.rt.checked.borrow().contains(&(*ty, *codec, part.clone())) {
					let mut input = BytesInput::new(&part);
					let read = Op::CallDecode {
						ty: *ty,
						nominal: None,
						codec,
						args: args.clone(),
					};
					if let Err(e) = self.eval_op(&read, &mut WireIo::BytesDecode(&mut input)) {
						let thrown = match self.rt.elab.thrown.borrow().as_ref() {
							Some(Expr::Construct(ty, _)) => Some(*ty),
							_ => None,
						};
						if missing.is_none() || thrown != *missing {
							return Err(e);
						}
						*self.rt.elab.thrown.borrow_mut() = None;
					}
					self.rt.checked.borrow_mut().insert((*ty, codec, part));
				}
				IrVal::Unit
			}
			Op::NoteSkip(what) => {
				self.rt.note_skip(what.clone());
				IrVal::Unit
			}
			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => {
				let v = self.eval_expr(val)?;
				let eval_args = self.eval_call_args(args)?;
				self.rt.call_encode(*ty, codec, v, eval_args, io)?;
				IrVal::Unit
			}
			Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			} => {
				let eval_args = self.eval_call_args(args)?;
				let res = self.rt.call_decode(*ty, codec, eval_args, io)?;
				match (nominal, res) {
					(Some(named), IrVal::Pds(c)) => IrVal::Pds(c.with_ty(*named)),
					(_, other) => other,
				}
			}
			Op::Remaining => {
				let rem = match io {
					WireIo::BytesDecode(input) => input.remaining(),
					WireIo::BitsDecode(input) => input.remaining(),
					_ => bail!("`Remaining` is only valid while decoding"),
				};
				IrVal::Int(i128::try_from(rem)?)
			}
			Op::SubInput { len, body } => {
				let n = self.eval_expr(len)?.as_usize()?;
				match io {
					WireIo::BytesDecode(input) => {
						let mut sub = input.sub(n)?;
						let mut sub_io = WireIo::BytesDecode(&mut sub);
						return self.eval_block(body, &mut sub_io);
					}
					WireIo::BitsDecode(input) => {
						let at = input.position();
						let sub = input.take(n).map_err(|e| {
							anyhow::Error::new(e).context(format!(
								"bit {at}: {n} bits needed, {} left",
								input.remaining()
							))
						})?;
						let mut sub_io = WireIo::BitsDecode(&sub);
						return self.eval_block(body, &mut sub_io);
					}
					_ => bail!("`SubInput` is only valid while decoding"),
				}
			}
			Op::CaptureEncode { wire, body } => match wire {
				Wire::Bytes => {
					let mut buf = Vec::new();
					let mut sub_io = WireIo::BytesEncode(&mut buf);
					self.eval_block(body, &mut sub_io)?;
					IrVal::Bytes(buf)
				}
				Wire::Bits => {
					let mut out = BitsOutput::new();
					let mut sub_io = WireIo::BitsEncode(&mut out);
					self.eval_block(body, &mut sub_io)?;
					let bit_len = out.len();
					let unused = ((8 - bit_len % 8) % 8) as u8;
					let bv = BitVec::new(out.into_inner(), unused)
						.expect("BitsOutput always zero-pads unused bits");
					IrVal::Bits(bv)
				}
			},
			Op::DecodeFrom { wire, buf, body } => match wire {
				Wire::Bytes => {
					let bytes = self.eval_expr(buf)?.as_bytes()?;
					let mut sub = BytesInput::new(&bytes);
					let mut sub_io = WireIo::BytesDecode(&mut sub);
					let val = match self.eval_block(body, &mut sub_io)? {
						Flow::Return(v) => v,
						Flow::Break(v) => v,
						Flow::Continue => IrVal::Unit,
					};
					IrVal::Tuple(vec![val, IrVal::Int(i128::try_from(sub.offset())?)])
				}
				Wire::Bits => {
					let bits = self.eval_expr(buf)?.as_bits()?;
					let sub = BitsInput::with_len(bits.bytes(), bits.len());
					let mut sub_io = WireIo::BitsDecode(&sub);
					let val = match self.eval_block(body, &mut sub_io)? {
						Flow::Return(v) => v,
						Flow::Break(v) => v,
						Flow::Continue => IrVal::Unit,
					};
					IrVal::Tuple(vec![val, IrVal::Int(i128::try_from(sub.offset())?)])
				}
			},
			Op::MeasureWriteLen { body } => match io {
				WireIo::BytesEncode(out) => {
					let start = out.len();
					self.eval_block(body, &mut WireIo::BytesEncode(out))?;
					IrVal::Int(i128::try_from(out.len() - start)?)
				}
				WireIo::BitsEncode(out) => {
					let start = out.len();
					self.eval_block(body, &mut WireIo::BitsEncode(out))?;
					IrVal::Int(i128::try_from(out.len() - start)?)
				}
				_ => bail!("`MeasureWriteLen` is only valid while encoding"),
			},
			Op::MeasureRead { body } => match io {
				WireIo::BytesDecode(input) => {
					let start = input.offset();
					let before = input.peek();
					let val = match self.eval_block(body, &mut WireIo::BytesDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let consumed = input.offset() - start;
					IrVal::Tuple(vec![val, IrVal::Bytes(before[..consumed].to_vec())])
				}
				WireIo::BitsDecode(input) => {
					let start = input.offset();
					let val = match self.eval_block(body, &mut WireIo::BitsDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let consumed = input.offset() - start;
					input.rewind(start);
					let mut out = BitsOutput::new();
					let mut left = consumed;
					while left > 0 {
						let take = left.min(64) as u32;
						let bits = input.read(take).expect("bits already read");
						out.write(bits, take);
						left -= take as usize;
					}
					let unused = ((8 - consumed % 8) % 8) as u8;
					let bv = BitVec::new(out.into_inner(), unused).expect("valid BitVec");
					IrVal::Tuple(vec![val, IrVal::Bits(bv)])
				}
				_ => bail!("`MeasureRead` is only valid while decoding"),
			},
			Op::TryCommit { body } => match io {
				WireIo::BytesDecode(input) => {
					let at = input.offset();
					let res = match self.eval_block(body, &mut WireIo::BytesDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let IrVal::Tuple(mut pair) = res else {
						bail!("`TryCommit` body must return (commit: Bool, val)");
					};
					let val = pair.pop().ok_or_else(|| anyhow!("missing value"))?;
					let commit = pair
						.pop()
						.ok_or_else(|| anyhow!("missing commit bool"))?
						.as_bool()?;
					if !commit {
						input.rewind(at);
					}
					IrVal::Tuple(vec![IrVal::Bool(commit), val])
				}
				WireIo::BitsDecode(input) => {
					let at = input.offset();
					let res = match self.eval_block(body, &mut WireIo::BitsDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let IrVal::Tuple(mut pair) = res else {
						bail!("`TryCommit` body must return (commit: Bool, val)");
					};
					let val = pair.pop().ok_or_else(|| anyhow!("missing value"))?;
					let commit = pair
						.pop()
						.ok_or_else(|| anyhow!("missing commit bool"))?
						.as_bool()?;
					if !commit {
						input.rewind(at);
					}
					IrVal::Tuple(vec![IrVal::Bool(commit), val])
				}
				_ => bail!("`TryCommit` is only valid while decoding"),
			},
			Op::PeekAndConsume { rest_var, body } => match io {
				WireIo::BytesDecode(input) => {
					let rest = IrVal::Bytes(input.peek().to_vec());
					self.locals.insert(*rest_var, rest);
					let res = match self.eval_block(body, &mut WireIo::BytesDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let IrVal::Tuple(mut pair) = res else {
						bail!("`PeekAndConsume` body must return (val, consume_units)");
					};
					let consume = pair
						.pop()
						.ok_or_else(|| anyhow!("missing consume count"))?
						.as_usize()?;
					let val = pair.pop().ok_or_else(|| anyhow!("missing value"))?;
					input.take(consume)?;
					val
				}
				WireIo::BitsDecode(input) => {
					let start = input.offset();
					let rem = input.remaining();
					let mut out = BitsOutput::new();
					let mut left = rem;
					while left > 0 {
						let take = left.min(64) as u32;
						let bits = input.read(take).expect("remaining bits exist");
						out.write(bits, take);
						left -= take as usize;
					}
					input.rewind(start);
					let unused = ((8 - rem % 8) % 8) as u8;
					let bv = BitVec::new(out.into_inner(), unused).expect("valid BitVec");
					self.locals.insert(*rest_var, IrVal::Bits(bv));
					let res = match self.eval_block(body, &mut WireIo::BitsDecode(input))? {
						Flow::Return(v) => v,
						other => return Ok(other),
					};
					let IrVal::Tuple(mut pair) = res else {
						bail!("`PeekAndConsume` body must return (val, consume_units)");
					};
					let consume = pair
						.pop()
						.ok_or_else(|| anyhow!("missing consume count"))?
						.as_usize()?;
					let val = pair.pop().ok_or_else(|| anyhow!("missing value"))?;
					let at = input.position();
					input.skip(consume).map_err(|e| {
						anyhow::Error::new(e).context(format!(
							"bit {at}: {consume} bits needed, {} left",
							input.remaining()
						))
					})?;
					val
				}
				_ => bail!("`PeekAndConsume` is only valid while decoding"),
			},

			// Wire::Bytes primitives
			Op::WriteBytes(e) => {
				let bytes = self.eval_expr(e)?.as_bytes()?;
				match io {
					WireIo::BytesEncode(out) => out.extend_from_slice(&bytes),
					_ => bail!("`WriteBytes` requires bytes encode output"),
				}
				IrVal::Unit
			}
			Op::ReadBytes(len) => {
				let n = self.eval_expr(len)?.as_usize()?;
				match io {
					WireIo::BytesDecode(input) => IrVal::Bytes(input.take(n)?.to_vec()),
					_ => bail!("`ReadBytes` requires bytes decode input"),
				}
			}
			Op::ReadRestBytes => match io {
				WireIo::BytesDecode(input) => IrVal::Bytes(input.rest().to_vec()),
				_ => bail!("`ReadRestBytes` requires bytes decode input"),
			},
			Op::WriteFixed {
				scalar,
				endian,
				val,
			} => {
				let bits =
					width(*scalar).ok_or_else(|| anyhow!("{scalar:?} has no fixed width"))?;
				let v = self.eval_expr(val)?;
				let raw = match scalar {
					Scalar::F32 => (v.as_float()? as f32).to_bits() as u64,
					Scalar::F64 => v.as_float()?.to_bits(),
					_ => bits_of(v.as_int()?, bits),
				};
				let le = raw.to_le_bytes();
				let slice = &le[..(bits / 8) as usize];
				match io {
					WireIo::BytesEncode(out) => {
						if *endian == Endian::Le {
							out.extend_from_slice(slice);
						} else {
							out.extend(slice.iter().rev());
						}
					}
					_ => bail!("`WriteFixed` requires bytes encode output"),
				}
				IrVal::Unit
			}
			Op::ReadFixed { scalar, endian } => {
				let bits =
					width(*scalar).ok_or_else(|| anyhow!("{scalar:?} has no fixed width"))?;
				let bytes = match io {
					WireIo::BytesDecode(input) => input.take((bits / 8) as usize)?,
					_ => bail!("`ReadFixed` requires bytes decode input"),
				};
				let mut buf = [0u8; 8];
				if *endian == Endian::Le {
					buf[..bytes.len()].copy_from_slice(bytes);
				} else {
					for (to, b) in buf.iter_mut().zip(bytes.iter().rev()) {
						*to = *b;
					}
				}
				let raw = u64::from_le_bytes(buf);
				match scalar {
					Scalar::F32 => IrVal::Float(f64::from(f32::from_bits(raw as u32))),
					Scalar::F64 => IrVal::Float(f64::from_bits(raw)),
					Scalar::Bool => IrVal::Bool(raw != 0),
					s => IrVal::Int(wrap(i128::from(raw), *s)),
				}
			}
			Op::Utf8Decode(e) => {
				let bytes = self.eval_expr(e)?.as_bytes()?;
				match String::from_utf8(bytes) {
					Ok(s) => IrVal::String(s),
					Err(e) => {
						return Err(self
							.rt
							.elab
							.throw_runtime("InvalidUtf8")
							.context(format!("invalid UTF-8: {e}")));
					}
				}
			}

			// Wire::Bits primitives
			Op::WriteBits { val, count } => {
				let n = self.eval_expr(val)?.as_int()?;
				let bits = u32::try_from(self.eval_expr(count)?.as_int()?)
					.map_err(|_| anyhow!("bit count out of range"))?;
				match io {
					WireIo::BitsEncode(out) => out.write(bits_of(n, bits), bits),
					_ => bail!("`WriteBits` requires bits encode output"),
				}
				IrVal::Unit
			}
			Op::ReadBits(count) => {
				let bits = u32::try_from(self.eval_expr(count)?.as_int()?)
					.map_err(|_| anyhow!("bit count out of range"))?;
				match io {
					WireIo::BitsDecode(input) => {
						let at = input.position();
						let raw = input.read(bits).map_err(|e| {
							anyhow::Error::new(e).context(format!(
								"bit {at}: {bits} bits needed, {} left",
								input.remaining()
							))
						})?;
						IrVal::Int(i128::from(raw))
					}
					_ => bail!("`ReadBits` requires bits decode input"),
				}
			}
			Op::WriteZeroBits(count) => {
				let n = self.eval_expr(count)?.as_usize()?;
				match io {
					WireIo::BitsEncode(out) => csn1::write_zeros(out, n),
					_ => bail!("`WriteZeroBits` requires bits encode output"),
				}
				IrVal::Unit
			}
			Op::SkipBits(count) => {
				let n = self.eval_expr(count)?.as_usize()?;
				match io {
					WireIo::BitsDecode(input) => {
						let at = input.position();
						input.skip(n).map_err(|e| {
							anyhow::Error::new(e).context(format!(
								"bit {at}: {n} bits needed, {} left",
								input.remaining()
							))
						})?;
					}
					_ => bail!("`SkipBits` requires bits decode input"),
				}
				IrVal::Unit
			}
			Op::ReadRestBits => match io {
				WireIo::BitsDecode(input) => {
					let sub = input.rest();
					let rem = sub.remaining();
					let mut out = BitsOutput::new();
					let mut left = rem;
					while left > 0 {
						let take = left.min(64) as u32;
						let bits = sub.read(take).expect("remaining bits exist");
						out.write(bits, take);
						left -= take as usize;
					}
					let unused = ((8 - rem % 8) % 8) as u8;
					IrVal::Bits(BitVec::new(out.into_inner(), unused).expect("valid BitVec"))
				}
				_ => bail!("`ReadRestBits` requires bits decode input"),
			},
			Op::WriteBitPattern(pat) => {
				match io {
					WireIo::BitsEncode(out) => {
						if pat.lh {
							csn1::write_lh(out, pat.bits.as_bitslice());
						} else {
							csn1::write_bits(out, pat.bits.as_bitslice());
						}
					}
					_ => bail!("`WriteBitPattern` requires bits encode output"),
				}
				IrVal::Unit
			}
			Op::ChooseBitPattern(patterns) => match io {
				WireIo::BitsDecode(input) => {
					let at = input.position();
					let strs: Vec<_> = patterns.iter().map(|p| p.bits.as_bitslice()).collect();
					let lh = patterns.first().is_some_and(|p| p.lh);
					let chosen = if lh {
						csn1::choose_lh(input, &strs)
					} else {
						csn1::choose(input, &strs)
					};
					let idx = chosen.map_err(|e| {
						let shown = patterns
							.iter()
							.map(BitPattern::shown)
							.collect::<Vec<_>>()
							.join(" | ");
						let text = match e {
							pds_bits_runtime::Error::NotEnoughData(_) => {
								format!("bit {at}: the input ends inside {{ {shown} }}")
							}
							_ => format!("bit {at}: none of {{ {shown} }} matches"),
						};
						anyhow::Error::new(e).context(text)
					})?;
					IrVal::Int(i128::try_from(idx)?)
				}
				_ => bail!("`ChooseBitPattern` requires bits decode input"),
			},
			Op::WriteCsn1Padding { extra_bits } => {
				let extra = match extra_bits {
					Some(e) => Some(self.eval_expr(e)?.as_usize()?),
					None => None,
				};
				match io {
					WireIo::BitsEncode(out) => match extra {
						Some(bits) => {
							let end = out.len() + bits;
							csn1::write_padding_to(out, end);
						}
						None => csn1::write_padding(out),
					},
					_ => bail!("`WriteCsn1Padding` requires bits encode output"),
				}
				IrVal::Unit
			}
			Op::Extern { op, args } => {
				let eval_args = args
					.iter()
					.map(|a| self.eval_expr(a))
					.collect::<Result<Vec<_>>>()?;
				op.eval(self.rt.elab, io, &eval_args)?
			}
		}))
	}

	fn eval_call_args(&mut self, args: &[(Ident, IrExpr)]) -> Result<BTreeMap<Ident, IrVal>> {
		args.iter()
			.map(|(n, e)| {
				let v = self
					.eval_expr(e)
					.with_context(|| format!("argument {n:?}"))?;
				Ok((n.clone(), v))
			})
			.collect()
	}
}

fn matches_runtime_error(err: &anyhow::Error, expected: &str) -> bool {
	if let Some(rt) = err.root_cause().downcast_ref::<pds_bytes_runtime::Error>() {
		let debug = format!("{rt:?}");
		if debug.split('(').next() == Some(expected) {
			return true;
		}
	}
	err.chain().any(|c| {
		let msg = c.to_string();
		msg == format!("thrown {expected}") || msg == format!("fails with {expected}")
	})
}

/// What was found out about types, shared by everything which uses the same elaborator.
#[derive(Default)]
pub struct Known {
	cache: RefCell<BTreeMap<(TypeId, &'static str), Rc<CodecIr>>>,
	sizes: RefCell<BTreeMap<(TypeId, &'static str), Option<usize>>>,
	pub(super) constants: RefCell<BTreeMap<(TypeId, &'static str), Option<usize>>>,
	pub(super) fixable: RefCell<BTreeMap<(TypeId, &'static str), bool>>,
	pub(super) messages: RefCell<BTreeMap<(TypeId, &'static str), bool>>,
	/// The bytes values take at most.
	pub(super) most: RefCell<BTreeMap<(TypeId, &'static str), Option<usize>>>,
}

pub struct CodecRuntime<'a> {
	pub elab: &'a Elaborator<'a>,
	known: Rc<Known>,
	skipped: RefCell<BTreeMap<String, usize>>,
	checked: RefCell<BTreeSet<(TypeId, &'static str, Vec<u8>)>>,
}

impl std::ops::Deref for CodecRuntime<'_> {
	type Target = Known;
	fn deref(&self) -> &Known {
		&self.known
	}
}

impl<'a> CodecRuntime<'a> {
	pub fn new(elab: &'a Elaborator<'a>) -> Self {
		Self {
			elab,
			known: elab.codecs.clone(),
			skipped: RefCell::default(),
			checked: RefCell::default(),
		}
	}

	pub fn note_skip(&self, what: String) {
		*self.skipped.borrow_mut().entry(what).or_default() += 1;
	}

	pub fn take_skipped(&self) -> BTreeMap<String, usize> {
		self.skipped.take()
	}

	pub fn has_lowering(&self, id: TypeId, codec: &'static str) -> bool {
		let id = self.elab.resolve(id);
		if self.elab.types.is_void(id) {
			return true;
		}
		let Ok((native, name)) = self.elab.encoder_name(id) else {
			return false;
		};
		self.elab
			.reg
			.codec_lowering_of(native, name.as_str(), codec)
			.is_some()
	}

	fn lowering(
		&self,
		id: TypeId,
		codec: &'static str,
	) -> Result<(&'a mir::NativeType, &'a dyn CodecLowering)> {
		let (native, name) = self.elab.encoder_name(id)?;
		let reg = self.elab.reg;
		let lowering = reg
			.codec_lowering_of(native, name.as_str(), codec)
			.ok_or_else(|| {
				if reg.has_encoder_of(native, name.as_str()) {
					anyhow!(
						"{} uses encoder {name:?}, which doesn't write {codec}",
						self.elab.name(id)
					)
				} else {
					anyhow!(
						"no encoder {name:?} is registered, {} uses it",
						self.elab.name(id)
					)
				}
			})?;
		Ok((native, lowering))
	}

	pub fn lower(&self, id: TypeId, codec: &'static str) -> Result<Rc<CodecIr>> {
		let id = self.elab.resolve(id);
		if let Some(cached) = self.cache.borrow().get(&(id, codec)) {
			return Ok(Rc::clone(cached));
		}
		let (native, lowering) = self.lowering(id, codec)?;
		let wire = self.elab.reg.codec_wire(codec);
		let cx = LoweringCx::new(id, native, codec, wire, self.elab);
		let mut ir = lowering.lower(&cx)?;
		super::opt::optimize(&mut ir);
		let ir = Rc::new(ir);
		self.cache.borrow_mut().insert((id, codec), Rc::clone(&ir));
		Ok(ir)
	}

	pub fn min_size(&self, codec: &'static str, id: TypeId) -> usize {
		let id = self.elab.resolve(id);
		if self.elab.types.is_void(id) {
			return 0;
		}
		if let Some(known) = self.sizes.borrow().get(&(id, codec)) {
			return known.unwrap_or(0);
		}
		self.sizes.borrow_mut().insert((id, codec), None);
		let n = match self.lower(id, codec) {
			Ok(ir) => block_min_decode_size(self, codec, &ir.decode),
			Err(_) => (self.elab.types.stated_least(id, codec))
				.map_or(0, |least| usize::try_from(least).unwrap_or(0)),
		};
		self.sizes.borrow_mut().insert((id, codec), Some(n));
		n
	}

	fn call_encode(
		&self,
		ty: TypeId,
		codec: &'static str,
		val: IrVal,
		args: BTreeMap<Ident, IrVal>,
		io: &mut WireIo<'_, '_>,
	) -> Result<()> {
		let id = self.elab.resolve(ty);
		if self.elab.types.is_void(id) {
			return Ok(());
		}
		let ir = self.lower(id, codec)?;
		let mut env = Env::new(self, Some(val), args);
		env.eval_block(&ir.encode, io)?;
		Ok(())
	}

	fn call_decode(
		&self,
		ty: TypeId,
		codec: &'static str,
		args: BTreeMap<Ident, IrVal>,
		io: &mut WireIo<'_, '_>,
	) -> Result<IrVal> {
		let id = self.elab.resolve(ty);
		if self.elab.types.is_void(id) {
			return Ok(IrVal::Pds(ConstVal::typed(id, ConstKind::Record(vec![]))));
		}
		let ir = self.lower(id, codec)?;
		let mut env = Env::new(self, None, args);
		match env.eval_block(&ir.decode, io)? {
			Flow::Return(v) => Ok(v),
			Flow::Break(v) => Ok(v),
			Flow::Continue => bail!("unexpected continue at top level of decode"),
		}
	}

	pub fn encode_val(&self, codec: &'static str, val: &ConstVal) -> Result<Vec<u8>> {
		let id = val
			.ty
			.ok_or_else(|| anyhow!("{} is not a typed constant value", val.describe()))?;
		let wire = self.elab.reg.codec_wire(codec);
		match wire {
			Wire::Bytes => {
				let mut out = Vec::new();
				let mut io = WireIo::BytesEncode(&mut out);
				self.call_encode(id, codec, IrVal::Pds(val.clone()), BTreeMap::new(), &mut io)?;
				Ok(out)
			}
			Wire::Bits => {
				let mut out = BitsOutput::new();
				let mut io = WireIo::BitsEncode(&mut out);
				self.call_encode(id, codec, IrVal::Pds(val.clone()), BTreeMap::new(), &mut io)?;
				Ok(out.into_inner())
			}
		}
	}

	pub fn encode_root(&self, codec: &'static str, e: &Expr) -> Result<Vec<u8>> {
		let val = ConstVal::from_expr(e)?;
		self.encode_val(codec, &val)
	}

	pub fn decode_val(
		&self,
		codec: &'static str,
		id: TypeId,
		bytes: &[u8],
	) -> Result<(ConstVal, BTreeMap<String, usize>)> {
		let wire = self.elab.reg.codec_wire(codec);
		let nominal = self.elab.types.nominal(id);
		let resolved = self.elab.resolve(id);
		let root_args = {
			let mut args = BTreeMap::new();
			let mut cur = id;
			while let mir::TypeKind::Alias(t) = &self.elab.types[cur].kind {
				// Evaluate alias arguments if any exist on root alias
				let mut env = Env::new(self, None, args);
				let mut next = BTreeMap::new();
				if !t.args.is_empty() {
					let cx = LoweringCx::new(
						resolved,
						match &self.elab.types[resolved].kind {
							mir::TypeKind::Native(n) => n,
							_ => unreachable!(),
						},
						codec,
						wire,
						self.elab,
					);
					for (n, e) in &t.args {
						let ir = cx.lower_mir(e, &super::builder::MirScope::empty())?;
						next.insert(n.clone(), env.eval_expr(&ir)?);
					}
				}
				args = next;
				cur = t.target;
			}
			args
		};
		let value = match wire {
			Wire::Bytes => {
				let mut input = BytesInput::new(bytes);
				let mut io = WireIo::BytesDecode(&mut input);
				let v = self.call_decode(resolved, codec, root_args, &mut io)?;
				ensure!(
					input.remaining() == 0,
					"{} bytes are left after {}",
					input.remaining(),
					self.elab.name(id)
				);
				v
			}
			Wire::Bits => {
				let input = BitsInput::new(bytes);
				let mut io = WireIo::BitsDecode(&input);
				let v = self.call_decode(resolved, codec, root_args, &mut io)?;
				let left = input.remaining();
				ensure!(
					left < 8 && input.read(left as u32).map_err(anyhow::Error::new)? == 0,
					"{left} bits are left after {}",
					self.elab.name(id)
				);
				v
			}
		};
		let val = match (nominal, value.into_const_val()?) {
			(Some(named), c) => c.with_ty(named),
			(_, c) => c,
		};
		Ok((val, self.take_skipped()))
	}

	pub fn decode_root(
		&self,
		codec: &'static str,
		id: TypeId,
		bytes: &[u8],
	) -> Result<(Expr, BTreeMap<String, usize>)> {
		let (val, skipped) = self.decode_val(codec, id, bytes)?;
		Ok((val.into_expr(), skipped))
	}
}
