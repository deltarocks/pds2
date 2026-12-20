use anyhow::{Result, bail};
use pds_bytes_runtime::{BitVec, NibbleVec};

use crate::ast::Ident;
use crate::generator::common::sanitize;
use crate::hir::TypeId;

use super::{Construction, Expr};

/// A scalar literal value in MIR.
#[derive(Debug, Clone)]
pub enum Value {
	Unsigned(u128),
	Signed(i128),
	Float(f64),
	Bool(bool),
	String(String),
	Bytes(Vec<u8>),
	Bits(BitVec),
	Nibbles(NibbleVec),
	UnionDescriminator(Ident),
}

impl Value {
	pub fn as_int(&self) -> Option<i128> {
		match self {
			Self::Signed(n) => Some(*n),
			Self::Unsigned(n) => i128::try_from(*n).ok(),
			Self::Bool(b) => Some(*b as i128),
			_ => None,
		}
	}

	pub fn as_float(&self) -> Option<f64> {
		match self {
			Self::Float(f) => Some(*f),
			v => v.as_int().map(|n| n as f64),
		}
	}

	pub fn as_bool(&self) -> Option<bool> {
		match self {
			Self::Bool(b) => Some(*b),
			_ => None,
		}
	}

	pub fn as_string(&self) -> Option<&str> {
		match self {
			Self::String(s) => Some(s.as_str()),
			_ => None,
		}
	}

	pub fn bits(&self) -> Option<BitVec> {
		match self {
			Self::Bits(b) => Some(b.clone()),
			Self::Nibbles(n) => Some(BitVec::from(n)),
			Self::Bytes(b) => Some(BitVec::from_bytes(b.clone())),
			_ => None,
		}
	}

	pub fn nibbles(&self) -> Option<NibbleVec> {
		match self {
			Self::Nibbles(n) => Some(n.clone()),
			v => v.bits()?.to_nibbles(),
		}
	}

	pub fn bytes(&self) -> Option<Vec<u8>> {
		match self {
			Self::Bytes(b) => Some(b.clone()),
			Self::String(s) => Some(s.as_bytes().to_vec()),
			v => v.bits()?.to_bytes(),
		}
	}

	pub fn concat(items: &[Value]) -> Option<Value> {
		use pds_bytes_runtime::bitstring::{Joined, Piece, join};
		let pieces = items
			.iter()
			.map(|v| match v {
				Self::String(s) => Some(Piece::Text(s.clone())),
				v => v.bits().map(Piece::Bits),
			})
			.collect::<Option<Vec<_>>>()?;
		Some(match join(pieces) {
			Joined::Text(s) => Self::String(s),
			Joined::Bytes(b) => Self::Bytes(b),
			Joined::Nibbles(n) => Self::Nibbles(n),
			Joined::Bits(b) => Self::Bits(b),
		})
	}

	pub fn val_eq(&self, other: &Value) -> bool {
		let int = |v: &Value| match v {
			Value::Signed(n) => Some(*n),
			Value::Unsigned(n) => i128::try_from(*n).ok(),
			_ => None,
		};
		if let (Some(a), Some(b)) = (self.bits(), other.bits()) {
			return a == b;
		}
		match (self, other) {
			(Value::Bool(a), Value::Bool(b)) => a == b,
			(Value::Float(a), Value::Float(b)) => a == b,
			(Value::Unsigned(a), Value::Unsigned(b)) => a == b,
			(Value::String(a), Value::String(b)) => a == b,
			(Value::UnionDescriminator(a), Value::UnionDescriminator(b)) => {
				sanitize(a.as_str()) == sanitize(b.as_str())
			}
			_ => matches!((int(self), int(other)), (Some(a), Some(b)) if a == b),
		}
	}
}

/// A pure evaluated PDS value (scalar literal, variant, wrapper, record, or list),
/// optionally tagged with its concrete MIR `TypeId`.
#[derive(Debug, Clone)]
pub struct ConstVal {
	pub ty: Option<TypeId>,
	pub kind: ConstKind,
}

#[derive(Debug, Clone)]
pub enum ConstKind {
	Literal(Value),
	Variant(Ident, Vec<ConstVal>),
	Wrap(Box<ConstVal>),
	Record(Vec<(Ident, ConstVal)>),
	List(Vec<ConstVal>),
}

impl ConstVal {
	pub fn literal(v: Value) -> Self {
		Self {
			ty: None,
			kind: ConstKind::Literal(v),
		}
	}

	pub fn typed_literal(ty: TypeId, v: Value) -> Self {
		Self {
			ty: ty.is_valid().then_some(ty),
			kind: ConstKind::Literal(v),
		}
	}

	pub fn typed(ty: TypeId, kind: ConstKind) -> Self {
		Self {
			ty: ty.is_valid().then_some(ty),
			kind,
		}
	}

	pub fn untyped(kind: ConstKind) -> Self {
		Self { ty: None, kind }
	}

	pub fn with_ty(mut self, ty: TypeId) -> Self {
		self.ty = ty.is_valid().then_some(ty);
		self
	}

	pub fn as_value(&self) -> Option<&Value> {
		match &self.kind {
			ConstKind::Literal(v) => Some(v),
			_ => None,
		}
	}

	pub fn as_int(&self) -> Option<i128> {
		self.as_value()?.as_int()
	}

	pub fn as_float(&self) -> Option<f64> {
		self.as_value()?.as_float()
	}

	pub fn as_bool(&self) -> Option<bool> {
		self.as_value()?.as_bool()
	}

	pub fn as_bytes(&self) -> Option<Vec<u8>> {
		self.as_value()?.bytes()
	}

	pub fn as_bits(&self) -> Option<BitVec> {
		self.as_value()?.bits()
	}

	pub fn as_string(&self) -> Option<&str> {
		self.as_value()?.as_string()
	}

	pub fn unwrap_transparent(&self) -> &ConstVal {
		let mut cur = self;
		while let ConstKind::Wrap(inner) = &cur.kind {
			cur = inner;
		}
		cur
	}

	pub fn describe(&self) -> String {
		match &self.kind {
			ConstKind::Literal(v) => format!("{v:?}"),
			ConstKind::Record(_) if self.ty.is_none() => "a record".to_owned(),
			ConstKind::List(_) if self.ty.is_none() => "a list".to_owned(),
			_ => format!("{self:?}"),
		}
	}

	pub fn from_expr(e: &Expr) -> Result<Self> {
		Ok(match e {
			Expr::Const(v) => Self::literal(v.clone()),
			Expr::Record(fields) => Self::untyped(ConstKind::Record(
				fields
					.iter()
					.map(|(n, e)| Ok((n.clone(), Self::from_expr(e)?)))
					.collect::<Result<_>>()?,
			)),
			Expr::List(items) => Self::untyped(ConstKind::List(
				items
					.iter()
					.map(Self::from_expr)
					.collect::<Result<_>>()?,
			)),
			Expr::Construct(ty, c) => {
				let kind = match c {
					Construction::Literal(v) => ConstKind::Literal(v.clone()),
					Construction::Wrap(inner) => ConstKind::Wrap(Box::new(Self::from_expr(inner)?)),
					Construction::Variant(name, args) => ConstKind::Variant(
						name.clone(),
						args.iter().map(Self::from_expr).collect::<Result<_>>()?,
					),
					Construction::Record(fields) => ConstKind::Record(
						fields
							.iter()
							.map(|(n, e)| Ok((n.clone(), Self::from_expr(e)?)))
							.collect::<Result<_>>()?,
					),
					Construction::List(items) => ConstKind::List(
						items.iter().map(Self::from_expr).collect::<Result<_>>()?,
					),
				};
				Self::typed(*ty, kind)
			}
			Expr::Typed(inner, ty) => Self::from_expr(inner)?.with_ty(*ty),
			Expr::Cast(inner, ty) => Self::from_expr(inner)?.with_ty(*ty),
			other => bail!("{other:?} is not a constant value"),
		})
	}

	pub fn into_expr(self) -> Expr {
		match (self.ty, self.kind) {
			(None, ConstKind::Literal(v)) => Expr::Const(v),
			(None, ConstKind::Record(fields)) => Expr::Record(
				fields
					.into_iter()
					.map(|(n, v)| (n, v.into_expr()))
					.collect(),
			),
			(None, ConstKind::List(items)) => {
				Expr::List(items.into_iter().map(ConstVal::into_expr).collect())
			}
			(ty, kind) => {
				let c = match kind {
					ConstKind::Literal(v) => Construction::Literal(v),
					ConstKind::Wrap(inner) => Construction::Wrap(Box::new(inner.into_expr())),
					ConstKind::Variant(name, args) => Construction::Variant(
						name,
						args.into_iter().map(ConstVal::into_expr).collect(),
					),
					ConstKind::Record(fields) => Construction::Record(
						fields
							.into_iter()
							.map(|(n, v)| (n, v.into_expr()))
							.collect(),
					),
					ConstKind::List(items) => {
						Construction::List(items.into_iter().map(ConstVal::into_expr).collect())
					}
				};
				Expr::Construct(ty.unwrap_or_default(), c)
			}
		}
	}

	pub fn val_eq(&self, other: &ConstVal) -> bool {
		match (&self.kind, &other.kind) {
			(ConstKind::Literal(a), ConstKind::Literal(b)) => a.val_eq(b),
			(ConstKind::Variant(n, p), ConstKind::Variant(m, q)) => {
				n == m && p.len() == q.len() && p.iter().zip(q).all(|(a, b)| a.val_eq(b))
			}
			(ConstKind::Wrap(a), ConstKind::Wrap(b)) => a.val_eq(b),
			(ConstKind::Record(f), ConstKind::Record(g)) => {
				f.len() == g.len()
					&& f.iter()
						.all(|(n, a)| g.iter().any(|(m, b)| n == m && a.val_eq(b)))
			}
			(ConstKind::List(p), ConstKind::List(q)) => {
				p.len() == q.len() && p.iter().zip(q).all(|(a, b)| a.val_eq(b))
			}
			_ => false,
		}
	}
}
