use anyhow::{Result, anyhow, bail};

use super::Scalar;
use super::expr::{Elaborator, describe};
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::mir::{self, ConstVal, Expr, TypeKind, TypeMap, Value};

pub fn int_of(e: &Expr) -> Option<i128> {
	e.as_value()?.as_int()
}

pub fn float_of(e: &Expr) -> Option<f64> {
	e.as_value()?.as_float()
}

pub fn width(s: Scalar) -> Option<u32> {
	Some(match s {
		Scalar::I8 | Scalar::U8 | Scalar::Bool => 8,
		Scalar::I16 | Scalar::U16 => 16,
		Scalar::I32 | Scalar::U32 | Scalar::F32 => 32,
		Scalar::I64 | Scalar::U64 | Scalar::F64 => 64,
		Scalar::String | Scalar::Bytes => return None,
	})
}

pub fn signed(s: Scalar) -> bool {
	matches!(s, Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64)
}

pub fn wrap(n: i128, s: Scalar) -> i128 {
	let Some(bits) = width(s) else { return n };
	let m = 1i128 << bits;
	let u = n.rem_euclid(m);
	if signed(s) && u >= m / 2 { u - m } else { u }
}

pub fn bits_of(n: i128, bits: u32) -> u64 {
	((n as u128) & ((1u128 << bits) - 1)) as u64
}

pub fn const_eq(a: &Expr, b: &Expr) -> bool {
	match (ConstVal::from_expr(a), ConstVal::from_expr(b)) {
		(Ok(a), Ok(b)) => a.val_eq(&b),
		_ => false,
	}
}

impl<'a> Elaborator<'a> {
	pub fn types(&self) -> &'a TypeMap {
		self.types
	}

	pub fn encoder_name(&self, id: TypeId) -> Result<(&'a mir::NativeType, &'a Ident)> {
		let id = self.resolve(id);
		let TypeKind::Native(n) = &self.types[id].kind else {
			bail!("{} is not a native", self.name(id));
		};
		let name = n
			.attr("encoding")
			.and_then(|a| a.first())
			.or(n.specializer.as_ref().map(|(s, _)| s))
			.ok_or_else(|| {
				anyhow!(
					"{} has no encoding, declare it with `@encoding <name>`",
					self.name(id)
				)
			})?;
		Ok((n, name))
	}

	pub fn number(&self, ty: TypeId, n: i128) -> Result<Expr> {
		self.build(ty, &Expr::Const(Value::Signed(n)))
	}

	pub fn count(&self, e: &Expr) -> Result<usize> {
		let n = int_of(e).ok_or_else(|| anyhow!("{} is not a number", describe(e)))?;
		usize::try_from(n).map_err(|_| anyhow!("count {n} is negative"))
	}
}
