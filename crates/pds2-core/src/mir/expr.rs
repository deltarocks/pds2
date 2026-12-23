use std::fmt;

use genco::lang::Rust;
use genco::Tokens;

use crate::{
	ast::{BinOp, Ident},
	hir::TypeId,
};

use super::{Field, Value};

#[derive(Debug, Clone)]
pub enum Pattern {
	Wildcard,
	Bind(Ident, TypeId),
	At(Ident, TypeId, Box<Pattern>),
	Const(Value),
	/// Elaborated literal/constant pattern
	Lit(Box<Expr>),
	/// Unresolved syntactic record/variant pattern (before type resolution)
	RawRecord {
		fields: Vec<(Ident, Pattern)>,
		rest: bool,
	},
	/// Resolved enum variant pattern (union / choice)
	Variant {
		ty: TypeId,
		variant: Ident,
		payload: Option<Box<Pattern>>,
	},
	/// Resolved record/struct/bitfield pattern
	Record {
		ty: TypeId,
		fields: Vec<(Ident, Pattern)>,
		rest: bool,
	},
}

impl Pattern {
	pub fn walk_exprs(&self, f: &mut dyn FnMut(&Expr)) {
		match self {
			Pattern::Wildcard | Pattern::Bind(..) | Pattern::Const(_) => {}
			Pattern::At(_, _, inner) => inner.walk_exprs(f),
			Pattern::Lit(e) => e.walk(f),
			Pattern::RawRecord { fields, .. } | Pattern::Record { fields, .. } => {
				for (_, p) in fields {
					p.walk_exprs(f);
				}
			}
			Pattern::Variant { payload, .. } => {
				if let Some(p) = payload {
					p.walk_exprs(f);
				}
			}
		}
	}

	pub fn is_const_only(&self) -> Option<&Value> {
		match self {
			Pattern::Const(v) => Some(v),
			_ => None,
		}
	}
}

#[derive(Debug, Clone)]
pub enum Expr {
	Var(Ident, TypeId),
	Field(Field),
	Const(Value),
	Record(Vec<(Ident, Expr)>),
	List(Vec<Expr>),
	Call(Callee, Vec<Expr>),
	Construct(TypeId, Construction),
	Cast(Box<Expr>, TypeId),
	Typed(Box<Expr>, TypeId),
	Binary(BinOp, Box<Expr>, Box<Expr>),
	Compare(BinOp, Box<Expr>, Box<Expr>, TypeId),
	Eq(Box<Expr>, Box<Expr>),
	Match {
		scrutinee: Box<Expr>,
		arms: Vec<(Pattern, Expr)>,
		ty: TypeId,
	},
	Pattern(Pattern),
	Rust(Box<RustExpr>),
}

#[derive(Debug, Clone)]
pub struct RustExpr {
	pub code: Tokens<Rust>,
	pub ty: TypeId,
	pub uses: Vec<Ident>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Callee {
	pub library: Option<Ident>,
	pub name: Ident,
}

impl fmt::Display for Callee {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if let Some(library) = &self.library {
			write!(f, "{}::", library.as_str())?;
		}
		f.write_str(self.name.as_str())
	}
}

#[derive(Debug, Clone)]
pub enum Construction {
	Literal(Value),
	Variant(Ident, Vec<Expr>),
	Wrap(Box<Expr>),
	Record(Vec<(Ident, Expr)>),
	List(Vec<Expr>),
}

impl Expr {
	pub fn ty(&self) -> Option<TypeId> {
		match self {
			Expr::Rust(r) => Some(r.ty),
			Expr::Var(_, t) | Expr::Construct(t, _) | Expr::Cast(_, t) | Expr::Typed(_, t) => {
				Some(*t)
			}
			Expr::Match { ty, arms, .. } => {
				if ty.is_valid() {
					Some(*ty)
				} else {
					arms.iter().find_map(|(_, e)| e.ty())
				}
			}
			Expr::Compare(.., ty) => ty.is_valid().then_some(*ty),
			Expr::Field(f) => f.0.last().map(|i| i.to.get()),
			Expr::Binary(_, a, b) => a.ty().or_else(|| b.ty()),
			Expr::Const(_)
			| Expr::Record(_)
			| Expr::List(_)
			| Expr::Call(..)
			| Expr::Eq(..)
			| Expr::Pattern(_) => None,
		}
	}

	pub fn is_untyped_literal(&self) -> bool {
		matches!(
			self,
			Expr::Const(_) | Expr::Record(_) | Expr::List(_) | Expr::Call(..)
		)
	}

	pub fn as_field(&self) -> Option<&Field> {
		match self {
			Expr::Field(f) => Some(f),
			_ => None,
		}
	}

	pub fn as_value(&self) -> Option<&Value> {
		match self {
			Expr::Const(v) | Expr::Construct(_, Construction::Literal(v)) => Some(v),
			_ => None,
		}
	}

	pub fn as_const(&self) -> anyhow::Result<super::ConstVal> {
		super::ConstVal::from_expr(self)
	}

	pub fn walk(&self, f: &mut dyn FnMut(&Expr)) {
		f(self);
		match self {
			Expr::Var(..) | Expr::Field(_) | Expr::Const(_) | Expr::Rust(_) => {}
			Expr::Pattern(p) => p.walk_exprs(f),
			Expr::Record(fields) | Expr::Construct(_, Construction::Record(fields)) => {
				for (_, e) in fields {
					e.walk(f);
				}
			}
			Expr::List(items)
			| Expr::Call(_, items)
			| Expr::Construct(_, Construction::List(items) | Construction::Variant(_, items)) => {
				for e in items {
					e.walk(f);
				}
			}
			Expr::Construct(_, Construction::Literal(_)) => {}
			Expr::Construct(_, Construction::Wrap(e)) | Expr::Cast(e, _) | Expr::Typed(e, _) => {
				e.walk(f)
			}
			Expr::Binary(_, a, b) | Expr::Compare(_, a, b, _) | Expr::Eq(a, b) => {
				a.walk(f);
				b.walk(f);
			}
			Expr::Match {
				scrutinee, arms, ..
			} => {
				scrutinee.walk(f);
				for (pat, rhs) in arms {
					pat.walk_exprs(f);
					rhs.walk(f);
				}
			}
		}
	}
}
