use std::collections::BTreeMap;

use crate::ast::Ident;
use crate::generator::common::{resolve_alias, resolve_data_shape, scalar_of};
use crate::hir::TypeId;
use crate::mir::{Expr, TypeKind, TypeMap, Value};
use crate::specializer::{DataShape, Registry, Scalar};

use super::ir::{
	Block, CmpOp, IntBinOp, IrConst, IrExpr, IrType, IrVisitor, Op, Stmt, VarId, walk_op,
	walk_stmt,
};

/// Inclusive cross-platform integer value range `[min, max]`.
/// Uses `i128`, which represents every `i8..=i64` and `u8..=u64` value exactly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntRange {
	pub min: i128,
	pub max: i128,
}

impl IntRange {
	pub const BOOL: Self = Self { min: 0, max: 1 };
	pub const U8: Self = Self {
		min: 0,
		max: u8::MAX as i128,
	};
	pub const U16: Self = Self {
		min: 0,
		max: u16::MAX as i128,
	};
	pub const U32: Self = Self {
		min: 0,
		max: u32::MAX as i128,
	};
	pub const U63: Self = Self {
		min: 0,
		max: i64::MAX as i128,
	};
	pub const U64: Self = Self {
		min: 0,
		max: u64::MAX as i128,
	};
	pub const I8: Self = Self {
		min: i8::MIN as i128,
		max: i8::MAX as i128,
	};
	pub const I16: Self = Self {
		min: i16::MIN as i128,
		max: i16::MAX as i128,
	};
	pub const I32: Self = Self {
		min: i32::MIN as i128,
		max: i32::MAX as i128,
	};
	pub const I64: Self = Self {
		min: i64::MIN as i128,
		max: i64::MAX as i128,
	};
	pub const I128: Self = Self {
		min: i128::MIN,
		max: i128::MAX,
	};
	/// Exact integer range of IEEE-754 f64 (`±(2^53 - 1)`), safe for JS `number`.
	pub const JS_SAFE: Self = Self {
		min: -((1i128 << 53) - 1),
		max: (1i128 << 53) - 1,
	};

	pub const fn new(min: i128, max: i128) -> Self {
		Self { min, max }
	}

	pub const fn exact(n: i128) -> Self {
		Self { min: n, max: n }
	}

	pub const fn contains(self, n: i128) -> bool {
		self.min <= n && n <= self.max
	}

	pub const fn from_scalar(s: Scalar) -> Option<Self> {
		Some(match s {
			Scalar::Bool => Self::BOOL,
			Scalar::U8 => Self::U8,
			Scalar::U16 => Self::U16,
			Scalar::U32 => Self::U32,
			Scalar::U64 => Self::U64,
			Scalar::I8 => Self::I8,
			Scalar::I16 => Self::I16,
			Scalar::I32 => Self::I32,
			Scalar::I64 => Self::I64,
			Scalar::F32 | Scalar::F64 | Scalar::String | Scalar::Bytes => return None,
		})
	}

	pub const fn unsigned_bits(bits: u32) -> Self {
		if bits == 0 {
			Self::exact(0)
		} else if bits >= 127 {
			Self {
				min: 0,
				max: i128::MAX,
			}
		} else {
			Self {
				min: 0,
				max: (1i128 << bits) - 1,
			}
		}
	}

	pub const fn signed_bits(bits: u32) -> Self {
		if bits == 0 {
			Self::exact(0)
		} else if bits >= 128 {
			Self::I128
		} else {
			let half = 1i128 << (bits - 1);
			Self {
				min: -half,
				max: half - 1,
			}
		}
	}

	pub const fn fits(self, target: Self) -> bool {
		self.min >= target.min && self.max <= target.max
	}

	pub const fn is_singleton(self) -> Option<i128> {
		if self.min == self.max {
			Some(self.min)
		} else {
			None
		}
	}

	pub const fn union(self, other: Self) -> Self {
		Self {
			min: if self.min < other.min {
				self.min
			} else {
				other.min
			},
			max: if self.max > other.max {
				self.max
			} else {
				other.max
			},
		}
	}

	pub fn intersect(self, other: Self) -> Option<Self> {
		let min = self.min.max(other.min);
		let max = self.max.min(other.max);
		(min <= max).then_some(Self { min, max })
	}

	pub fn add(self, other: Self) -> Self {
		Self {
			min: self.min.saturating_add(other.min),
			max: self.max.saturating_add(other.max),
		}
	}

	pub fn sub(self, other: Self) -> Self {
		Self {
			min: self.min.saturating_sub(other.max),
			max: self.max.saturating_sub(other.min),
		}
	}

	pub fn mul(self, other: Self) -> Self {
		let corners = [
			self.min.saturating_mul(other.min),
			self.min.saturating_mul(other.max),
			self.max.saturating_mul(other.min),
			self.max.saturating_mul(other.max),
		];
		Self {
			min: *corners.iter().min().unwrap(),
			max: *corners.iter().max().unwrap(),
		}
	}

	pub fn div(self, other: Self) -> Self {
		if other.min > 0 {
			Self {
				min: self.min / other.min,
				max: self.max / other.min,
			}
			.union(Self {
				min: self.min / other.max,
				max: self.max / other.max,
			})
		} else if other.max < 0 {
			Self {
				min: self.min.saturating_div(other.min),
				max: self.max.saturating_div(other.min),
			}
			.union(Self {
				min: self.min.saturating_div(other.max),
				max: self.max.saturating_div(other.max),
			})
		} else {
			Self::I128
		}
	}

	pub fn rem(self, other: Self) -> Self {
		if other.min > 0 {
			let m = other.max - 1;
			if self.min >= 0 {
				Self {
					min: 0,
					max: self.max.min(m),
				}
			} else {
				Self { min: -m, max: m }
			}
		} else {
			Self::I128
		}
	}

	pub fn neg(self) -> Self {
		Self {
			min: self.max.saturating_neg(),
			max: self.min.saturating_neg(),
		}
	}

	pub fn next_multiple_of(self, other: Self) -> Self {
		if self.min >= 0 && other.min > 0 {
			Self {
				min: self.min,
				max: self.max.saturating_add(other.max.saturating_sub(1)),
			}
		} else {
			Self::I128
		}
	}

	pub fn div_ceil(self, other: Self) -> Self {
		if self.min >= 0 && other.min > 0 {
			let lo = if self.min == 0 {
				0
			} else {
				(self.min - 1) / other.max + 1
			};
			let hi = if self.max == 0 {
				0
			} else {
				(self.max - 1) / other.min + 1
			};
			Self { min: lo, max: hi }
		} else {
			Self::I128
		}
	}

	pub fn bitand(self, other: Self) -> Self {
		if self.min >= 0 && other.min >= 0 {
			Self {
				min: 0,
				max: self.max.min(other.max),
			}
		} else if other.min >= 0 {
			Self {
				min: 0,
				max: other.max,
			}
		} else if self.min >= 0 {
			Self {
				min: 0,
				max: self.max,
			}
		} else {
			Self::I128
		}
	}

	pub fn bitor(self, other: Self) -> Self {
		if self.min >= 0 && other.min >= 0 {
			Self {
				min: self.min.max(other.min),
				max: mask_cover(self.max | other.max),
			}
		} else {
			Self::I128
		}
	}

	pub fn bitxor(self, other: Self) -> Self {
		if self.min >= 0 && other.min >= 0 {
			Self {
				min: 0,
				max: mask_cover(self.max | other.max),
			}
		} else {
			Self::I128
		}
	}

	pub fn shl(self, other: Self) -> Self {
		if self.min >= 0 && other.min >= 0 && other.max <= 126 {
			let lo = self.min.checked_shl(other.min as u32).unwrap_or(0);
			let hi = if self.max == 0 {
				0
			} else {
				let bits = 128 - self.max.leading_zeros();
				if bits + (other.max as u32) >= 127 {
					i128::MAX
				} else {
					self.max << (other.max as u32)
				}
			};
			Self { min: lo, max: hi }
		} else {
			Self::I128
		}
	}

	pub fn shr(self, other: Self) -> Self {
		if other.min >= 0 && other.max <= 127 {
			let s_lo = other.min as u32;
			let s_hi = other.max as u32;
			if self.min >= 0 {
				Self {
					min: self.min >> s_hi,
					max: self.max >> s_lo,
				}
			} else {
				let lo = (self.min >> s_lo).min(self.min >> s_hi);
				let hi = (self.max >> s_lo).max(self.max >> s_hi);
				Self { min: lo, max: hi }
			}
		} else {
			Self::I128
		}
	}

	pub fn mask_bits(self, bits: u32) -> Self {
		let m = Self::unsigned_bits(bits);
		if self.fits(m) { self } else { m }
	}

	pub fn sign_extend(self, bits: u32) -> Self {
		let s = Self::signed_bits(bits);
		if self.fits(s) { self } else { s }
	}

	pub fn binop(self, op: IntBinOp, other: Self) -> Self {
		match op {
			IntBinOp::Add => self.add(other),
			IntBinOp::Sub => self.sub(other),
			IntBinOp::Mul => self.mul(other),
			IntBinOp::Div => self.div(other),
			IntBinOp::Rem => self.rem(other),
			IntBinOp::NextMultipleOf => self.next_multiple_of(other),
			IntBinOp::DivCeil => self.div_ceil(other),
			IntBinOp::BitAnd => self.bitand(other),
			IntBinOp::BitOr => self.bitor(other),
			IntBinOp::BitXor => self.bitxor(other),
			IntBinOp::Shl => self.shl(other),
			IntBinOp::Shr => self.shr(other),
		}
	}

	/// Statically evaluate `self <op> other` if the result is forced for all values in the intervals.
	pub fn eval_cmp(self, op: CmpOp, other: Self) -> Option<bool> {
		match op {
			CmpOp::Lt => {
				if self.max < other.min {
					Some(true)
				} else if self.min >= other.max {
					Some(false)
				} else {
					None
				}
			}
			CmpOp::Le => {
				if self.max <= other.min {
					Some(true)
				} else if self.min > other.max {
					Some(false)
				} else {
					None
				}
			}
			CmpOp::Gt => other.eval_cmp(CmpOp::Lt, self),
			CmpOp::Ge => other.eval_cmp(CmpOp::Le, self),
			CmpOp::Eq => {
				if let (Some(a), Some(b)) = (self.is_singleton(), other.is_singleton()) {
					Some(a == b)
				} else if self.max < other.min || self.min > other.max {
					Some(false)
				} else {
					None
				}
			}
			CmpOp::Ne => self.eval_cmp(CmpOp::Eq, other).map(|b| !b),
		}
	}
}

fn mask_cover(v: i128) -> i128 {
	if v <= 0 {
		return 0;
	}
	let bits = 128 - v.leading_zeros();
	if bits >= 127 {
		i128::MAX
	} else {
		(1i128 << bits) - 1
	}
}

/// Extract static integer range of a PDS type (scalars, transparent wrappers, and `generic::assert`).
pub fn value_range(types: &TypeMap, reg: &Registry, mut id: TypeId) -> Option<IntRange> {
	let mut acc: Option<IntRange> = None;
	for _ in 0..16 {
		if !id.is_valid() {
			return acc;
		}
		if let TypeKind::Alias(t) = &types[id].kind {
			id = t.target;
			continue;
		}
		let TypeKind::Native(n) = &types[id].kind else {
			return acc;
		};
		// Narrow by `generic::assert` bounds if present.
		if n.library.as_ref().map(|l| l.as_str()) == Some("generic")
			&& n.specializer.as_ref().map(|(s, _)| s.as_str()) == Some("assert")
			&& let Some((_, assertion)) = n.ref_args.iter().find(|(k, _)| k.as_str() == "assertion")
		{
			if let Some(bound) = mir_assertion_range(assertion) {
				acc = Some(match acc {
					Some(prev) => prev.intersect(bound).unwrap_or(bound),
					None => bound,
				});
			}
		}
		if let Some(s) = scalar_of(types, id)
			&& let Some(r) = IntRange::from_scalar(s)
		{
			return Some(match acc {
				Some(prev) => prev.intersect(r).unwrap_or(r),
				None => r,
			});
		}
		if let DataShape::Transparent(inner) = resolve_data_shape(types, reg, id) {
			id = inner;
			continue;
		}
		return acc;
	}
	acc
}

/// Extract static range constraints on `./$value` from a `generic::assert` MIR expression.
fn mir_assertion_range(expr: &Expr) -> Option<IntRange> {
	use crate::ast::{BinOp, FieldRefSegment};
	fn is_value_ref(e: &Expr) -> bool {
		match e {
			Expr::Field(f) => {
				f.0.len() == 1
					&& matches!(&f.0[0].segment, FieldRefSegment::Arg(n) if n.as_str() == "value")
			}
			Expr::Cast(inner, _) | Expr::Typed(inner, _) => is_value_ref(inner),
			_ => false,
		}
	}
	fn const_int(e: &Expr) -> Option<i128> {
		match e {
			Expr::Const(Value::Signed(n)) => Some(*n),
			Expr::Const(Value::Unsigned(n)) => i128::try_from(*n).ok(),
			Expr::Typed(inner, _) | Expr::Cast(inner, _) => const_int(inner),
			Expr::Construct(_, crate::mir::Construction::Literal(Value::Signed(n))) => Some(*n),
			Expr::Construct(_, crate::mir::Construction::Literal(Value::Unsigned(n))) => {
				i128::try_from(*n).ok()
			}
			_ => None,
		}
	}
	match expr {
		Expr::Binary(BinOp::And, a, b) => match (mir_assertion_range(a), mir_assertion_range(b)) {
			(Some(ra), Some(rb)) => ra.intersect(rb),
			(Some(r), None) | (None, Some(r)) => Some(r),
			(None, None) => None,
		},
		Expr::Binary(op, a, b) | Expr::Compare(op, a, b, _) => {
			let cmp = CmpOp::from_binop(*op)?;
			if is_value_ref(a)
				&& let Some(c) = const_int(b)
			{
				return Some(range_from_cmp(cmp, c));
			}
			if is_value_ref(b)
				&& let Some(c) = const_int(a)
			{
				return Some(range_from_cmp(flip_cmp(cmp), c));
			}
			None
		}
		_ => None,
	}
}

fn flip_cmp(op: CmpOp) -> CmpOp {
	match op {
		CmpOp::Eq => CmpOp::Eq,
		CmpOp::Ne => CmpOp::Ne,
		CmpOp::Lt => CmpOp::Gt,
		CmpOp::Le => CmpOp::Ge,
		CmpOp::Gt => CmpOp::Lt,
		CmpOp::Ge => CmpOp::Le,
	}
}

fn negate_cmp(op: CmpOp) -> CmpOp {
	match op {
		CmpOp::Eq => CmpOp::Ne,
		CmpOp::Ne => CmpOp::Eq,
		CmpOp::Lt => CmpOp::Ge,
		CmpOp::Le => CmpOp::Gt,
		CmpOp::Gt => CmpOp::Le,
		CmpOp::Ge => CmpOp::Lt,
	}
}

fn range_from_cmp(op: CmpOp, c: i128) -> IntRange {
	match op {
		CmpOp::Eq => IntRange::exact(c),
		CmpOp::Lt => IntRange::new(i128::MIN, c.saturating_sub(1)),
		CmpOp::Le => IntRange::new(i128::MIN, c),
		CmpOp::Gt => IntRange::new(c.saturating_add(1), i128::MAX),
		CmpOp::Ge => IntRange::new(c, i128::MAX),
		CmpOp::Ne => IntRange::I128,
	}
}

/// Flow-sensitive integer range environment maintained during codegen.
#[derive(Clone, Default)]
pub struct RangeEnv {
	self_ty: Option<TypeId>,
	param_tys: BTreeMap<Ident, TypeId>,
	vars: BTreeMap<VarId, IntRange>,
	/// Declared ranges for `LetMut` variables so loops never inherit stale pre-loop narrowings.
	mut_declared: BTreeMap<VarId, IntRange>,
	/// PDS `TypeId` of variables holding PDS values (so `AsInt(Var(v))` knows `v`'s scalar/assert range).
	pds_vars: BTreeMap<VarId, TypeId>,
}

impl RangeEnv {
	pub fn new(
		root: &Block,
		self_ty: Option<TypeId>,
		params: impl IntoIterator<Item = (Ident, TypeId)>,
		types: &TypeMap,
		reg: &Registry,
	) -> Self {
		let mut env = Self {
			self_ty: self_ty.filter(|id| id.is_valid()),
			param_tys: params
				.into_iter()
				.filter(|(_, id)| id.is_valid())
				.collect(),
			..Self::default()
		};
		// Pre-seed `LetMut` variables conservatively with their declared `IrType::Int(r)` range.
		struct MutCollector<'a> {
			env: &'a mut RangeEnv,
			types: &'a TypeMap,
			reg: &'a Registry,
		}
		impl IrVisitor for MutCollector<'_> {
			fn visit_stmt(&mut self, stmt: &Stmt) {
				if let Stmt::LetMut { var, ty, init, .. } = stmt {
					match ty {
						IrType::Int(r) => {
							let init_r = self.env.expr_range(init, self.types, self.reg);
							let combined = r.union(init_r);
							self.env.vars.insert(*var, combined);
							self.env.mut_declared.insert(*var, combined);
						}
						IrType::Pds(id) if id.is_valid() => {
							self.env.pds_vars.insert(*var, *id);
						}
						_ => {}
					}
				}
				walk_stmt(self, stmt);
			}
			fn visit_op(&mut self, op: &Op) {
				walk_op(self, op);
			}
		}
		let mut c = MutCollector {
			env: &mut env,
			types,
			reg,
		};
		root.accept(&mut c);
		env
	}

	/// Reset all `LetMut` variables back to their declared ranges (call before entering a loop body).
	pub fn widen_muts(&mut self) {
		for (&var, &range) in &self.mut_declared {
			self.vars.insert(var, range);
		}
	}

	pub fn set_var(&mut self, var: VarId, range: IntRange) {
		self.vars.insert(var, range);
	}

	pub fn set_pds_var(&mut self, var: VarId, ty: TypeId) {
		if ty.is_valid() {
			self.pds_vars.insert(var, ty);
		}
	}

	pub fn var_range(&self, var: VarId) -> Option<IntRange> {
		self.vars.get(&var).copied()
	}

	/// Infer the integer range of an `IrExpr` in the current environment.
	pub fn expr_range(&self, expr: &IrExpr, types: &TypeMap, reg: &Registry) -> IntRange {
		match expr {
			IrExpr::Const(IrConst::Int(n)) => IntRange::exact(*n),
			IrExpr::Const(IrConst::Bool(b)) => IntRange::exact(i128::from(*b)),
			IrExpr::Const(IrConst::Pds(cv)) => {
				if let Some(ty) = cv.ty
					&& let Some(r) = value_range(types, reg, ty)
				{
					return r;
				}
				match &cv.kind {
					crate::mir::ConstKind::Literal(Value::Signed(n)) => IntRange::exact(*n),
					crate::mir::ConstKind::Literal(Value::Unsigned(n)) => {
						i128::try_from(*n).map_or(IntRange::I128, IntRange::exact)
					}
					crate::mir::ConstKind::Literal(Value::Bool(b)) => {
						IntRange::exact(i128::from(*b))
					}
					_ => IntRange::I128,
				}
			}
			IrExpr::Var(v) => self.vars.get(v).copied().unwrap_or(IntRange::I128),
			IrExpr::AsInt(inner) => self.as_int_range(inner, types, reg),
			IrExpr::WrapScalar { scalar, .. } => {
				IntRange::from_scalar(*scalar).unwrap_or(IntRange::I128)
			}
			IrExpr::MaskBits { val, bits } => self.expr_range(val, types, reg).mask_bits(*bits),
			IrExpr::SignExtend { val, bits } => {
				self.expr_range(val, types, reg).sign_extend(*bits)
			}
			IrExpr::IntBin { op, lhs, rhs } => {
				// Recognize alignment padding: `x.next_multiple_of(k) - x` is always in `[0, k.max - 1]`.
				if *op == IntBinOp::Sub
					&& let IrExpr::IntBin {
						op: IntBinOp::NextMultipleOf,
						lhs: inner_x,
						rhs: align,
					} = lhs.as_ref()
					&& let (Some(v1), Some(v2)) = (extract_var(inner_x), extract_var(rhs))
					&& v1 == v2
				{
					let kr = self.expr_range(align, types, reg);
					if kr.min >= 1 {
						return IntRange::new(0, kr.max.saturating_sub(1));
					}
				}
				let lr = self.expr_range(lhs, types, reg);
				let rr = self.expr_range(rhs, types, reg);
				lr.binop(*op, rr)
			}
			IrExpr::IntNeg(e) => self.expr_range(e, types, reg).neg(),
			IrExpr::Len(target) => self.len_range(target, types, reg),
			IrExpr::Index { target, .. } => {
				// Indexing into Bytes yields a u8 (0..=255).
				let _ = target;
				IntRange::U8
			}
			IrExpr::Cond {
				then_val, else_val, ..
			} => self
				.expr_range(then_val, types, reg)
				.union(self.expr_range(else_val, types, reg)),
			IrExpr::Number { ty, val } => value_range(types, reg, *ty)
				.unwrap_or_else(|| self.expr_range(val, types, reg)),
			IrExpr::Coerce { ty, val } => value_range(types, reg, *ty)
				.unwrap_or_else(|| self.expr_range(val, types, reg)),
			IrExpr::Unwrap(inner) => self.expr_range(inner, types, reg),
			IrExpr::FloatToInt(_) => IntRange::I128,
			IrExpr::Param(name) => self
				.param_tys
				.get(name)
				.and_then(|&id| value_range(types, reg, id))
				.unwrap_or(IntRange::I128),
			_ => IntRange::I128,
		}
	}

	fn as_int_range(&self, expr: &IrExpr, types: &TypeMap, reg: &Registry) -> IntRange {
		match expr {
			IrExpr::Var(v) => {
				if let Some(&ty) = self.pds_vars.get(v)
					&& let Some(r) = value_range(types, reg, ty)
				{
					return r;
				}
				self.vars.get(v).copied().unwrap_or(IntRange::I128)
			}
			IrExpr::SelfVal => self
				.self_ty
				.and_then(|id| value_range(types, reg, id))
				.unwrap_or(IntRange::I128),
			IrExpr::Param(name) => self
				.param_tys
				.get(name)
				.and_then(|&id| value_range(types, reg, id))
				.unwrap_or(IntRange::I128),
			IrExpr::Unwrap(inner) => {
				if let Some(ty) = self.pds_type_of(expr, types, reg)
					&& let Some(r) = value_range(types, reg, ty)
				{
					return r;
				}
				self.as_int_range(inner, types, reg)
			}
			IrExpr::Number { ty, .. } | IrExpr::Coerce { ty, .. } => {
				value_range(types, reg, *ty).unwrap_or(IntRange::I128)
			}
			IrExpr::RecordField { base, field } => {
				if let Some(owner) = self.pds_type_of(base, types, reg) {
					let resolved = resolve_alias(types, owner);
					if let TypeKind::Native(n) = &types[resolved].kind
						&& let Some((_, t)) = n.fields.iter().find(|(k, _)| k == field)
						&& let Some(r) = value_range(types, reg, t.target)
					{
						return r;
					}
				}
				IntRange::I128
			}
			IrExpr::VirtualCall { ty, name, body, .. } => {
				let resolved = resolve_alias(types, *ty);
				if let TypeKind::Native(n) = &types[resolved].kind
					&& let Some((_, t)) = n.virtual_fields.iter().find(|(k, _)| k == name)
					&& let Some(r) = value_range(types, reg, t.target)
				{
					return r;
				}
				self.as_int_range(body, types, reg)
			}
			other => self.expr_range(other, types, reg),
		}
	}

	fn pds_type_of(&self, expr: &IrExpr, types: &TypeMap, reg: &Registry) -> Option<TypeId> {
		match expr {
			IrExpr::SelfVal => self.self_ty,
			IrExpr::Param(name) => self.param_tys.get(name).copied(),
			IrExpr::Var(v) => self.pds_vars.get(v).copied(),
			IrExpr::Unwrap(inner) => {
				let id = self.pds_type_of(inner, types, reg)?;
				let r = resolve_alias(types, id);
				match resolve_data_shape(types, reg, r) {
					DataShape::Transparent(inner_id) => Some(inner_id),
					_ => Some(r),
				}
			}
			IrExpr::RecordField { base, field } => {
				let owner = self.pds_type_of(base, types, reg)?;
				let resolved = resolve_alias(types, owner);
				match &types[resolved].kind {
					TypeKind::Native(n) => n
						.fields
						.iter()
						.find(|(k, _)| k == field)
						.map(|(_, t)| t.target),
					_ => None,
				}
			}
			IrExpr::Coerce { ty, .. } | IrExpr::Number { ty, .. } | IrExpr::Construct { ty, .. } => {
				ty.is_valid().then_some(*ty)
			}
			_ => None,
		}
	}

	fn len_range(&self, target: &IrExpr, types: &TypeMap, reg: &Registry) -> IntRange {
		if let Some(id) = self.pds_type_of(target, types, reg) {
			let resolved = resolve_alias(types, id);
			if let DataShape::FixedArray { len, .. } = resolve_data_shape(types, reg, resolved) {
				return IntRange::exact(len as i128);
			}
		}
		if let IrExpr::Const(IrConst::Bytes(bs)) = target {
			return IntRange::exact(bs.len() as i128);
		}
		if let IrExpr::Const(IrConst::Bits(bs)) = target {
			return IntRange::exact(bs.len() as i128);
		}
		if let IrExpr::Const(IrConst::String(s)) = target {
			return IntRange::exact(s.len() as i128);
		}
		IntRange::U63
	}

	/// Infer the integer range produced by an `Op`.
	pub fn op_range(&self, op: &Op, types: &TypeMap, reg: &Registry) -> IntRange {
		match op {
			Op::Eval(e) => self.expr_range(e, types, reg),
			Op::ReadFixed { scalar, .. } => {
				IntRange::from_scalar(*scalar).unwrap_or(IntRange::I128)
			}
			Op::ReadBits(count) => {
				let cr = self.expr_range(count, types, reg);
				let max_bits = cr.max.clamp(0, 64) as u32;
				IntRange::unsigned_bits(max_bits)
			}
			Op::Remaining | Op::MeasureWriteLen { .. } => IntRange::U63,
			Op::ChooseBitPattern(pats) => {
				IntRange::new(0, pats.len().saturating_sub(1) as i128)
			}
			Op::If {
				then_blk, else_blk, ..
			} => self
				.expr_range(&then_blk.ret, types, reg)
				.union(self.expr_range(&else_blk.ret, types, reg)),
			Op::WithContext { body, .. } => self.expr_range(&body.ret, types, reg),
			_ => IntRange::I128,
		}
	}

	/// Statically evaluate a boolean `IrExpr` if forced by known ranges.
	pub fn eval_bool(&self, expr: &IrExpr, types: &TypeMap, reg: &Registry) -> Option<bool> {
		match expr {
			IrExpr::Const(IrConst::Bool(b)) => Some(*b),
			IrExpr::Not(inner) => self.eval_bool(inner, types, reg).map(|b| !b),
			IrExpr::And(a, b) => match (
				self.eval_bool(a, types, reg),
				self.eval_bool(b, types, reg),
			) {
				(Some(false), _) | (_, Some(false)) => Some(false),
				(Some(true), Some(true)) => Some(true),
				_ => None,
			},
			IrExpr::Or(a, b) => match (
				self.eval_bool(a, types, reg),
				self.eval_bool(b, types, reg),
			) {
				(Some(true), _) | (_, Some(true)) => Some(true),
				(Some(false), Some(false)) => Some(false),
				_ => None,
			},
			IrExpr::IntCmp { op, lhs, rhs } => {
				let lr = self.expr_range(lhs, types, reg);
				let rr = self.expr_range(rhs, types, reg);
				lr.eval_cmp(*op, rr)
			}
			_ => None,
		}
	}

	/// Flow-sensitively narrow variable ranges assuming `cond` holds.
	pub fn narrow(&mut self, cond: &IrExpr, types: &TypeMap, reg: &Registry) {
		match cond {
			IrExpr::And(a, b) => {
				self.narrow(a, types, reg);
				self.narrow(b, types, reg);
			}
			IrExpr::Not(inner) => self.narrow_not(inner, types, reg),
			IrExpr::IntCmp { op, lhs, rhs } => {
				self.narrow_cmp(*op, lhs, rhs, types, reg);
			}
			_ => {}
		}
	}

	/// Flow-sensitively narrow variable ranges assuming `!cond` holds.
	pub fn narrow_not(&mut self, cond: &IrExpr, types: &TypeMap, reg: &Registry) {
		match cond {
			IrExpr::Or(a, b) => {
				self.narrow_not(a, types, reg);
				self.narrow_not(b, types, reg);
			}
			IrExpr::Not(inner) => self.narrow(inner, types, reg),
			IrExpr::IntCmp { op, lhs, rhs } => {
				self.narrow_cmp(negate_cmp(*op), lhs, rhs, types, reg);
			}
			_ => {}
		}
	}

	fn narrow_cmp(
		&mut self,
		op: CmpOp,
		lhs: &IrExpr,
		rhs: &IrExpr,
		types: &TypeMap,
		reg: &Registry,
	) {
		if let Some(v) = extract_var(lhs) {
			let rr = self.expr_range(rhs, types, reg);
			let cur = self.vars.get(&v).copied().unwrap_or(IntRange::I128);
			let narrowed = match op {
				CmpOp::Ne if rr.min == rr.max => {
					let c = rr.min;
					if cur.min == c && cur.max > c {
						Some(IntRange::new(c + 1, cur.max))
					} else if cur.max == c && cur.min < c {
						Some(IntRange::new(cur.min, c - 1))
					} else {
						Some(cur)
					}
				}
				_ => {
					let bound = match op {
						CmpOp::Eq => rr,
						CmpOp::Lt => IntRange::new(i128::MIN, rr.max.saturating_sub(1)),
						CmpOp::Le => IntRange::new(i128::MIN, rr.max),
						CmpOp::Gt => IntRange::new(rr.min.saturating_add(1), i128::MAX),
						CmpOp::Ge => IntRange::new(rr.min, i128::MAX),
						CmpOp::Ne => IntRange::I128,
					};
					cur.intersect(bound)
				}
			};
			if let Some(narrowed) = narrowed {
				self.vars.insert(v, narrowed);
			}
		}
		if let Some(v) = extract_var(rhs) {
			let lr = self.expr_range(lhs, types, reg);
			let flipped = flip_cmp(op);
			let cur = self.vars.get(&v).copied().unwrap_or(IntRange::I128);
			let narrowed = match flipped {
				CmpOp::Ne if lr.min == lr.max => {
					let c = lr.min;
					if cur.min == c && cur.max > c {
						Some(IntRange::new(c + 1, cur.max))
					} else if cur.max == c && cur.min < c {
						Some(IntRange::new(cur.min, c - 1))
					} else {
						Some(cur)
					}
				}
				_ => {
					let bound = match flipped {
						CmpOp::Eq => lr,
						CmpOp::Lt => IntRange::new(i128::MIN, lr.max.saturating_sub(1)),
						CmpOp::Le => IntRange::new(i128::MIN, lr.max),
						CmpOp::Gt => IntRange::new(lr.min.saturating_add(1), i128::MAX),
						CmpOp::Ge => IntRange::new(lr.min, i128::MAX),
						CmpOp::Ne => IntRange::I128,
					};
					cur.intersect(bound)
				}
			};
			if let Some(narrowed) = narrowed {
				self.vars.insert(v, narrowed);
			}
		}
	}
}

fn extract_var(expr: &IrExpr) -> Option<VarId> {
	match expr {
		IrExpr::Var(v) => Some(*v),
		IrExpr::AsInt(inner) | IrExpr::Unwrap(inner) => extract_var(inner),
		_ => None,
	}
}
