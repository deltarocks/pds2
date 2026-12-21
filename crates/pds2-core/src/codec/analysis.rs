use std::collections::BTreeSet;

use crate::hir::TypeId;
use crate::specializer::Wire;
use crate::specializer::expr::Elaborator;

use super::eval::CodecRuntime;
use super::ir::{Block, CmpOp, IrExpr, IrPattern, IrVisitor, Op, Stmt, VarId, walk_expr, walk_op};

pub fn expr_uses_param(expr: &IrExpr, param_vars: &BTreeSet<VarId>) -> bool {
	struct Finder<'a> {
		param_vars: &'a BTreeSet<VarId>,
		found: bool,
	}
	impl IrVisitor for Finder<'_> {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			match expr {
				IrExpr::Param(_) => {
					self.found = true;
				}
				IrExpr::Var(v) if self.param_vars.contains(v) => {
					self.found = true;
				}
				_ => walk_expr(self, expr),
			}
		}
	}
	let mut f = Finder {
		param_vars,
		found: false,
	};
	expr.accept(&mut f);
	f.found
}

pub fn collect_pattern_vars(pat: &IrPattern, out: &mut BTreeSet<VarId>) {
	match pat {
		IrPattern::Wildcard | IrPattern::Const(_) | IrPattern::Lit(_) | IrPattern::None => {}
		IrPattern::Bind(v, _) => {
			out.insert(*v);
		}
		IrPattern::At(v, _, inner) => {
			out.insert(*v);
			collect_pattern_vars(inner, out);
		}
		IrPattern::Wrap(inner) | IrPattern::Some(inner) => collect_pattern_vars(inner, out),
		IrPattern::Variant { payloads, .. } => {
			for p in payloads {
				collect_pattern_vars(p, out);
			}
		}
		IrPattern::Record { fields } => {
			for (_, p) in fields {
				collect_pattern_vars(p, out);
			}
		}
	}
}

pub fn block_is_fail(blk: &Block) -> bool {
	blk.stmts
		.iter()
		.any(|s| matches!(s, Stmt::Do(Op::Fail(_))))
}

pub fn block_diverges(blk: &Block) -> bool {
	let Some(last) = blk.stmts.last() else {
		return false;
	};
	match last {
		Stmt::Do(Op::Fail(_)) | Stmt::Break(_) | Stmt::Continue => true,
		Stmt::Do(Op::If {
			then_blk, else_blk, ..
		}) => block_diverges(then_blk) && block_diverges(else_blk),
		Stmt::Do(Op::Match { arms, .. }) => {
			!arms.is_empty() && arms.iter().all(|(_, b)| block_diverges(b))
		}
		_ => false,
	}
}

pub fn repeat_decode_min_size(elab: &Elaborator, codec: &'static str, body: &Block) -> usize {
	let rt = CodecRuntime::new(elab);
	let mut total = 0usize;
	for stmt in &body.stmts {
		let op = match stmt {
			Stmt::Let { op, .. } | Stmt::Do(op) => op,
			_ => continue,
		};
		match op {
			Op::CallDecode { ty, codec: c, .. } if *c == codec => {
				total = total.saturating_add(rt.min_size(codec, *ty));
			}
			Op::WithContext { body: inner, .. } => {
				total = total.saturating_add(repeat_decode_min_size(elab, codec, inner));
			}
			_ => {}
		}
	}
	total
}

/// Collect variables whose byte contents (not just length) are inspected in `root`,
/// so `Mode::Size` captures real bytes for those `CaptureEncode(Bytes)` bindings
/// (e.g. protobuf implicit scalar zero-checks including `-0.0`).
pub fn collect_byte_inspected_vars(root: &Block) -> BTreeSet<VarId> {
	struct Finder(BTreeSet<VarId>);
	impl Finder {
		fn mark(&mut self, e: &IrExpr) {
			match e {
				IrExpr::Var(v) => {
					self.0.insert(*v);
				}
				IrExpr::AsBytes(inner) => self.mark(inner),
				_ => {}
			}
		}
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			match expr {
				IrExpr::AnyNonZero(b)
				| IrExpr::AnyMaskedNonZero { bytes: b, .. }
				| IrExpr::StartsWith { bytes: b, .. } => self.mark(b),
				IrExpr::BytesCmp { lhs, rhs, .. } => {
					self.mark(lhs);
					self.mark(rhs);
				}
				_ => {}
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder(BTreeSet::new());
	root.accept(&mut f);
	f.0
}

pub fn var_used_in_expr(var: VarId, expr: &IrExpr) -> bool {
	struct Finder {
		target: VarId,
		found: bool,
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
	};
	expr.accept(&mut f);
	f.found
}

pub fn var_used_in_stmts_or_expr(var: VarId, stmts: &[Stmt], ret: &IrExpr) -> bool {
	struct Finder {
		target: VarId,
		found: bool,
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
	};
	for s in stmts {
		f.visit_stmt(s);
		if f.found {
			return true;
		}
	}
	ret.accept(&mut f);
	f.found
}

/// Like `var_used_in_stmts_or_expr`, but ignores operands that `Mode::Size` does not emit
/// (`Op::Guard`, `Op::Fail`, `Op::WriteFixed.val`, `Op::WriteBits.val`, `Op::CallEncode.args`).
pub fn var_used_in_size_stmts(var: VarId, stmts: &[Stmt], ret: &IrExpr) -> bool {
	struct Finder {
		target: VarId,
		found: bool,
		in_real_encode: bool,
	}
	impl IrVisitor for Finder {
		fn visit_op(&mut self, op: &Op) {
			if self.found {
				return;
			}
			if self.in_real_encode {
				walk_op(self, op);
				return;
			}
			match op {
				Op::Guard { .. } | Op::Fail(_) | Op::WriteFixed { .. } => {}
				Op::WriteBits { count, .. } => self.visit_expr(count),
				Op::CallEncode { val, .. } => self.visit_expr(val),
				Op::CaptureEncode {
					wire: Wire::Bytes,
					body,
				} => {
					let prev = self.in_real_encode;
					self.in_real_encode = true;
					self.visit_block(body);
					self.in_real_encode = prev;
				}
				_ => walk_op(self, op),
			}
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
		in_real_encode: false,
	};
	for s in stmts {
		f.visit_stmt(s);
		if f.found {
			return true;
		}
	}
	ret.accept(&mut f);
	f.found
}

/// Match `Stmt::Do(Op::CallEncode { ty, codec, val, args })` where `args` is empty and
/// `val` (unwrapping `Number` / `Coerce`) is `IrExpr::Len(IrExpr::Var(buf_var))`.
pub fn match_len_encode_stmt(stmt: &Stmt, buf_var: VarId) -> Option<(TypeId, &'static str)> {
	let Stmt::Do(Op::CallEncode {
		ty,
		codec,
		val,
		args,
	}) = stmt
	else {
		return None;
	};
	if !args.is_empty() {
		return None;
	}
	let mut cur = val;
	loop {
		match cur {
			IrExpr::Number { val: inner, .. } | IrExpr::Coerce { val: inner, .. } => cur = inner,
			IrExpr::Len(inner) if matches!(inner.as_ref(), IrExpr::Var(v) if *v == buf_var) => {
				return Some((*ty, *codec));
			}
			_ => return None,
		}
	}
}

pub fn negate_cmp(op: CmpOp) -> CmpOp {
	match op {
		CmpOp::Eq => CmpOp::Ne,
		CmpOp::Ne => CmpOp::Eq,
		CmpOp::Lt => CmpOp::Ge,
		CmpOp::Le => CmpOp::Gt,
		CmpOp::Gt => CmpOp::Le,
		CmpOp::Ge => CmpOp::Lt,
	}
}

/// True if `expr` can be negated cleanly without wrapping in `!(...)`.
pub fn can_negate_cleanly(expr: &IrExpr) -> bool {
	match expr {
		IrExpr::Not(_) | IrExpr::IntCmp { .. } | IrExpr::IsSome(_) => true,
		IrExpr::And(a, b) => can_negate_cleanly(a) && can_negate_cleanly(b),
		_ => false,
	}
}

/// True if `expr` binds tighter than `&&` / `||` in both Rust and JS, needing no outer parens inside a logical op.
pub fn is_logic_operand(expr: &IrExpr) -> bool {
	matches!(
		expr,
		IrExpr::IntCmp { .. }
			| IrExpr::FloatCmp { .. }
			| IrExpr::Eq(..)
			| IrExpr::BytesCmp { .. }
			| IrExpr::Not(_)
			| IrExpr::IsSome(_)
			| IrExpr::AnyNonZero(_)
			| IrExpr::AnyMaskedNonZero { .. }
			| IrExpr::StartsWith { .. }
			| IrExpr::ListContains { .. }
			| IrExpr::Var(_)
			| IrExpr::Const(_)
			| IrExpr::RecordField { .. }
			| IrExpr::TupleGet { .. }
	)
}
