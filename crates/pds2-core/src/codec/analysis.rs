use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};

use crate::hir::TypeId;
use crate::specializer::expr::Elaborator;
use crate::specializer::{Scalar, Wire};

use super::eval::CodecRuntime;
use super::ir::{
	Block, CmpOp, IrConst, IrExpr, IrPattern, IrVisitor, Op, Stmt, VarId, walk_expr, walk_op,
	walk_stmt,
};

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

fn eval_const_int(expr: &IrExpr, consts: &BTreeMap<VarId, i128>) -> Option<i128> {
	match expr {
		IrExpr::Var(v) => consts.get(v).copied(),
		IrExpr::AsInt(inner) | IrExpr::Unwrap(inner) => eval_const_int(inner, consts),
		other => const_int_of(other),
	}
}

/// Statically compute a sound lower bound on the wire units (bytes or bits)
/// consumed from the outer input stream by decoding `blk`.
pub fn block_min_decode_size(rt: &CodecRuntime, codec: &'static str, blk: &Block) -> usize {
	let mut consts = BTreeMap::new();
	block_min_decode_inner(rt, codec, blk, &mut consts).0
}

fn block_min_decode_inner(
	rt: &CodecRuntime,
	codec: &'static str,
	blk: &Block,
	consts: &mut BTreeMap<VarId, i128>,
) -> (usize, bool) {
	let mut total = 0usize;
	for stmt in &blk.stmts {
		match stmt {
			Stmt::Break(_) | Stmt::Continue => return (total, true),
			Stmt::LetMut { var, .. } | Stmt::Assign { var, .. } => {
				consts.remove(var);
			}
			Stmt::Let { var, op, .. } => {
				if let Op::Eval(e) = op
					&& let Some(n) = eval_const_int(e, consts)
				{
					consts.insert(*var, n);
				}
				let (n, exits) = op_min_decode(rt, codec, op, consts);
				total = total.saturating_add(n);
				if exits {
					return (total, true);
				}
			}
			Stmt::Do(op) => {
				let (n, exits) = op_min_decode(rt, codec, op, consts);
				total = total.saturating_add(n);
				if exits {
					return (total, true);
				}
			}
		}
	}
	(total, false)
}

fn op_min_decode(
	rt: &CodecRuntime,
	codec: &'static str,
	op: &Op,
	consts: &BTreeMap<VarId, i128>,
) -> (usize, bool) {
	match op {
		Op::Fail(_) => (0, true),
		Op::ReadFixed { scalar, .. } => (scalar_byte_width(*scalar).unwrap_or(0), false),
		Op::ReadBytes(n) | Op::ReadBits(n) | Op::SkipBits(n) | Op::SubInput { len: n, .. } => (
			eval_const_int(n, consts)
				.and_then(|v| usize::try_from(v).ok())
				.unwrap_or(0),
			false,
		),
		Op::ChooseBitPattern(pats) => (pats.iter().map(|p| p.len()).min().unwrap_or(0), false),
		Op::CallDecode { ty, codec: c, .. } if *c == codec => (rt.min_size(codec, *ty), false),
		Op::WithContext { body, .. }
		| Op::MapErr { body, .. }
		| Op::MeasureRead { body }
		| Op::TryCommit { body } => block_min_decode_inner(rt, codec, body, &mut consts.clone()),
		Op::If {
			cond,
			then_blk,
			else_blk,
		} => match cond {
			IrExpr::Const(IrConst::Bool(true)) => {
				block_min_decode_inner(rt, codec, then_blk, &mut consts.clone())
			}
			IrExpr::Const(IrConst::Bool(false)) => {
				block_min_decode_inner(rt, codec, else_blk, &mut consts.clone())
			}
			_ => {
				let (tn, te) = block_min_decode_inner(rt, codec, then_blk, &mut consts.clone());
				let (en, ee) = block_min_decode_inner(rt, codec, else_blk, &mut consts.clone());
				(tn.min(en), te || ee)
			}
		},
		Op::Match { arms, .. } => {
			if arms.is_empty() {
				return (0, true);
			}
			let mut min = usize::MAX;
			let mut any_exit = false;
			for (_, b) in arms {
				let (n, e) = block_min_decode_inner(rt, codec, b, &mut consts.clone());
				min = min.min(n);
				any_exit |= e;
			}
			(min, any_exit)
		}
		Op::Loop { body } => {
			let (n, _) = block_min_decode_inner(rt, codec, body, &mut consts.clone());
			(n, false)
		}
		Op::Repeat { count, body, .. } => {
			let Some(n) = eval_const_int(count, consts).and_then(|v| usize::try_from(v).ok())
			else {
				return (0, false);
			};
			if n == 0 {
				return (0, false);
			}
			let (body_n, exits) = block_min_decode_inner(rt, codec, body, &mut consts.clone());
			if exits {
				(body_n, false)
			} else {
				(n.saturating_mul(body_n), false)
			}
		}
		_ => (0, false),
	}
}

pub fn repeat_decode_min_size(elab: &Elaborator, codec: &'static str, body: &Block) -> usize {
	block_min_decode_size(&CodecRuntime::new(elab), codec, body)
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

pub fn const_int_of(expr: &IrExpr) -> Option<i128> {
	match expr {
		IrExpr::Const(IrConst::Int(n)) => Some(*n),
		IrExpr::Const(IrConst::Pds(cv)) => cv.unwrap_transparent().as_int(),
		IrExpr::AsInt(inner) | IrExpr::Unwrap(inner) => const_int_of(inner),
		_ => None,
	}
}

pub fn scalar_byte_width(s: Scalar) -> Result<usize> {
	Ok(match s {
		Scalar::I8 | Scalar::U8 | Scalar::Bool => 1,
		Scalar::I16 | Scalar::U16 => 2,
		Scalar::I32 | Scalar::U32 | Scalar::F32 => 4,
		Scalar::I64 | Scalar::U64 | Scalar::F64 => 8,
		other => bail!("no fixed byte width for {other:?}"),
	})
}

pub fn block_calls_bits_codec(blk: &Block) -> bool {
	struct Finder(bool);
	impl IrVisitor for Finder {
		fn visit_op(&mut self, op: &Op) {
			if self.0 {
				return;
			}
			match op {
				Op::CallEncode { codec: "bits", .. }
				| Op::CallDecode { codec: "bits", .. }
				| Op::WriteBitPattern(_)
				| Op::ChooseBitPattern(_)
				| Op::WriteCsn1Padding { .. }
				| Op::WriteZeroBits(_)
				| Op::SkipBits(_)
				| Op::ReadRestBits => {
					self.0 = true;
				}
				_ => walk_op(self, op),
			}
		}
	}
	let mut f = Finder(false);
	blk.accept(&mut f);
	f.0
}

pub fn collect_multi_use_vars(root: &Block) -> BTreeSet<VarId> {
	struct Counter {
		counts: BTreeMap<VarId, usize>,
		in_loop_depth: usize,
		decl_depth: BTreeMap<VarId, usize>,
		multi: BTreeSet<VarId>,
	}
	impl IrVisitor for Counter {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			match stmt {
				Stmt::Let { var, op, .. } => {
					self.visit_op(op);
					self.decl_depth.insert(*var, self.in_loop_depth);
				}
				Stmt::LetMut { var, init, .. } => {
					self.visit_expr(init);
					self.decl_depth.insert(*var, self.in_loop_depth);
				}
				Stmt::Assign { var, val } => {
					// `x = ListPush { list: Var(x), item }` lowers to `x.push(item)`, which doesn't move `x`.
					if let IrExpr::ListPush { list, item } = val
						&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
					{
						self.visit_expr(item);
						return;
					}
					self.visit_expr(val);
				}
				_ => walk_stmt(self, stmt),
			}
		}
		fn visit_op(&mut self, op: &Op) {
			match op {
				Op::ForEach {
					list,
					item,
					index,
					body,
					..
				} => {
					self.visit_expr(list);
					self.in_loop_depth += 1;
					self.decl_depth.insert(*item, self.in_loop_depth);
					self.decl_depth.insert(*index, self.in_loop_depth);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::Repeat { count, index, body } => {
					self.visit_expr(count);
					self.in_loop_depth += 1;
					self.decl_depth.insert(*index, self.in_loop_depth);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::While { cond, body } => {
					self.in_loop_depth += 1;
					self.visit_expr(cond);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::Loop { body } => {
					self.in_loop_depth += 1;
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::PeekAndConsume { rest_var, body } => {
					self.decl_depth.insert(*rest_var, self.in_loop_depth);
					self.visit_block(body);
				}
				_ => walk_op(self, op),
			}
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			match expr {
				IrExpr::Var(v) => {
					let c = self.counts.entry(*v).or_insert(0);
					*c += 1;
					if *c >= 2
						|| self
							.decl_depth
							.get(v)
							.is_some_and(|&d| d < self.in_loop_depth)
					{
						self.multi.insert(*v);
					}
				}
				IrExpr::LetExpr { var, val, body, .. } => {
					self.visit_expr(val);
					self.decl_depth.insert(*var, self.in_loop_depth);
					self.visit_expr(body);
				}
				_ => walk_expr(self, expr),
			}
		}
	}
	let mut c = Counter {
		counts: BTreeMap::new(),
		in_loop_depth: 0,
		decl_depth: BTreeMap::new(),
		multi: BTreeSet::new(),
	};
	root.accept(&mut c);
	c.multi
}
