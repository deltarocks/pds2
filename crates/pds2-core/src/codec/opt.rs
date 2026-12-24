use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::analysis::{
	collect_multi_use_vars, negate_cmp, var_used_in_expr, var_used_in_stmts_or_expr,
};
use super::ir::{
	Block, CodecError, CodecIr, ConstructKind, IntBinOp, IrConst, IrExpr, IrPattern, IrVisitor, Op,
	Stmt, VarId, walk_stmt,
};

#[derive(Clone, Default)]
struct OptEnv {
	consts: BTreeMap<VarId, IrConst>,
	aliases: BTreeMap<VarId, VarId>,
	exprs: BTreeMap<VarId, IrExpr>,
	reused: Option<Rc<BTreeSet<VarId>>>,
}

impl OptEnv {
	fn inlines(&self, var: VarId, e: &IrExpr, mut_vars: &BTreeSet<VarId>) -> bool {
		(self.reused.as_ref()).is_some_and(|reused| {
			(is_free_expr(e) || is_pure_expr(e) && !reused.contains(&var))
				&& !mut_vars.iter().any(|v| var_used_in_expr(*v, e))
		})
	}
}

pub fn inline_pure(blk: &mut Block) {
	let env = OptEnv {
		reused: Some(Rc::new(collect_multi_use_vars(blk))),
		..OptEnv::default()
	};
	let muts = collect_mut_vars(blk);
	opt_block(blk, &env, &muts);
}

/// Run algebraic, constant-folding, copy-propagation, and dead-code simplifications on `CodecIr`.
/// Every transformation is semantics-preserving across Rust, TypeScript, Lean, and the IR interpreter.
pub fn optimize(ir: &mut CodecIr) {
	let enc_muts = collect_mut_vars(&ir.encode);
	opt_block(&mut ir.encode, &OptEnv::default(), &enc_muts);
	let dec_muts = collect_mut_vars(&ir.decode);
	opt_block(&mut ir.decode, &OptEnv::default(), &dec_muts);
}

fn collect_mut_vars(blk: &Block) -> BTreeSet<VarId> {
	struct Finder(BTreeSet<VarId>);
	impl IrVisitor for Finder {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			if let Stmt::LetMut { var, .. } = stmt {
				self.0.insert(*var);
			}
			walk_stmt(self, stmt);
		}
	}
	let mut f = Finder(BTreeSet::new());
	f.visit_block(blk);
	f.0
}

fn opt_block(blk: &mut Block, outer: &OptEnv, mut_vars: &BTreeSet<VarId>) {
	let mut env = outer.clone();
	let mut out = Vec::with_capacity(blk.stmts.len());

	for mut stmt in std::mem::take(&mut blk.stmts) {
		match &mut stmt {
			Stmt::Let { var, op, .. } => {
				opt_op(op, &env, mut_vars);
				if env.reused.is_some()
					&& let Op::WithContext { body, .. }
					| Op::If {
						cond: IrExpr::Const(IrConst::Bool(true)),
						then_blk: body,
						..
					} = op
				{
					out.append(&mut body.stmts);
					*op = Op::Eval(std::mem::replace(&mut body.ret, IrExpr::Const(IrConst::Unit)));
				}
				if let Op::Eval(e) = op
					&& env.inlines(*var, e, mut_vars)
				{
					env.exprs.insert(*var, e.clone());
					continue;
				}
				if let Op::Eval(IrExpr::Const(c @ (IrConst::Int(_) | IrConst::Bool(_)))) = op {
					env.consts.insert(*var, c.clone());
					continue;
				}
				if let Op::Eval(IrExpr::Var(src)) = op
					&& !mut_vars.contains(src)
				{
					env.aliases.insert(*var, *src);
					continue;
				}
				out.push(stmt);
			}
			Stmt::LetMut { init, .. } => {
				opt_expr(init, &env, mut_vars);
				out.push(stmt);
			}
			Stmt::Assign { val, .. } => {
				opt_expr(val, &env, mut_vars);
				out.push(stmt);
			}
			Stmt::Break(expr) => {
				opt_expr(expr, &env, mut_vars);
				out.push(stmt);
			}
			Stmt::Continue => out.push(stmt),
			Stmt::Do(op) => {
				opt_op(op, &env, mut_vars);
				match op {
					Op::Eval(IrExpr::Const(IrConst::Unit)) => continue,
					Op::Guard {
						cond: IrExpr::Const(IrConst::Bool(true)),
						..
					} => continue,
					Op::Guard {
						cond: IrExpr::Const(IrConst::Bool(false)),
						err,
					} => {
						let err = err.clone();
						out.push(Stmt::Do(Op::Fail(err)));
						continue;
					}
					Op::If {
						cond: IrExpr::Const(IrConst::Bool(true)),
						then_blk,
						..
					} => {
						out.extend(std::mem::take(&mut then_blk.stmts));
						continue;
					}
					Op::If {
						cond: IrExpr::Const(IrConst::Bool(false)),
						else_blk,
						..
					} => {
						out.extend(std::mem::take(&mut else_blk.stmts));
						continue;
					}
					Op::Repeat {
						count: IrExpr::Const(IrConst::Int(n)),
						..
					} if *n <= 0 => continue,
					Op::WriteBytes(IrExpr::Const(IrConst::Bytes(bs))) if bs.is_empty() => continue,
					Op::WriteZeroBits(IrExpr::Const(IrConst::Int(0)))
					| Op::SkipBits(IrExpr::Const(IrConst::Int(0))) => continue,
					_ => out.push(stmt),
				}
			}
		}
	}

	opt_expr(&mut blk.ret, &env, mut_vars);

	// Backward dead-binding elimination (to fixpoint) for unused pure `Stmt::Let` and `Stmt::LetMut`.
	loop {
		let mut changed = false;
		let mut i = out.len();
		while i > 0 {
			i -= 1;
			match &out[i] {
				Stmt::Let {
					var,
					op: Op::Eval(e),
					..
				} if is_pure_expr(e)
					&& !var_used_in_stmts_or_expr(*var, &out[i + 1..], &blk.ret) =>
				{
					out.remove(i);
					changed = true;
				}
				Stmt::LetMut { var, init, .. }
					if is_pure_expr(init)
						&& !var_used_in_stmts_or_expr(*var, &out[i + 1..], &blk.ret)
						&& all_assigns_pure(*var, &out[i + 1..]) =>
				{
					let dead = *var;
					remove_assigns(dead, &mut out[i + 1..]);
					out.remove(i);
					changed = true;
				}
				_ => {}
			}
		}
		if !changed {
			break;
		}
	}

	out.retain(|s| !matches!(s, Stmt::Do(Op::Eval(IrExpr::Const(IrConst::Unit)))));
	blk.stmts = out;
}

fn opt_op(op: &mut Op, env: &OptEnv, mut_vars: &BTreeSet<VarId>) {
	match op {
		Op::Eval(e)
		| Op::WriteBytes(e)
		| Op::WriteZeroBits(e)
		| Op::SkipBits(e)
		| Op::ReadBytes(e)
		| Op::Utf8Decode(e)
		| Op::ReadBits(e) => opt_expr(e, env, mut_vars),
		Op::WriteFixed { val, .. } => opt_expr(val, env, mut_vars),
		Op::WriteBits { val, count } => {
			opt_expr(val, env, mut_vars);
			opt_expr(count, env, mut_vars);
		}
		Op::WriteCsn1Padding { extra_bits } => {
			if let Some(e) = extra_bits {
				opt_expr(e, env, mut_vars);
			}
		}
		Op::If {
			cond,
			then_blk,
			else_blk,
		} => {
			opt_expr(cond, env, mut_vars);
			opt_block(then_blk, env, mut_vars);
			opt_block(else_blk, env, mut_vars);
		}
		Op::Match { scrutinee, arms } => {
			opt_expr(scrutinee, env, mut_vars);
			for (pat, blk) in arms {
				opt_pattern(pat, env, mut_vars);
				opt_block(blk, env, mut_vars);
			}
		}
		Op::ForEach { list, body, .. } => {
			opt_expr(list, env, mut_vars);
			opt_block(body, env, mut_vars);
		}
		Op::Repeat { count, body, .. } => {
			opt_expr(count, env, mut_vars);
			opt_block(body, env, mut_vars);
		}
		Op::While { cond, body } => {
			opt_expr(cond, env, mut_vars);
			opt_block(body, env, mut_vars);
		}
		Op::Loop { body }
		| Op::WithContext { body, .. }
		| Op::CaptureEncode { body, .. }
		| Op::MeasureWriteLen { body }
		| Op::MeasureRead { body }
		| Op::TryCommit { body }
		| Op::PeekAndConsume { body, .. } => opt_block(body, env, mut_vars),
		Op::SubInput { len, body } => {
			opt_expr(len, env, mut_vars);
			opt_block(body, env, mut_vars);
		}
		Op::DecodeFrom { buf, body, .. } => {
			opt_expr(buf, env, mut_vars);
			opt_block(body, env, mut_vars);
		}
		Op::Fail(err) => opt_error(err, env, mut_vars),
		Op::Guard { cond, err } => {
			opt_expr(cond, env, mut_vars);
			opt_error(err, env, mut_vars);
		}
		Op::MapErr { body, new_err, .. } => {
			opt_block(body, env, mut_vars);
			opt_error(new_err, env, mut_vars);
		}
		Op::CallEncode { val, args, .. } => {
			opt_expr(val, env, mut_vars);
			for (_, e) in args {
				opt_expr(e, env, mut_vars);
			}
		}
		Op::CallDecode { args, .. } => {
			for (_, e) in args {
				opt_expr(e, env, mut_vars);
			}
		}
		Op::CheckPart { args, part, .. } => {
			for (_, e) in args {
				opt_expr(e, env, mut_vars);
			}
			opt_expr(part, env, mut_vars);
		}
		Op::Extern { args, .. } => {
			for e in args {
				opt_expr(e, env, mut_vars);
			}
		}
		Op::NoteSkip(_)
		| Op::Remaining
		| Op::ReadRestBytes
		| Op::ReadFixed { .. }
		| Op::ReadRestBits
		| Op::WriteBitPattern(_)
		| Op::ChooseBitPattern(_) => {}
	}
}

fn opt_error(err: &mut CodecError, env: &OptEnv, mut_vars: &BTreeSet<VarId>) {
	match err {
		CodecError::Runtime { fields, .. } => {
			for (_, e) in fields {
				opt_expr(e, env, mut_vars);
			}
		}
		CodecError::Thrown { value, .. } => {
			if let Some(e) = value {
				opt_expr(e, env, mut_vars);
			}
		}
		CodecError::VirtualFieldMismatch { got, expected, .. } => {
			opt_expr(got, env, mut_vars);
			opt_expr(expected, env, mut_vars);
		}
		CodecError::Message(_) => {}
	}
}

fn opt_pattern(pat: &mut IrPattern, env: &OptEnv, mut_vars: &BTreeSet<VarId>) {
	match pat {
		IrPattern::Lit(e) => opt_expr(e, env, mut_vars),
		IrPattern::At(_, _, inner) | IrPattern::Wrap(inner) | IrPattern::Some(inner) => {
			opt_pattern(inner, env, mut_vars);
		}
		IrPattern::Variant { payloads, .. } => {
			for p in payloads {
				opt_pattern(p, env, mut_vars);
			}
		}
		IrPattern::Record { fields } => {
			for (_, p) in fields {
				opt_pattern(p, env, mut_vars);
			}
		}
		IrPattern::Wildcard | IrPattern::Bind(..) | IrPattern::Const(_) | IrPattern::None => {}
	}
}

fn opt_expr(expr: &mut IrExpr, env: &OptEnv, mut_vars: &BTreeSet<VarId>) {
	// 1. Substitute immutable scalar constants and var aliases, and recurse into children first.
	match expr {
		IrExpr::Var(v) => {
			if let Some(c) = env.consts.get(v) {
				*expr = IrExpr::Const(c.clone());
			} else if let Some(src) = env.aliases.get(v) {
				*expr = IrExpr::Var(*src);
			} else if let Some(e) = env.exprs.get(v) {
				*expr = e.clone();
			}
			return;
		}
		IrExpr::Param(_) | IrExpr::SelfVal | IrExpr::Const(_) => return,
		IrExpr::Construct { kind, .. } => match kind {
			ConstructKind::Literal(e)
			| ConstructKind::Wrap(e)
			| ConstructKind::ListExpr(e) => opt_expr(e, env, mut_vars),
			ConstructKind::Record(fs) | ConstructKind::SparseRecord(fs) => {
				for (_, e) in fs {
					opt_expr(e, env, mut_vars);
				}
			}
			ConstructKind::Variant(_, ps) | ConstructKind::List(ps) => {
				for e in ps {
					opt_expr(e, env, mut_vars);
				}
			}
		},
		IrExpr::Number { val: e, .. }
		| IrExpr::FloatVal { val: e, .. }
		| IrExpr::StringVal { val: e, .. }
		| IrExpr::BytesVal { val: e, .. }
		| IrExpr::BoolVal { val: e, .. }
		| IrExpr::RecordField { base: e, .. }
		| IrExpr::OptRecordField { base: e, .. }
		| IrExpr::Unwrap(e)
		| IrExpr::AsInt(e)
		| IrExpr::AsFloat(e)
		| IrExpr::AsBool(e)
		| IrExpr::AsBytes(e)
		| IrExpr::AsString(e)
		| IrExpr::AsList(e)
		| IrExpr::WrapScalar { val: e, .. }
		| IrExpr::Coerce { val: e, .. }
		| IrExpr::FloatToInt(e)
		| IrExpr::IntToFloat(e)
		| IrExpr::IntNeg(e)
		| IrExpr::SignExtend { val: e, .. }
		| IrExpr::MaskBits { val: e, .. }
		| IrExpr::Not(e)
		| IrExpr::Len(e)
		| IrExpr::AnyNonZero(e)
		| IrExpr::AnyMaskedNonZero { bytes: e, .. }
		| IrExpr::ZeroBytes(e)
		| IrExpr::TupleGet { tuple: e, .. }
		| IrExpr::Some(e)
		| IrExpr::IsSome(e)
		| IrExpr::Utf8Encode(e)
		| IrExpr::BitsToBytes(e)
		| IrExpr::BytesToBits(e)
		| IrExpr::PdsList(e) => opt_expr(e, env, mut_vars),
		IrExpr::VirtualCall { base, body, .. } => {
			opt_expr(base, env, mut_vars);
			opt_expr(body, env, mut_vars);
		}
		IrExpr::FloatBin { lhs, rhs, .. }
		| IrExpr::FloatCmp { lhs, rhs, .. }
		| IrExpr::IntBin { lhs, rhs, .. }
		| IrExpr::IntCmp { lhs, rhs, .. }
		| IrExpr::BytesCmp { lhs, rhs, .. }
		| IrExpr::Eq(lhs, rhs)
		| IrExpr::And(lhs, rhs)
		| IrExpr::Or(lhs, rhs)
		| IrExpr::Concat(lhs, rhs)
		| IrExpr::Index {
			target: lhs,
			index: rhs,
		}
		| IrExpr::StartsWith {
			bytes: lhs,
			prefix: rhs,
		}
		| IrExpr::ListPush {
			list: lhs,
			item: rhs,
		}
		| IrExpr::ListContains {
			list: lhs,
			item: rhs,
		}
		| IrExpr::UnwrapOr {
			opt: lhs,
			default: rhs,
		} => {
			opt_expr(lhs, env, mut_vars);
			opt_expr(rhs, env, mut_vars);
		}
		IrExpr::Cond {
			cond,
			then_val,
			else_val,
		} => {
			opt_expr(cond, env, mut_vars);
			opt_expr(then_val, env, mut_vars);
			opt_expr(else_val, env, mut_vars);
		}
		IrExpr::Slice { target, start, end } => {
			opt_expr(target, env, mut_vars);
			opt_expr(start, env, mut_vars);
			opt_expr(end, env, mut_vars);
		}
		IrExpr::WithByteAt { bytes, index, val } => {
			opt_expr(bytes, env, mut_vars);
			opt_expr(index, env, mut_vars);
			opt_expr(val, env, mut_vars);
		}
		IrExpr::MakeList { items, .. } | IrExpr::Tuple(items) => {
			for item in items {
				opt_expr(item, env, mut_vars);
			}
		}
		IrExpr::MatchExpr { scrutinee, arms } => {
			opt_expr(scrutinee, env, mut_vars);
			for (pat, rhs) in arms {
				opt_pattern(pat, env, mut_vars);
				opt_expr(rhs, env, mut_vars);
			}
		}
		IrExpr::LetExpr { var, val, body, .. } => {
			opt_expr(val, env, mut_vars);
			if let IrExpr::Const(c @ (IrConst::Int(_) | IrConst::Bool(_))) = val.as_ref() {
				let mut inner = env.clone();
				inner.consts.insert(*var, c.clone());
				opt_expr(body, &inner, mut_vars);
				*expr = std::mem::replace(body.as_mut(), IrExpr::Const(IrConst::Unit));
				return;
			}
			if let IrExpr::Var(src) = val.as_ref()
				&& !mut_vars.contains(src)
			{
				let mut inner = env.clone();
				inner.aliases.insert(*var, *src);
				opt_expr(body, &inner, mut_vars);
				*expr = std::mem::replace(body.as_mut(), IrExpr::Const(IrConst::Unit));
				return;
			}
			opt_expr(body, env, mut_vars);
		}
	}

	// 2. Apply algebraic & constant-folding rewrites bottom-up.
	let taken = std::mem::replace(expr, IrExpr::Const(IrConst::Unit));
	*expr = simplify_expr(taken);
}

fn simplify_expr(expr: IrExpr) -> IrExpr {
	match expr {
		// Unwrap redundant casts around integer / bool constants and primitives.
		IrExpr::AsInt(inner) => match *inner {
			IrExpr::Const(IrConst::Int(n)) => IrExpr::Const(IrConst::Int(n)),
			IrExpr::Const(IrConst::Bool(b)) => IrExpr::Const(IrConst::Int(i128::from(b))),
			IrExpr::Const(IrConst::Pds(ref cv)) => match cv.unwrap_transparent().as_int() {
				Some(n) => IrExpr::Const(IrConst::Int(n)),
				None => IrExpr::AsInt(inner),
			},
			IrExpr::AsInt(x) => IrExpr::AsInt(x),
			other => IrExpr::AsInt(Box::new(other)),
		},
		IrExpr::AsBool(inner) => match *inner {
			IrExpr::Const(IrConst::Bool(b)) => IrExpr::Const(IrConst::Bool(b)),
			IrExpr::BoolVal { val, .. } => *val,
			IrExpr::AsBool(x) => IrExpr::AsBool(x),
			e @ (IrExpr::IntCmp { .. }
			| IrExpr::FloatCmp { .. }
			| IrExpr::BytesCmp { .. }
			| IrExpr::Eq(..)
			| IrExpr::And(..)
			| IrExpr::Or(..)
			| IrExpr::Not(..)
			| IrExpr::IsSome(..)
			| IrExpr::StartsWith { .. }
			| IrExpr::AnyNonZero(..)
			| IrExpr::AnyMaskedNonZero { .. }
			| IrExpr::ListContains { .. }) => e,
			other => IrExpr::AsBool(Box::new(other)),
		},

		// Boolean simplifications.
		IrExpr::Not(inner) => match *inner {
			IrExpr::Const(IrConst::Bool(b)) => IrExpr::Const(IrConst::Bool(!b)),
			IrExpr::Not(x) => *x,
			IrExpr::IntCmp { op, lhs, rhs } => IrExpr::IntCmp {
				op: negate_cmp(op),
				lhs,
				rhs,
			},
			other => IrExpr::Not(Box::new(other)),
		},
		IrExpr::And(lhs, rhs) => match (*lhs, *rhs) {
			(IrExpr::Const(IrConst::Bool(true)), r) => r,
			(l, IrExpr::Const(IrConst::Bool(true))) => l,
			(IrExpr::Const(IrConst::Bool(false)), _) => IrExpr::Const(IrConst::Bool(false)),
			(l, IrExpr::Const(IrConst::Bool(false))) if is_pure_expr(&l) => {
				IrExpr::Const(IrConst::Bool(false))
			}
			(l, r) => IrExpr::And(Box::new(l), Box::new(r)),
		},
		IrExpr::Or(lhs, rhs) => match (*lhs, *rhs) {
			(IrExpr::Const(IrConst::Bool(false)), r) => r,
			(l, IrExpr::Const(IrConst::Bool(false))) => l,
			(IrExpr::Const(IrConst::Bool(true)), _) => IrExpr::Const(IrConst::Bool(true)),
			(l, IrExpr::Const(IrConst::Bool(true))) if is_pure_expr(&l) => {
				IrExpr::Const(IrConst::Bool(true))
			}
			(l, r) => IrExpr::Or(Box::new(l), Box::new(r)),
		},
		IrExpr::Cond {
			cond,
			then_val,
			else_val,
		} => match *cond {
			IrExpr::Const(IrConst::Bool(true)) => *then_val,
			IrExpr::Const(IrConst::Bool(false)) => *else_val,
			other => IrExpr::Cond {
				cond: Box::new(other),
				then_val,
				else_val,
			},
		},

		// Integer algebraic identities and constant folding.
		IrExpr::IntBin { op, lhs, rhs } => {
			if let (IrExpr::Const(IrConst::Int(a)), IrExpr::Const(IrConst::Int(b))) =
				(lhs.as_ref(), rhs.as_ref())
				&& let Some(folded) = eval_int_bin(op, *a, *b)
			{
				return IrExpr::Const(IrConst::Int(folded));
			}
			match (op, lhs.as_ref(), rhs.as_ref()) {
				(
					IntBinOp::Add | IntBinOp::Sub | IntBinOp::BitOr | IntBinOp::BitXor
					| IntBinOp::Shl | IntBinOp::Shr,
					_,
					IrExpr::Const(IrConst::Int(0)),
				) => *lhs,
				(
					IntBinOp::Add | IntBinOp::BitOr | IntBinOp::BitXor,
					IrExpr::Const(IrConst::Int(0)),
					_,
				) => *rhs,
				(
					IntBinOp::Mul | IntBinOp::Div | IntBinOp::NextMultipleOf | IntBinOp::DivCeil,
					_,
					IrExpr::Const(IrConst::Int(1)),
				) => *lhs,
				(IntBinOp::Mul, IrExpr::Const(IrConst::Int(1)), _) => *rhs,
				(IntBinOp::Mul | IntBinOp::BitAnd, _, IrExpr::Const(IrConst::Int(0)))
					if is_pure_expr(&lhs) =>
				{
					IrExpr::Const(IrConst::Int(0))
				}
				(IntBinOp::Mul | IntBinOp::BitAnd, IrExpr::Const(IrConst::Int(0)), _)
					if is_pure_expr(&rhs) =>
				{
					IrExpr::Const(IrConst::Int(0))
				}
				_ => IrExpr::IntBin { op, lhs, rhs },
			}
		}
		IrExpr::IntNeg(inner) => match *inner {
			IrExpr::Const(IrConst::Int(a)) if a != i128::MIN => IrExpr::Const(IrConst::Int(-a)),
			IrExpr::IntNeg(x) => *x,
			other => IrExpr::IntNeg(Box::new(other)),
		},
		IrExpr::MaskBits { val, bits } => {
			if let IrExpr::Const(IrConst::Int(a)) = val.as_ref()
				&& bits < 128
			{
				let mask = (1u128 << bits) - 1;
				return IrExpr::Const(IrConst::Int(((*a as u128) & mask) as i128));
			}
			IrExpr::MaskBits { val, bits }
		}
		IrExpr::SignExtend { val, bits } => {
			if let IrExpr::Const(IrConst::Int(a)) = val.as_ref()
				&& (1..=128).contains(&bits)
			{
				let shift = 128 - bits;
				return IrExpr::Const(IrConst::Int((a << shift) >> shift));
			}
			IrExpr::SignExtend { val, bits }
		}
		IrExpr::IntCmp { op, lhs, rhs } => {
			if let (IrExpr::Const(IrConst::Int(a)), IrExpr::Const(IrConst::Int(b))) =
				(lhs.as_ref(), rhs.as_ref())
			{
				return IrExpr::Const(IrConst::Bool(op.eval_ord(a.cmp(b))));
			}
			IrExpr::IntCmp { op, lhs, rhs }
		}
		IrExpr::Len(inner) => match inner.as_ref() {
			IrExpr::Const(IrConst::Bytes(bs)) => IrExpr::Const(IrConst::Int(bs.len() as i128)),
			IrExpr::Const(IrConst::Bits(bs)) => IrExpr::Const(IrConst::Int(bs.len() as i128)),
			IrExpr::Const(IrConst::String(s)) => IrExpr::Const(IrConst::Int(s.len() as i128)),
			_ => IrExpr::Len(inner),
		},
		IrExpr::TupleGet { tuple, index } => match *tuple {
			IrExpr::Tuple(mut items)
				if index < items.len() && items.iter().all(is_pure_expr) =>
			{
				items.swap_remove(index)
			}
			other => IrExpr::TupleGet {
				tuple: Box::new(other),
				index,
			},
		},
		IrExpr::ZeroBytes(len) => match len.as_ref() {
			IrExpr::Const(IrConst::Int(0)) => IrExpr::Const(IrConst::Bytes(Vec::new())),
			_ => IrExpr::ZeroBytes(len),
		},
		other => other,
	}
}

fn eval_int_bin(op: IntBinOp, a: i128, b: i128) -> Option<i128> {
	match op {
		IntBinOp::Add => a.checked_add(b),
		IntBinOp::Sub => a.checked_sub(b),
		IntBinOp::Mul => a.checked_mul(b),
		IntBinOp::Div => (b != 0).then(|| a.checked_div(b)).flatten(),
		IntBinOp::Rem => (b != 0).then(|| a.checked_rem(b)).flatten(),
		IntBinOp::BitAnd => Some(a & b),
		IntBinOp::BitOr => Some(a | b),
		IntBinOp::BitXor => Some(a ^ b),
		IntBinOp::Shl => {
			if (0..128).contains(&b) {
				let res = a.wrapping_shl(b as u32);
				((res >> (b as u32)) == a).then_some(res)
			} else {
				None
			}
		}
		IntBinOp::Shr => (0..128).contains(&b).then(|| a >> (b as u32)),
		IntBinOp::NextMultipleOf => {
			if a >= 0 && b > 0 {
				let q = a.checked_add(b - 1)?.checked_div(b)?;
				q.checked_mul(b)
			} else {
				None
			}
		}
		IntBinOp::DivCeil => {
			if a >= 0 && b > 0 {
				a.checked_add(b - 1)?.checked_div(b)
			} else {
				None
			}
		}
	}
}

/// Conservative purity check: expressions that cannot panic or perform IO.
pub fn is_pure_expr(e: &IrExpr) -> bool {
	match e {
		IrExpr::Var(_) | IrExpr::Param(_) | IrExpr::SelfVal | IrExpr::Const(_) => true,
		IrExpr::Unwrap(x)
		| IrExpr::AsInt(x)
		| IrExpr::AsFloat(x)
		| IrExpr::AsBool(x)
		| IrExpr::AsBytes(x)
		| IrExpr::AsString(x)
		| IrExpr::AsList(x)
		| IrExpr::Not(x)
		| IrExpr::Len(x)
		| IrExpr::IntNeg(x)
		| IrExpr::Number { val: x, .. }
		| IrExpr::FloatVal { val: x, .. }
		| IrExpr::BoolVal { val: x, .. }
		| IrExpr::WrapScalar { val: x, .. }
		| IrExpr::Coerce { val: x, .. }
		| IrExpr::MaskBits { val: x, .. }
		| IrExpr::SignExtend { val: x, .. }
		| IrExpr::RecordField { base: x, .. }
		| IrExpr::OptRecordField { base: x, .. }
		| IrExpr::TupleGet { tuple: x, .. }
		| IrExpr::Some(x)
		| IrExpr::IsSome(x) => is_pure_expr(x),
		IrExpr::IntBin { op, lhs, rhs } => {
			!matches!(op, IntBinOp::Div | IntBinOp::Rem | IntBinOp::DivCeil | IntBinOp::NextMultipleOf)
				&& is_pure_expr(lhs)
				&& is_pure_expr(rhs)
		}
		IrExpr::IntCmp { lhs, rhs, .. }
		| IrExpr::And(lhs, rhs)
		| IrExpr::Or(lhs, rhs)
		| IrExpr::Eq(lhs, rhs) => is_pure_expr(lhs) && is_pure_expr(rhs),
		IrExpr::Tuple(items) => items.iter().all(is_pure_expr),
		IrExpr::StringVal { val: x, .. }
		| IrExpr::BytesVal { val: x, .. }
		| IrExpr::PdsList(x)
		| IrExpr::BitsToBytes(x)
		| IrExpr::BytesToBits(x)
		| IrExpr::Utf8Encode(x)
		| IrExpr::IntToFloat(x) => is_pure_expr(x),
		IrExpr::VirtualCall { base, body, .. } => is_pure_expr(base) && is_pure_expr(body),
		IrExpr::Cond {
			cond,
			then_val,
			else_val,
		} => is_pure_expr(cond) && is_pure_expr(then_val) && is_pure_expr(else_val),
		IrExpr::MatchExpr { scrutinee, arms } => {
			is_pure_expr(scrutinee) && arms.iter().all(|(_, e)| is_pure_expr(e))
		}
		IrExpr::Construct { kind, .. } => match kind {
			ConstructKind::Literal(x) | ConstructKind::Wrap(x) | ConstructKind::ListExpr(x) => {
				is_pure_expr(x)
			}
			ConstructKind::Record(fields) | ConstructKind::SparseRecord(fields) => {
				fields.iter().all(|(_, e)| is_pure_expr(e))
			}
			ConstructKind::Variant(_, items) | ConstructKind::List(items) => {
				items.iter().all(is_pure_expr)
			}
		},
		_ => false,
	}
}

fn is_free_expr(e: &IrExpr) -> bool {
	match e {
		IrExpr::Var(_) | IrExpr::Param(_) | IrExpr::SelfVal => true,
		IrExpr::Unwrap(x)
		| IrExpr::AsInt(x)
		| IrExpr::AsFloat(x)
		| IrExpr::AsBool(x)
		| IrExpr::AsBytes(x)
		| IrExpr::AsString(x)
		| IrExpr::AsList(x)
		| IrExpr::Len(x)
		| IrExpr::RecordField { base: x, .. }
		| IrExpr::TupleGet { tuple: x, .. } => is_free_expr(x),
		_ => false,
	}
}

fn all_assigns_pure(target: VarId, stmts: &[Stmt]) -> bool {
	struct Checker {
		target: VarId,
		ok: bool,
	}
	impl IrVisitor for Checker {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			if !self.ok {
				return;
			}
			if let Stmt::Assign { var, val } = stmt
				&& *var == self.target
				&& !is_pure_expr(val)
			{
				self.ok = false;
				return;
			}
			walk_stmt(self, stmt);
		}
	}
	let mut c = Checker { target, ok: true };
	for s in stmts {
		c.visit_stmt(s);
		if !c.ok {
			return false;
		}
	}
	true
}

fn remove_assigns(target: VarId, stmts: &mut [Stmt]) {
	for stmt in stmts {
		match stmt {
			Stmt::Assign { var, .. } if *var == target => {
				*stmt = Stmt::Do(Op::Eval(IrExpr::Const(IrConst::Unit)));
			}
			Stmt::Let { op, .. } | Stmt::Do(op) => remove_assigns_op(target, op),
			_ => {}
		}
	}
}

fn remove_assigns_block(target: VarId, blk: &mut Block) {
	blk.stmts
		.retain(|s| !matches!(s, Stmt::Assign { var, .. } if *var == target));
	for stmt in &mut blk.stmts {
		if let Stmt::Let { op, .. } | Stmt::Do(op) = stmt {
			remove_assigns_op(target, op);
		}
	}
}

fn remove_assigns_op(target: VarId, op: &mut Op) {
	match op {
		Op::If {
			then_blk, else_blk, ..
		} => {
			remove_assigns_block(target, then_blk);
			remove_assigns_block(target, else_blk);
		}
		Op::Match { arms, .. } => {
			for (_, blk) in arms {
				remove_assigns_block(target, blk);
			}
		}
		Op::ForEach { body, .. }
		| Op::Repeat { body, .. }
		| Op::While { body, .. }
		| Op::Loop { body }
		| Op::WithContext { body, .. }
		| Op::CaptureEncode { body, .. }
		| Op::MeasureWriteLen { body }
		| Op::MeasureRead { body }
		| Op::SubInput { body, .. }
		| Op::DecodeFrom { body, .. }
		| Op::TryCommit { body }
		| Op::PeekAndConsume { body, .. }
		| Op::MapErr { body, .. } => remove_assigns_block(target, body),
		_ => {}
	}
}
