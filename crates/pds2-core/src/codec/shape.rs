use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Ident;
use crate::generator::common::scalar_of;
use crate::hir::TypeId;
use crate::mir::{ConstVal, TypeKind};
use crate::specializer::{Scalar, Wire};
use crate::struct_ir::{SparseField, StructIr, resolve_struct_ir};

use super::analysis::const_int_of;
use super::eval::CodecRuntime;
use super::ir::{
	Block, CmpOp, CodecIr, ConstructKind, Endian, IntBinOp, IrConst, IrExpr, IrPattern, IrType, IrVisitor,
	Op, Stmt, VarId, walk_block, walk_expr,
};
use super::opt::inline_pure;

/// The IR as Rust and TypeScript are written from it: the meaning of the reference IR, without the
/// steps only the evaluator and Lean need.
pub fn shaped(ir: &CodecIr, sir: &StructIr) -> CodecIr {
	let mut ir = ir.clone();
	sink_tag(&mut ir.encode);
	collapse_defaults(&mut ir.decode, sir);
	each_block(&mut ir.decode, &mut |blk| {
		(blk.stmts).retain(|s| !matches!(s, Stmt::Do(Op::CheckPart { .. })));
	});
	for blk in [&mut ir.encode, &mut ir.decode] {
		drop_unread(blk);
		inline_pure(blk);
		each_block(blk, &mut |blk| {
			for stmt in &mut blk.stmts {
				if let Stmt::Let { op, .. } | Stmt::Do(op) = stmt {
					match_chain(op);
				}
			}
		});
		let mut next = next_var(blk);
		each_block(blk, &mut |blk| name_repeated(blk, &mut next));
	}
	ir
}

/// The tag of a union is written by the arm of every variant, which mostly knows it.
fn sink_tag(blk: &mut Block) {
	let Some((Stmt::Do(Op::Match { scrutinee, arms }), before)) = blk.stmts.split_last() else {
		return;
	};
	let (tag, write) = match before {
		[
			Stmt::Let {
				var,
				ty,
				name,
				op: Op::Eval(tag),
			},
			Stmt::Do(write @ Op::CallEncode { .. }),
		] => (Some((*var, ty, name, tag)), write),
		[Stmt::Do(write @ Op::CallEncode { .. })] => (None, write),
		_ => return,
	};
	let Op::CallEncode { val, .. } = write else {
		return;
	};
	let Some(computed) = tag.map_or_else(|| tag_of(val), |(_, _, _, tag)| tag_of(tag)) else {
		return;
	};
	if !matches!(scrutinee, IrExpr::SelfVal) {
		return;
	}
	let sunk = (arms.iter())
		.map(|(pat, blk)| {
			let IrPattern::Variant { name, payloads } = pat else {
				return None;
			};
			let (known, value) = computed.iter().find_map(|(pat, value)| match pat {
				IrPattern::Variant { name: of, payloads } if of == name => Some((payloads, value)),
				_ => None,
			})?;
			if known.len() != payloads.len() {
				return None;
			}
			let mut stmts = Vec::new();
			let mut merged = Vec::new();
			for (known, payload) in known.iter().zip(payloads) {
				merged.push(match (known, payload) {
					(IrPattern::Wildcard, payload) => payload.clone(),
					(known @ IrPattern::Bind(..), IrPattern::Wildcard) => known.clone(),
					(IrPattern::Bind(var, ty), IrPattern::Bind(same, _)) => {
						stmts.push(Stmt::Let {
							var: *var,
							name: "tag".to_owned(),
							ty: ty.clone(),
							op: Op::Eval(IrExpr::Var(*same)),
						});
						payload.clone()
					}
					_ => return None,
				});
			}
			let mut write = write.clone();
			match tag {
				Some((var, ty, name, _)) if count_reads(var, &blk.stmts, &blk.ret) > 0 => stmts.push(Stmt::Let {
					var,
					name: name.clone(),
					ty: ty.clone(),
					op: Op::Eval(value.clone()),
				}),
				_ => {
					if let Op::CallEncode { val, .. } = &mut write {
						set_tag(val, value);
					}
				}
			}
			stmts.push(Stmt::Do(write));
			stmts.extend(blk.stmts.iter().cloned());
			let pat = IrPattern::Variant {
				name: name.clone(),
				payloads: merged,
			};
			Some((pat, Block {
				stmts,
				ret: blk.ret.clone(),
			}))
		})
		.collect::<Option<Vec<_>>>();
	if let Some(arms) = sunk {
		blk.stmts = vec![Stmt::Do(Op::Match {
			scrutinee: IrExpr::SelfVal,
			arms,
		})];
	}
}

fn tag_of(e: &IrExpr) -> Option<&[(IrPattern, IrExpr)]> {
	match e {
		IrExpr::Coerce { val, .. } | IrExpr::Number { val, .. } | IrExpr::AsInt(val) => tag_of(val),
		IrExpr::VirtualCall { base, body, .. } if matches!(base.as_ref(), IrExpr::SelfVal) => {
			match body.as_ref() {
				IrExpr::MatchExpr { scrutinee, arms }
					if matches!(scrutinee.as_ref(), IrExpr::SelfVal) =>
				{
					Some(arms)
				}
				_ => None,
			}
		}
		_ => None,
	}
}

fn set_tag(e: &mut IrExpr, tag: &IrExpr) {
	match e {
		IrExpr::Coerce { val, .. } | IrExpr::Number { val, .. } | IrExpr::AsInt(val) => {
			set_tag(val, tag);
		}
		e => *e = tag.clone(),
	}
}

/// How many bytes a constant takes.
pub fn constant_len(rt: &CodecRuntime, codec: &'static str, val: &IrExpr) -> Option<usize> {
	if rt.elab.reg.codec_wire(codec) != Wire::Bytes {
		return None;
	}
	match val {
		IrExpr::Coerce { val, ty } => match val.as_ref() {
			IrExpr::Const(IrConst::Pds(cv)) => {
				let mut cv = cv.clone();
				cv.ty = Some(*ty);
				Some(rt.encode_val(codec, &cv).ok()?.len())
			}
			_ => None,
		},
		IrExpr::Const(IrConst::Pds(cv)) => Some(rt.encode_val(codec, cv).ok()?.len()),
		_ => None,
	}
}

fn next_var(blk: &Block) -> u32 {
	struct Last(u32);
	impl IrVisitor for Last {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			if let Stmt::Let { var, .. } | Stmt::LetMut { var, .. } = stmt {
				self.0 = self.0.max(var.0);
			}
			super::ir::walk_stmt(self, stmt);
		}
		fn visit_op(&mut self, op: &Op) {
			match op {
				Op::ForEach { item, index, .. } => self.0 = self.0.max(item.0).max(index.0),
				Op::Repeat { index, .. } => self.0 = self.0.max(index.0),
				Op::PeekAndConsume { rest_var, .. } => self.0 = self.0.max(rest_var.0),
				_ => {}
			}
			super::ir::walk_op(self, op);
		}
		fn visit_pattern(&mut self, pat: &IrPattern) {
			if let IrPattern::Bind(var, _) | IrPattern::At(var, ..) = pat {
				self.0 = self.0.max(var.0);
			}
			super::ir::walk_pattern(self, pat);
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			if let IrExpr::LetExpr { var, .. } = expr {
				self.0 = self.0.max(var.0);
			}
			walk_expr(self, expr);
		}
	}
	let mut last = Last(0);
	last.visit_block(blk);
	last.0 + 1
}

/// The type a value is built as.
fn built_type(e: &IrExpr) -> Option<IrType> {
	match e {
		IrExpr::Construct { ty, .. } => Some(IrType::Pds(*ty)),
		IrExpr::MatchExpr { arms, .. } => arms.iter().find_map(|(_, e)| built_type(e)),
		_ => None,
	}
}

/// The text of a value, the same however variables bound inside of it are numbered.
fn shape_text(e: &IrExpr) -> String {
	struct Bound(Vec<VarId>);
	impl IrVisitor for Bound {
		fn visit_pattern(&mut self, pat: &IrPattern) {
			if let IrPattern::Bind(var, _) | IrPattern::At(var, ..) = pat {
				self.0.push(*var);
			}
			super::ir::walk_pattern(self, pat);
		}
	}
	let mut bound = Bound(Vec::new());
	bound.visit_expr(e);
	let mut text = format!("{e:?}");
	for (i, var) in bound.0.iter().enumerate() {
		text = text.replace(&format!("{var:?}"), &format!("bound {i}"));
	}
	text
}

/// The values a statement builds by a match before anything inside of it runs.
fn built_values(stmt: &mut Stmt) -> Vec<&mut IrExpr> {
	fn collect<'e>(e: &'e mut IrExpr, out: &mut Vec<&'e mut IrExpr>) {
		if matches!(e, IrExpr::MatchExpr { .. }) {
			if built_type(e).is_some() {
				out.push(e);
			}
			return;
		}
		match e {
			IrExpr::VirtualCall { base: e, .. } | IrExpr::Coerce { val: e, .. } | IrExpr::Not(e) => {
				collect(e, out);
			}
			IrExpr::Eq(a, b) | IrExpr::And(a, b) | IrExpr::Or(a, b) => {
				collect(a, out);
				collect(b, out);
			}
			_ => {}
		}
	}
	let mut out = Vec::new();
	match stmt {
		Stmt::Do(Op::CallEncode { val, args, .. }) => {
			collect(val, &mut out);
			for (_, e) in args {
				collect(e, &mut out);
			}
		}
		Stmt::Do(Op::Guard { cond, .. }) => collect(cond, &mut out),
		_ => {}
	}
	out
}

/// Values built by a match several statements need are built once.
fn name_repeated(blk: &mut Block, next: &mut u32) {
	if (blk.stmts.iter()).any(|s| matches!(s, Stmt::Assign { .. })) {
		return;
	}
	let mut i = 0;
	while i < blk.stmts.len() {
		let first = (built_values(&mut blk.stmts[i]).into_iter())
			.map(|e| (shape_text(e), e.clone()))
			.collect::<Vec<_>>();
		for (text, value) in first {
			let mut same: Vec<_> = (blk.stmts[i..].iter_mut())
				.flat_map(built_values)
				.filter(|e| shape_text(e) == text)
				.collect();
			if same.len() < 2 {
				continue;
			}
			let var = VarId(*next);
			*next += 1;
			for e in &mut same {
				**e = IrExpr::Var(var);
			}
			let ty = built_type(&value).expect("only built values are found");
			blk.stmts.insert(
				i,
				Stmt::Let {
					var,
					name: "value".to_owned(),
					ty,
					op: Op::Eval(value),
				},
			);
			i += 1;
		}
		i += 1;
	}
}

fn op_blocks(op: &mut Op) -> Vec<&mut Block> {
	match op {
		Op::If {
			then_blk, else_blk, ..
		} => vec![then_blk, else_blk],
		Op::Match { arms, .. } => arms.iter_mut().map(|(_, b)| b).collect(),
		Op::ForEach { body, .. }
		| Op::Repeat { body, .. }
		| Op::While { body, .. }
		| Op::Loop { body }
		| Op::MapErr { body, .. }
		| Op::WithContext { body, .. }
		| Op::SubInput { body, .. }
		| Op::CaptureEncode { body, .. }
		| Op::DecodeFrom { body, .. }
		| Op::MeasureWriteLen { body }
		| Op::MeasureRead { body }
		| Op::TryCommit { body }
		| Op::PeekAndConsume { body, .. } => vec![body],
		_ => vec![],
	}
}

pub fn each_block(blk: &mut Block, f: &mut impl FnMut(&mut Block)) {
	for stmt in &mut blk.stmts {
		if let Stmt::Let { op, .. } | Stmt::Do(op) = stmt {
			for inner in op_blocks(op) {
				each_block(inner, f);
			}
		}
	}
	f(blk);
}

/// Reading the default of a field which is always there sets it to that default.
fn collapse_defaults(blk: &mut Block, sir: &StructIr) {
	let IrExpr::Construct {
		kind: ConstructKind::SparseRecord(entries),
		..
	} = &blk.ret
	else {
		return;
	};
	let direct: BTreeSet<VarId> = entries
		.iter()
		.filter(|(n, _)| {
			matches!(
				sir.ty.find_sparse_field(n),
				Some(SparseField::Direct { default: Some(_), .. })
			)
		})
		.filter_map(|(_, e)| match e {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		})
		.collect();
	each_block(blk, &mut |blk| {
		for stmt in &mut blk.stmts {
			let Stmt::Do(Op::If {
				then_blk, else_blk, ..
			}) = stmt
			else {
				continue;
			};
			if let (
				[Stmt::Assign {
					var,
					val: IrExpr::Const(IrConst::None(_)),
				}],
				[set @ Stmt::Assign { var: also, .. }],
			) = (then_blk.stmts.as_slice(), else_blk.stmts.as_slice())
				&& var == also && direct.contains(var)
			{
				*stmt = set.clone();
			}
		}
	});
}

struct Reads {
	tuple: VarId,
	whole: bool,
	items: BTreeSet<usize>,
}

impl IrVisitor for Reads {
	fn visit_expr(&mut self, expr: &IrExpr) {
		match expr {
			IrExpr::TupleGet { tuple, index }
				if matches!(tuple.as_ref(), IrExpr::Var(v) if *v == self.tuple) =>
			{
				self.items.insert(*index);
			}
			IrExpr::Var(v) if *v == self.tuple => self.whole = true,
			_ => walk_expr(self, expr),
		}
	}
}

fn reads(tuple: VarId, stmts: &[Stmt], ret: &IrExpr) -> Reads {
	let mut reads = Reads {
		tuple,
		whole: false,
		items: BTreeSet::new(),
	};
	for stmt in stmts {
		reads.visit_stmt(stmt);
	}
	reads.visit_expr(ret);
	reads
}

fn drop_unread(blk: &mut Block) {
	each_block(blk, &mut |blk| {
		for i in 0..blk.stmts.len() {
			let (head, rest) = blk.stmts.split_at_mut(i + 1);
			let Stmt::Let { var, op, .. } = &mut head[i] else {
				continue;
			};
			let reads = reads(*var, rest, &blk.ret);
			if reads.whole {
				continue;
			}
			match op {
				Op::MeasureRead { body } if !reads.items.contains(&1) => {
					let mut body = std::mem::replace(body, Block::empty());
					let value = std::mem::replace(&mut body.ret, IrExpr::Const(IrConst::Unit));
					body.ret = IrExpr::Tuple(vec![value, IrExpr::Const(IrConst::Unit)]);
					*op = Op::WithContext {
						label: String::new(),
						body,
					};
				}
				Op::SubInput { body, .. } | Op::MapErr { body, .. } => {
					if let IrExpr::Tuple(items) = &mut body.ret {
						for (index, item) in items.iter_mut().enumerate() {
							if !reads.items.contains(&index) {
								*item = IrExpr::Const(IrConst::Unit);
							}
						}
					}
				}
				_ => {}
			}
		}
	});
}

fn scalar_const(cv: &ConstVal) -> bool {
	use crate::mir::Value;
	matches!(
		cv.unwrap_transparent().as_value(),
		Some(Value::Signed(_) | Value::Unsigned(_) | Value::Bool(_) | Value::String(_))
	)
}

fn const_arm(op: &Op) -> Option<(&IrExpr, &IrConst)> {
	let Op::If {
		cond: IrExpr::Eq(a, b),
		..
	} = op
	else {
		return None;
	};
	match (a.as_ref(), b.as_ref()) {
		(IrExpr::Const(_), _) => None,
		(on, IrExpr::Const(c @ IrConst::Pds(cv))) if scalar_const(cv) => Some((on, c)),
		_ => None,
	}
}

fn same_place(a: &IrExpr, b: &IrExpr) -> bool {
	match (a, b) {
		(IrExpr::Var(a), IrExpr::Var(b)) => a == b,
		(IrExpr::Param(a), IrExpr::Param(b)) => a == b,
		(IrExpr::SelfVal, IrExpr::SelfVal) => true,
		(
			IrExpr::RecordField { base: a, field: f },
			IrExpr::RecordField { base: b, field: g },
		) => f == g && same_place(a, b),
		_ => false,
	}
}

/// What a block which only names the value of one operation returns.
pub fn tail_op(blk: &Block) -> Option<&Op> {
	match (blk.stmts.as_slice(), &blk.ret) {
		([Stmt::Let { var, op, .. }], IrExpr::Var(ret)) if var == ret => Some(op),
		([Stmt::Do(op)], IrExpr::Const(IrConst::Unit)) => Some(op),
		_ => None,
	}
}

fn match_chain(op: &mut Op) {
	let Some((on, _)) = const_arm(op) else {
		return;
	};
	let on = on.clone();
	let mut arms = Vec::new();
	let mut cur: Op = op.clone();
	let rest = loop {
		let next = const_arm(&cur)
			.filter(|(place, _)| same_place(place, &on))
			.map(|(_, c)| c.clone());
		let Op::If {
			then_blk, else_blk, ..
		} = cur
		else {
			unreachable!("only a comparison continues the chain");
		};
		let Some(c) = next else {
			unreachable!("only a comparison continues the chain");
		};
		arms.push((IrPattern::Const(c), then_blk));
		match tail_op(&else_blk) {
			Some(op) if const_arm(op).is_some_and(|(place, _)| same_place(place, &on)) => {
				cur = op.clone();
			}
			Some(Op::Match { scrutinee, arms: more })
				if same_place(scrutinee, &on)
					&& (more.iter()).all(|(p, _)| {
						matches!(p, IrPattern::Wildcard)
							|| matches!(p, IrPattern::Const(IrConst::Pds(cv)) if scalar_const(cv))
					}) =>
			{
				arms.extend(more.iter().cloned());
				break None;
			}
			_ => break Some(else_blk),
		}
	};
	if let Some(rest) = rest {
		arms.push((IrPattern::Wildcard, rest));
	}
	*op = Op::Match {
		scrutinee: on,
		arms,
	};
}

/// `loop { if nothing is left { break } .. }`
pub fn until_empty(body: &Block) -> Option<&[Stmt]> {
	let [
		Stmt::Let {
			var: left,
			op: Op::Remaining,
			..
		},
		Stmt::Do(Op::If {
			cond: IrExpr::IntCmp {
				op: CmpOp::Eq,
				lhs,
				rhs,
			},
			then_blk,
			else_blk,
		}),
		rest @ ..,
	] = body.stmts.as_slice()
	else {
		return None;
	};
	let exits = matches!(then_blk.stmts.as_slice(), [Stmt::Break(IrExpr::Const(IrConst::Unit))]);
	(matches!(lhs.as_ref(), IrExpr::Var(v) if v == left)
		&& const_int_of(rhs) == Some(0)
		&& exits && else_blk.stmts.is_empty())
	.then_some(rest)
}

/// `let mut items = []; repeat count { ..; items.push(item) }`
pub struct ListRead<'i> {
	pub items: VarId,
	pub count: &'i IrExpr,
	pub index: VarId,
	pub read: &'i [Stmt],
	pub item: &'i IrExpr,
}

pub fn list_read<'i>(init: &'i Stmt, repeat: &'i Stmt) -> Option<ListRead<'i>> {
	let Stmt::LetMut {
		var: items,
		init: IrExpr::Const(IrConst::EmptyList(_)),
		..
	} = init
	else {
		return None;
	};
	let Stmt::Do(Op::Repeat { count, index, body }) = repeat else {
		return None;
	};
	let (last, read) = body.stmts.split_last()?;
	let Stmt::Assign {
		var,
		val: IrExpr::ListPush { list, item },
	} = last
	else {
		return None;
	};
	(var == items && matches!(list.as_ref(), IrExpr::Var(v) if v == items)).then_some(ListRead {
		items: *items,
		count,
		index: *index,
		read,
		item,
	})
}

/// The keys and entries of a map read one after another.
pub struct MapRead<'i> {
	pub entries: VarId,
	pub count: &'i IrExpr,
	pub key: &'i Stmt,
	pub duplicate: &'i super::ir::CodecError,
	pub value: &'i [Stmt],
	pub pair: (&'i IrExpr, &'i IrExpr),
}

pub fn map_read(stmts: &[Stmt]) -> Option<MapRead<'_>> {
	let [
		Stmt::LetMut { var: keys, .. },
		entries @ Stmt::LetMut { .. },
		repeat,
		..,
	] = stmts
	else {
		return None;
	};
	let list = list_read(entries, repeat)?;
	let [
		key @ Stmt::Let { .. },
		Stmt::Do(Op::Guard {
			cond: IrExpr::Not(seen),
			err,
		}),
		Stmt::Assign {
			var: pushed,
			val: IrExpr::ListPush { .. },
		},
		value @ ..,
	] = list.read
	else {
		return None;
	};
	let IrExpr::Tuple(pair) = list.item else {
		return None;
	};
	let [k, v] = pair.as_slice() else {
		return None;
	};
	(pushed == keys
		&& matches!(seen.as_ref(), IrExpr::ListContains { list, .. }
			if matches!(list.as_ref(), IrExpr::Var(v) if v == keys)))
	.then_some(MapRead {
		entries: list.items,
		count: list.count,
		key,
		duplicate: err,
		value,
		pair: (k, v),
	})
}

/// Entries written in order, each key checked against those before it.
pub fn map_write(body: &Block) -> Option<(&Block, &[Stmt])> {
	let [
		Stmt::Let {
			var: bytes,
			op: Op::CaptureEncode {
				wire: Wire::Bytes,
				body: key,
			},
			..
		},
		Stmt::Do(Op::Guard {
			cond: IrExpr::Not(seen),
			..
		}),
		Stmt::Assign {
			val: IrExpr::ListPush { .. },
			..
		},
		Stmt::Do(Op::WriteBytes(IrExpr::Var(written))),
		value @ ..,
	] = body.stmts.as_slice()
	else {
		return None;
	};
	(written == bytes && matches!(seen.as_ref(), IrExpr::ListContains { .. })).then_some((key, value))
}

#[derive(Clone, Copy)]
pub struct Called<'i> {
	pub ty: TypeId,
	pub nominal: Option<TypeId>,
	pub codec: &'static str,
	pub args: &'i [(Ident, IrExpr)],
}

/// A block which reads one value of another type and returns it.
pub fn only_decodes(blk: &Block) -> Option<Called<'_>> {
	match tail_op(blk)? {
		Op::CallDecode {
			ty,
			nominal,
			codec,
			args,
		} => Some(Called {
			ty: *ty,
			nominal: *nominal,
			codec,
			args,
		}),
		_ => None,
	}
}

/// A block which writes one value of another type.
pub fn only_encodes(blk: &Block) -> Option<(Called<'_>, &IrExpr)> {
	match blk.stmts.as_slice() {
		[
			Stmt::Do(Op::CallEncode {
				ty,
				codec,
				val,
				args,
			}),
		] => Some((
			Called {
				ty: *ty,
				nominal: None,
				codec,
				args,
			},
			val,
		)),
		_ => None,
	}
}

pub enum Crossing<'i> {
	BitsInBytes {
		octets: Option<i128>,
		inner: Called<'i>,
	},
	BytesInBits {
		inner: Called<'i>,
	},
}

pub fn decode_crossing(blk: &Block) -> Option<Crossing<'_>> {
	let decoded = |op: &'_ Op| -> bool {
		matches!(op, Op::DecodeFrom { body, .. } if only_decodes(body).is_some())
	};
	fn inner(op: &Op) -> Option<(Wire, Called<'_>)> {
		match op {
			Op::DecodeFrom { wire, body, .. } => Some((*wire, only_decodes(body)?)),
			_ => None,
		}
	}
	match blk.stmts.as_slice() {
		[
			Stmt::Let {
				op: Op::ReadBytes(n),
				..
			},
			Stmt::Let {
				op: Op::MapErr { body, .. },
				..
			},
		] => {
			let [Stmt::Let { op, .. }] = body.stmts.as_slice() else {
				return None;
			};
			let (wire, inner) = inner(op)?;
			(wire == Wire::Bits).then_some(Crossing::BitsInBytes {
				octets: Some(const_int_of(n)?),
				inner,
			})
		}
		[
			Stmt::Let {
				op: Op::PeekAndConsume { body, .. },
				..
			},
		] => {
			let op = body.stmts.iter().find_map(|s| match s {
				Stmt::Let { op, .. } if decoded(op) => Some(op),
				_ => None,
			})?;
			let (wire, inner) = inner(op)?;
			Some(match wire {
				Wire::Bits => Crossing::BitsInBytes {
					octets: None,
					inner,
				},
				Wire::Bytes => Crossing::BytesInBits { inner },
			})
		}
		_ => None,
	}
}

pub fn encode_crossing(blk: &Block) -> Option<(Crossing<'_>, &IrExpr)> {
	let [
		Stmt::Let {
			var,
			op: Op::CaptureEncode { wire, body },
			..
		},
		rest @ ..,
	] = blk.stmts.as_slice()
	else {
		return None;
	};
	let (inner, val) = only_encodes(body)?;
	let whole = |e: &IrExpr| {
		matches!(e, IrExpr::BitsToBytes(b) if matches!(b.as_ref(), IrExpr::Var(v) if v == var))
	};
	let octets = match (wire, rest) {
		(Wire::Bytes, [Stmt::Do(Op::Repeat { body, .. })])
			if matches!(body.stmts.as_slice(), [Stmt::Do(Op::WriteBits { .. })]) =>
		{
			return Some((Crossing::BytesInBits { inner }, val));
		}
		(Wire::Bits, [Stmt::Do(Op::WriteBytes(e))]) if whole(e) && inner.codec == "bits" => None,
		(Wire::Bits, [.., Stmt::Do(Op::Guard { cond, .. }), _, Stmt::Do(Op::WriteBytes(_))]) => {
			let IrExpr::IntCmp {
				op: CmpOp::Le, rhs, ..
			} = cond
			else {
				return None;
			};
			Some(const_int_of(rhs)? / 8)
		}
		_ => return None,
	};
	Some((Crossing::BitsInBytes { octets, inner }, val))
}

/// Bits of constant widths, which fill whole bytes.
pub fn packed_widths(blk: &Block, bits: impl Fn(&Op) -> Option<&IrExpr>) -> Option<Vec<u32>> {
	let mut widths = Vec::new();
	for stmt in &blk.stmts {
		let (Stmt::Do(op) | Stmt::Let { op, .. }) = stmt else {
			return None;
		};
		match op {
			Op::Guard { .. } | Op::Eval(_) => {}
			op => widths.push(u32::try_from(const_int_of(bits(op)?)?).ok()?),
		}
	}
	let total: u32 = widths.iter().sum();
	(total > 0 && total <= 128 && total.is_multiple_of(8)).then_some(widths)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedScalar {
	pub scalar: Scalar,
	pub endian: Endian,
	pub bytes: usize,
}

/// A type whose bytes are those of its number.
pub fn fixed_scalar(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<FixedScalar> {
	fixed_write(rt, id, codec).filter(|fixed| fixed.scalar.is_number())
}

/// A type whose bytes are those of its number or flag.
pub fn fixed_write(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<FixedScalar> {
	let ir = rt.lower(id, codec).ok()?;
	match ir.encode.stmts.as_slice() {
		[
			Stmt::Do(Op::WriteFixed {
				scalar,
				endian,
				val: IrExpr::AsInt(v) | IrExpr::AsFloat(v),
			}),
		] if matches!(v.as_ref(), IrExpr::SelfVal) => Some(FixedScalar {
			scalar: *scalar,
			endian: *endian,
			bytes: super::analysis::scalar_byte_width(*scalar).ok()?,
		}),
		_ => None,
	}
}

/// A field of a record which is nothing but its fields.
#[derive(Clone)]
pub struct Part {
	pub name: Ident,
	pub ty: TypeId,
	pub nominal: Option<TypeId>,
	pub codec: &'static str,
}

impl Part {
	/// The value of the field in a record.
	pub fn of(&self, base: &IrExpr) -> IrExpr {
		let base = match base {
			IrExpr::Coerce { val, .. } => val.as_ref(),
			base => base,
		};
		IrExpr::Coerce {
			val: Box::new(IrExpr::RecordField {
				base: Box::new(base.clone()),
				field: self.name.clone(),
			}),
			ty: self.nominal.unwrap_or(self.ty),
		}
	}
}

/// Fields of a record which is written and read as them, one after another.
pub fn parts(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<Vec<Part>> {
	let ir = rt.lower(id, codec).ok()?;
	let IrExpr::Construct {
		kind: ConstructKind::Record(fields),
		..
	} = &ir.decode.ret
	else {
		return None;
	};
	let [encode, decode] = [&ir.encode.stmts, &ir.decode.stmts];
	if encode.len() != fields.len() || decode.len() != fields.len() || fields.is_empty() {
		return None;
	}
	(encode.iter().zip(decode).zip(fields))
		.map(|((write, read), (name, value))| {
			let Stmt::Let {
				var,
				op: Op::CallDecode {
					ty,
					nominal,
					codec,
					args,
				},
				..
			} = read
			else {
				return None;
			};
			let Stmt::Do(Op::CallEncode {
				ty: to,
				codec: by,
				val: IrExpr::Coerce { val, .. },
				args: given,
			}) = write
			else {
				return None;
			};
			let same = matches!(value, IrExpr::Var(v) if v == var)
				&& matches!(val.as_ref(), IrExpr::RecordField { base, field }
					if field == name && matches!(base.as_ref(), IrExpr::SelfVal))
				&& to == ty && by == codec
				&& args.is_empty() && given.is_empty();
			same.then(|| Part {
				name: name.clone(),
				ty: *ty,
				nominal: *nominal,
				codec,
			})
		})
		.collect()
}

/// How many scalars a record may have to be written out where it is used.
const SHORT: usize = 4;

/// Fields of a record which has a few scalars and nothing else, such as a vector.
pub fn short(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<Vec<Part>> {
	fn scalars(rt: &CodecRuntime, id: TypeId, codec: &'static str, left: usize) -> Option<usize> {
		if scalar_of(rt.elab.types, rt.elab.resolve(id)).is_some_and(|s| s.is_number() || s == Scalar::Bool) {
			return Some(1);
		}
		let parts = parts(rt, id, codec)?;
		if parts.len() > left {
			return None;
		}
		parts.iter().map(|part| scalars(rt, part.ty, part.codec, left)).sum()
	}
	let parts = parts(rt, id, codec)?;
	(scalars(rt, id, codec, SHORT)? <= SHORT).then_some(parts)
}

/// The bytes or bits a value always takes.
pub fn constant_size(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<usize> {
	let id = rt.elab.resolve(id);
	if rt.elab.types.is_void(id) {
		return Some(0);
	}
	if let Some(known) = rt.constants.borrow().get(&(id, codec)) {
		return *known;
	}
	rt.constants.borrow_mut().insert((id, codec), None);
	let size = rt.lower(id, codec).ok().and_then(|ir| {
		let written = (rt.elab.reg.codec_wire(codec) == Wire::Bytes)
			.then(|| constant_block(rt, &ir.encode))
			.flatten();
		written.or_else(|| read_size(rt, &ir.decode))
	});
	rt.constants.borrow_mut().insert((id, codec), size);
	size
}

fn constant_block(rt: &CodecRuntime, blk: &Block) -> Option<usize> {
	let mut total = 0;
	let mut packed: BTreeMap<VarId, usize> = BTreeMap::new();
	for stmt in &blk.stmts {
		total += match stmt {
			Stmt::Let {
				var,
				op: Op::CaptureEncode {
					wire: Wire::Bits,
					body,
				},
				..
			} => {
				let widths = packed_widths(body, |op| match op {
					Op::WriteBits { count, .. } => Some(count),
					_ => None,
				})?;
				let bits: u32 = widths.iter().sum();
				packed.insert(*var, (bits as usize).div_ceil(8));
				0
			}
			Stmt::Let {
				op: Op::Eval(_), ..
			}
			| Stmt::Do(Op::Eval(_) | Op::Guard { .. }) => 0,
			Stmt::Do(Op::WriteFixed { scalar, .. }) => {
				super::analysis::scalar_byte_width(*scalar).ok()?
			}
			Stmt::Do(Op::WriteBytes(IrExpr::BitsToBytes(bits))) => match bits.as_ref() {
				IrExpr::Var(v) => *packed.get(v)?,
				_ => return None,
			},
			Stmt::Do(Op::CallEncode { ty, codec, .. }) => constant_size(rt, *ty, codec)?,
			_ => return None,
		};
	}
	Some(total)
}

/// What a block always reads.
fn read_size(rt: &CodecRuntime, blk: &Block) -> Option<usize> {
	match decode_crossing(blk) {
		Some(Crossing::BitsInBytes { octets: Some(n), .. }) => usize::try_from(n).ok(),
		Some(Crossing::BitsInBytes { octets: None, inner }) => {
			Some(constant_size(rt, inner.ty, inner.codec)?.div_ceil(8))
		}
		Some(Crossing::BytesInBits { inner }) => Some(constant_size(rt, inner.ty, inner.codec)? * 8),
		None => match block_reads_size(rt, blk)? {
			Read::Always(n) => Some(n),
			Read::Fails => None,
		},
	}
}

#[derive(Clone, Copy, PartialEq)]
enum Read {
	Always(usize),
	Fails,
}

fn block_reads_size(rt: &CodecRuntime, blk: &Block) -> Option<Read> {
	let mut total = 0;
	for stmt in &blk.stmts {
		let op = match stmt {
			Stmt::Let { op, .. } | Stmt::Do(op) => op,
			Stmt::LetMut { .. } | Stmt::Assign { .. } => continue,
			Stmt::Break(_) | Stmt::Continue => return None,
		};
		match op_reads_size(rt, op)? {
			Read::Always(n) => total += n,
			Read::Fails => return Some(Read::Fails),
		}
	}
	Some(Read::Always(total))
}

fn op_reads_size(rt: &CodecRuntime, op: &Op) -> Option<Read> {
	let of = |n: &IrExpr| usize::try_from(const_int_of(n)?).ok();
	let either = |blocks: &[&Block]| {
		let mut size = Read::Fails;
		for blk in blocks {
			match (size, block_reads_size(rt, blk)?) {
				(_, Read::Fails) => {}
				(Read::Fails, one) => size = one,
				(a, b) if a == b => {}
				_ => return None,
			}
		}
		Some(size)
	};
	Some(Read::Always(match op {
		Op::Eval(_) | Op::Guard { .. } | Op::NoteSkip(_) | Op::DecodeFrom { .. } => 0,
		Op::ReadFixed { scalar, .. } => super::analysis::scalar_byte_width(*scalar).ok()?,
		Op::ReadBytes(n) | Op::ReadBits(n) | Op::SkipBits(n) => of(n)?,
		Op::CallDecode { ty, codec, .. } => constant_size(rt, *ty, codec)?,
		Op::Repeat { count, body, .. } => match block_reads_size(rt, body)? {
			Read::Always(n) => of(count)? * n,
			Read::Fails => return None,
		},
		Op::WithContext { body, .. } | Op::MapErr { body, .. } => return block_reads_size(rt, body),
		Op::Fail(_) => return Some(Read::Fails),
		Op::If {
			then_blk, else_blk, ..
		} => return either(&[then_blk, else_blk]),
		Op::Match { arms, .. } => return either(&arms.iter().map(|(_, blk)| blk).collect::<Vec<_>>()),
		_ => return None,
	}))
}

/// The most bytes and bits which are handled as fixed ones.
const FIXED_BYTES: usize = 256;
const FIXED_BITS: usize = 64;

/// If values can be written to and read from a buffer of their size, without checking what is
/// left of it, by functions which are generated `from_ir`.
pub fn fixable(
	rt: &CodecRuntime,
	id: TypeId,
	codec: &'static str,
	from_ir: &dyn Fn(TypeId, &str) -> bool,
) -> bool {
	let id = rt.elab.resolve(id);
	if let Some(known) = rt.fixable.borrow().get(&(id, codec)) {
		return *known;
	}
	rt.fixable.borrow_mut().insert((id, codec), false);
	let most = match rt.elab.reg.codec_wire(codec) {
		Wire::Bytes => FIXED_BYTES,
		Wire::Bits => FIXED_BITS,
	};
	let found = fixed_write(rt, id, codec).is_some()
		|| from_ir(id, codec)
			&& rt.elab.types[id].params.is_empty()
			&& constant_size(rt, id, codec).is_some_and(|size| (1..=most).contains(&size))
			&& rt.lower(id, codec).is_ok_and(|ir| {
				let sir = resolve_struct_ir(rt.elab.types, rt.elab.reg, id);
				if sir.ty.as_fixed_array().is_some_and(|(_, _, boxed)| boxed) {
					return false;
				}
				let ir = shaped(&ir, &sir);
				let fixed = |inner: &Called| {
					inner.args.is_empty() && inner.nominal.is_none() && fixable(rt, inner.ty, inner.codec, from_ir)
				};
				match (encode_crossing(&ir.encode), decode_crossing(&ir.decode)) {
					(Some((Crossing::BytesInBits { inner }, _)), Some(Crossing::BytesInBits { .. })) => {
						fixed(&inner)
					}
					(Some((Crossing::BitsInBytes { octets, inner }, _)), Some(Crossing::BitsInBytes { .. })) => {
						fixed(&inner)
							&& octets.is_none_or(|n| {
								n <= 8
									&& constant_size(rt, inner.ty, inner.codec)
										.is_some_and(|bits| bits as i128 <= n * 8)
							})
					}
					(None, None) => fixed_block(rt, &ir.encode, from_ir) && fixed_block(rt, &ir.decode, from_ir),
					_ => false,
				}
			});
	rt.fixable.borrow_mut().insert((id, codec), found);
	found
}

fn fixed_block(rt: &CodecRuntime, blk: &Block, from_ir: &dyn Fn(TypeId, &str) -> bool) -> bool {
	let packed = |body: &Block| {
		packed_widths(body, |op| match op {
			Op::WriteBits { count, .. } | Op::ReadBits(count) => Some(count),
			_ => None,
		})
		.is_some()
	};
	blk.stmts.iter().all(|stmt| {
		let op = match stmt {
			Stmt::Let { op, .. } | Stmt::Do(op) => op,
			Stmt::LetMut { .. } | Stmt::Assign { .. } => return true,
			Stmt::Break(_) | Stmt::Continue => return false,
		};
		match op {
			Op::Eval(_)
			| Op::Guard { .. }
			| Op::Fail(_)
			| Op::ReadBytes(_)
			| Op::ReadBits(_)
			| Op::WriteBits { .. }
			| Op::WriteBytes(IrExpr::BitsToBytes(_)) => true,
			Op::CaptureEncode {
				wire: Wire::Bits,
				body,
			}
			| Op::DecodeFrom {
				wire: Wire::Bits,
				body,
				..
			} => packed(body),
			Op::CallEncode { ty, codec, args, .. } | Op::CallDecode { ty, codec, args, .. } => {
				args.is_empty() && fixable(rt, *ty, codec, from_ir)
			}
			Op::ForEach { body, .. } | Op::Repeat { body, .. } => fixed_block(rt, body, from_ir),
			Op::If {
				then_blk, else_blk, ..
			} => fixed_block(rt, then_blk, from_ir) && fixed_block(rt, else_blk, from_ir),
			Op::Match { arms, .. } => arms.iter().all(|(_, blk)| fixed_block(rt, blk, from_ir)),
			_ => false,
		}
	})
}

/// True if a block writes anything.
pub fn writes(blk: &Block) -> bool {
	!(blk.stmts.iter()).all(|s| {
		matches!(
			s,
			Stmt::Assign { .. } | Stmt::Do(Op::Guard { .. } | Op::Fail(_) | Op::Eval(_))
		)
	})
}

/// `let count = read; [count >= 0]` for a count only used as a length.
pub fn length_read(stmts: &[Stmt], ret: &IrExpr) -> Option<usize> {
	let [
		Stmt::Let {
			var,
			op: Op::CallDecode { .. },
			..
		},
		rest @ ..,
	] = stmts
	else {
		return None;
	};
	let is_count = |e: &IrExpr| {
		matches!(e, IrExpr::AsInt(v) if matches!(v.as_ref(), IrExpr::Var(v) if v == var))
	};
	let (taken, rest) = match rest {
		[
			Stmt::Do(Op::Guard {
				cond: IrExpr::IntCmp {
					op: CmpOp::Ge,
					lhs,
					rhs,
				},
				err: super::ir::CodecError::Runtime {
					name: "InvalidLength",
					..
				},
			}),
			rest @ ..,
		] if is_count(lhs) && const_int_of(rhs) == Some(0) => (2, rest),
		rest => (1, rest),
	};
	let lengths = rest
		.iter()
		.filter(|s| {
			matches!(s, Stmt::Let { op: Op::ReadBytes(n), .. } | Stmt::Do(Op::Repeat { count: n, .. })
				if is_count(n))
		})
		.count();
	(lengths > 0 && count_reads(*var, rest, ret) == lengths).then_some(taken)
}

/// `write buf; write zeros up to size`, the size it is filled up to.
pub fn filled_to(var: VarId, stmts: &[Stmt]) -> Option<&IrExpr> {
	let is_buf = |e: &IrExpr| matches!(e, IrExpr::Var(v) if *v == var);
	let mut writes = stmts.iter().filter(|s| !matches!(s, Stmt::Do(Op::Guard { .. })));
	let (Some(Stmt::Do(Op::WriteBytes(buf))), Some(Stmt::Do(Op::WriteBytes(IrExpr::ZeroBytes(n)))), None) =
		(writes.next(), writes.next(), writes.next())
	else {
		return None;
	};
	match n.as_ref() {
		IrExpr::IntBin {
			op: IntBinOp::Sub,
			lhs,
			rhs,
		} if is_buf(buf) && matches!(rhs.as_ref(), IrExpr::Len(e) if is_buf(e)) => Some(lhs),
		_ => None,
	}
}

/// True if reading `id` leaves nothing of its input.
pub fn reads_everything(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	rt.lower(id, codec).is_ok_and(|ir| {
		ir.decode.stmts.iter().any(|s| match s {
			Stmt::Let {
				op: Op::ReadRestBytes,
				..
			} => true,
			Stmt::Do(Op::Loop { body }) => until_empty(body).is_some(),
			_ => false,
		})
	})
}

/// True if values of `id` are read field by field into a value which is already there.
pub fn extends(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	rt.lower(id, codec).is_ok_and(|ir| {
		matches!(
			&ir.decode.ret,
			IrExpr::Construct {
				kind: ConstructKind::SparseRecord(_),
				..
			}
		)
	})
}

pub fn unsigned_varint(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	let is_loop = |ir: &CodecIr| {
		(ir.encode.stmts.iter()).any(|s| matches!(s, Stmt::Do(Op::Loop { .. })))
			&& (ir.encode.stmts.iter()).any(|s| {
				matches!(s, Stmt::LetMut { init, .. } if !mentions(init, |e| matches!(e, IrExpr::IntBin { op: IntBinOp::BitXor, .. })))
			})
	};
	scalar_of(rt.elab.types, rt.elab.resolve(id))
		.is_some_and(|s| matches!(s, Scalar::U32 | Scalar::U64))
		&& rt.lower(id, codec).is_ok_and(|ir| is_loop(&ir))
}

/// Reads an item whose first byte has a flag besides its own bits.
pub struct Flagged<'i> {
	pub flag: i128,
	pub mask: i128,
	pub item: &'i Block,
}

pub fn flagged(op: &Op) -> Option<Flagged<'_>> {
	let Op::PeekAndConsume { rest_var, body } = op else {
		return None;
	};
	let Some((
		Stmt::Let {
			var: decoded,
			op: Op::DecodeFrom {
				wire: Wire::Bytes,
				buf,
				body: item,
			},
			..
		},
		before,
	)) = body.stmts.split_last()
	else {
		return None;
	};
	let mut lets: BTreeMap<VarId, &IrExpr> = BTreeMap::new();
	for stmt in before {
		match stmt {
			Stmt::Let {
				var,
				op: Op::Eval(e),
				..
			} => {
				lets.insert(*var, e);
			}
			Stmt::Do(Op::Guard { .. }) => {}
			_ => return None,
		}
	}
	let named = |e: &'_ IrExpr| match e {
		IrExpr::Var(v) => lets.get(v).copied().cloned().unwrap_or_else(|| e.clone()),
		e => e.clone(),
	};
	let is_first = |e: &IrExpr| {
		matches!(named(e), IrExpr::Index { target, index }
			if matches!(target.as_ref(), IrExpr::Var(v) if v == rest_var)
				&& const_int_of(&index) == Some(0))
	};
	let masked = |e: &IrExpr| match named(e) {
		IrExpr::IntBin {
			op: IntBinOp::BitAnd,
			lhs,
			rhs,
		} if is_first(&lhs) => const_int_of(&rhs),
		_ => None,
	};
	let part = |e: &IrExpr, at: usize| {
		matches!(e, IrExpr::TupleGet { tuple, index }
			if *index == at && matches!(tuple.as_ref(), IrExpr::Var(v) if v == decoded))
	};
	let IrExpr::WithByteAt { bytes, index, val } = named(buf) else {
		return None;
	};
	let IrExpr::Tuple(ret) = &body.ret else {
		return None;
	};
	let [IrExpr::Tuple(read), consumed] = ret.as_slice() else {
		return None;
	};
	let [value, more] = read.as_slice() else {
		return None;
	};
	let IrExpr::IntCmp {
		op: CmpOp::Ne,
		lhs,
		rhs,
	} = named(more)
	else {
		return None;
	};
	let of_rest = matches!(bytes.as_ref(), IrExpr::Var(v) if v == rest_var);
	(of_rest
		&& const_int_of(&index) == Some(0)
		&& const_int_of(&rhs) == Some(0)
		&& part(value, 0)
		&& part(consumed, 1))
	.then_some(Flagged {
		flag: masked(&lhs)?,
		mask: masked(&val)?,
		item,
	})
}

/// Bytes written with bits of their first one set if `cond` holds.
pub struct Marked<'i> {
	pub bytes: VarId,
	/// The variable which the first byte is bound to.
	first: Option<VarId>,
	pub cond: &'i IrExpr,
	pub bits: i128,
}

pub fn marked(e: &IrExpr) -> Option<Marked<'_>> {
	let IrExpr::Cond {
		cond,
		then_val,
		else_val,
	} = e
	else {
		return None;
	};
	let (IrExpr::WithByteAt { bytes, index, val }, IrExpr::Var(plain)) =
		(then_val.as_ref(), else_val.as_ref())
	else {
		return None;
	};
	let IrExpr::IntBin {
		op: IntBinOp::BitOr,
		lhs,
		rhs,
	} = val.as_ref()
	else {
		return None;
	};
	let first = match lhs.as_ref() {
		IrExpr::Var(v) => Some(*v),
		e if is_first(e, *plain) => None,
		_ => return None,
	};
	(const_int_of(index) == Some(0)
		&& matches!(bytes.as_ref(), IrExpr::Var(v) if v == plain))
	.then_some(Marked {
		bytes: *plain,
		first,
		cond,
		bits: const_int_of(rhs)?,
	})
}

/// What is written as far as its size goes: bytes take the same space whatever bits are set.
pub fn sized(ir: &CodecIr) -> CodecIr {
	let mut ir = ir.clone();
	each_block(&mut ir.encode, &mut |blk| {
		let mut first = Vec::new();
		for stmt in &mut blk.stmts {
			if let Stmt::Do(Op::WriteBytes(e)) = stmt
				&& let Some(marked) = marked(e)
			{
				first.push(marked.first);
				*e = IrExpr::Var(marked.bytes);
			}
		}
		if !first.is_empty() {
			(blk.stmts).retain(|s| match s {
				Stmt::Do(Op::Guard { .. }) => false,
				Stmt::Let { var, .. } => !first.contains(&Some(*var)),
				_ => true,
			});
		}
	});
	ir
}

fn is_first(e: &IrExpr, bytes: VarId) -> bool {
	matches!(e, IrExpr::Index { target, index }
		if matches!(target.as_ref(), IrExpr::Var(v) if *v == bytes) && const_int_of(index) == Some(0))
}

pub fn marked_vars(root: &Block) -> BTreeSet<VarId> {
	struct Search(BTreeSet<VarId>, BTreeMap<VarId, IrExpr>);
	impl IrVisitor for Search {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			if let Stmt::Let {
				var,
				op: Op::Eval(e),
				..
			} = stmt
			{
				self.1.insert(*var, e.clone());
			}
			super::ir::walk_stmt(self, stmt);
		}
		fn visit_op(&mut self, op: &Op) {
			if let Op::WriteBytes(e) = op
				&& let Some(marked) = marked(e)
				&& (marked.first)
					.is_none_or(|v| self.1.get(&v).is_some_and(|e| is_first(e, marked.bytes)))
			{
				self.0.insert(marked.bytes);
			}
			super::ir::walk_op(self, op);
		}
	}
	let mut search = Search(BTreeSet::new(), BTreeMap::new());
	search.visit_block(root);
	search.0
}

pub fn stmt_mentions(stmt: &Stmt, f: impl Fn(&IrExpr) -> bool) -> bool {
	struct Search<F>(F, bool);
	impl<F: Fn(&IrExpr) -> bool> IrVisitor for Search<F> {
		fn visit_expr(&mut self, expr: &IrExpr) {
			self.1 |= (self.0)(expr);
			walk_expr(self, expr);
		}
	}
	let mut search = Search(f, false);
	search.visit_stmt(stmt);
	search.1
}

pub fn mentions(e: &IrExpr, f: impl Fn(&IrExpr) -> bool) -> bool {
	struct Finder<F>(F, bool);
	impl<F: Fn(&IrExpr) -> bool> IrVisitor for Finder<F> {
		fn visit_expr(&mut self, expr: &IrExpr) {
			self.1 = self.1 || (self.0)(expr);
			if !self.1 {
				walk_expr(self, expr);
			}
		}
	}
	let mut finder = Finder(f, false);
	finder.visit_expr(e);
	finder.1
}

pub fn count_reads(var: VarId, stmts: &[Stmt], ret: &IrExpr) -> usize {
	struct Counter(VarId, usize);
	impl IrVisitor for Counter {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if matches!(expr, IrExpr::Var(v) if *v == self.0) {
				self.1 += 1;
			}
			walk_expr(self, expr);
		}
		fn visit_block(&mut self, blk: &Block) {
			walk_block(self, blk);
		}
	}
	let mut counter = Counter(var, 0);
	for stmt in stmts {
		counter.visit_stmt(stmt);
	}
	counter.visit_expr(ret);
	counter.1
}

/// The parts of a protobuf-like stream: `number << 3 | wire` before every field.
pub struct Keys<'i> {
	pub ty: TypeId,
	/// Not bound when every field is skipped.
	pub wire: Option<VarId>,
	pub arms: &'i [(IrPattern, Block)],
}

pub fn keyed<'i>(rt: &CodecRuntime, codec: &'static str, body: &'i [Stmt]) -> Option<Keys<'i>> {
	let (first, wire, last) = match body {
		[first, wire, last] => (first, Some(wire), last),
		[first, last] => (first, None, last),
		_ => return None,
	};
	let wire = match wire {
		Some(Stmt::Let {
			var,
			op: Op::Eval(IrExpr::IntBin {
				op: IntBinOp::BitAnd,
				rhs: mask,
				..
			}),
			..
		}) if const_int_of(mask) == Some(7) => Some(*var),
		None => None,
		_ => return None,
	};
	let (
		Stmt::Let {
			var: key,
			op: Op::CallDecode { ty, .. },
			..
		},
		Stmt::Do(Op::Match {
			scrutinee: IrExpr::IntBin {
				op: IntBinOp::Shr,
				lhs,
				rhs,
			},
			arms,
		}),
	) = (first, last)
	else {
		return None;
	};
	(const_int_of(rhs) == Some(3)
		&& (wire.is_some() || arms.iter().all(|(pat, blk)| {
			skips_field(blk) || matches!(pat, IrPattern::Const(IrConst::Int(0)))
		}))
		&& mentions(lhs, |e| matches!(e, IrExpr::Var(v) if v == key))
		&& unsigned_varint(rt, *ty, codec))
	.then_some(Keys {
		ty: *ty,
		wire,
		arms,
	})
}

/// A field as messages are written: its number, wire type, and if more of it may follow.
#[derive(Clone, Copy)]
pub struct Written {
	pub number: u32,
	pub wire: u8,
	pub repeated: bool,
}

/// Fields of a message in the order they are written in.
pub fn written(encode: &Block, keys: TypeId) -> Vec<Written> {
	struct Search {
		keys: TypeId,
		repeated: bool,
		found: Vec<Written>,
	}
	impl IrVisitor for Search {
		fn visit_op(&mut self, op: &Op) {
			if let Op::CallEncode {
				ty,
				val: IrExpr::Coerce { val, .. },
				..
			} = op && *ty == self.keys
				&& let IrExpr::Number { val, .. } = val.as_ref()
				&& let Some(key) = const_int_of(val).and_then(|key| u32::try_from(key).ok())
			{
				self.found.push(Written {
					number: key >> 3,
					wire: (key & 7) as u8,
					repeated: self.repeated,
				});
			}
			let outer = self.repeated;
			self.repeated |= matches!(op, Op::ForEach { .. });
			super::ir::walk_op(self, op);
			self.repeated = outer;
		}
	}
	let mut search = Search {
		keys,
		repeated: false,
		found: Vec::new(),
	};
	search.visit_block(encode);
	search.found
}

/// If a message is only known to be whole after all of its fields.
pub fn checks_fields(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	rt.lower(id, codec).is_ok_and(|ir| {
		gathered(&ir.decode).values().any(|late| *late)
			|| (ir.decode.stmts.iter()).any(|s| {
				matches!(s, Stmt::Do(Op::Guard { cond: IrExpr::IsSome(_), .. }))
			})
	})
}

/// If a type is a message: fields with keys, until nothing is left.
pub fn is_message(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	let id = rt.elab.resolve(id);
	if let Some(known) = rt.messages.borrow().get(&(id, codec)) {
		return *known;
	}
	let found = rt.lower(id, codec).is_ok_and(|ir| {
		let mut decode = ir.decode.clone();
		inline_pure(&mut decode);
		decode.stmts.iter().any(|s| match s {
			Stmt::Do(Op::Loop { body }) => {
				until_empty(body).is_some_and(|rest| keyed(rt, codec, rest).is_some())
			}
			_ => false,
		})
	});
	rt.messages.borrow_mut().insert((id, codec), found);
	found
}

/// The bytes a value takes at most, when there is a limit.
pub fn most(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<usize> {
	let id = rt.elab.resolve(id);
	if rt.elab.types.is_void(id) {
		return Some(0);
	}
	if let Some(known) = rt.most.borrow().get(&(id, codec)) {
		return *known;
	}
	rt.most.borrow_mut().insert((id, codec), None);
	let size = varint_most(rt, id, codec).or_else(|| {
		(rt.elab.reg.codec_wire(codec) == Wire::Bytes)
			.then(|| rt.lower(id, codec).ok())
			.flatten()
			.and_then(|ir| block_most(rt, &ir.encode, &BTreeMap::new()))
	});
	rt.most.borrow_mut().insert((id, codec), size);
	size
}

fn varint_most(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> Option<usize> {
	let scalar = scalar_of(rt.elab.types, id)?;
	if unsigned_varint(rt, id, codec) {
		return Some(if scalar == Scalar::U32 { 5 } else { 10 });
	}
	let TypeKind::Native(native) = &rt.elab.types[id].kind else {
		return None;
	};
	let wire = native.attrs.get(&Ident::new("protobuf"))?;
	(wire.iter().any(|w| w.as_str() == "varint")).then_some(if scalar == Scalar::Bool { 1 } else { 10 })
}

/// `captured` has the sizes of what outer blocks may write.
fn block_most(rt: &CodecRuntime, blk: &Block, captured: &BTreeMap<VarId, usize>) -> Option<usize> {
	let mut captured = captured.clone();
	let mut total: usize = 0;
	for stmt in &blk.stmts {
		let size = match stmt {
			Stmt::Let {
				var,
				op: Op::CaptureEncode {
					wire: Wire::Bytes,
					body,
				},
				..
			} => {
				let size = block_most(rt, body, &captured)?;
				captured.insert(*var, size);
				0
			}
			Stmt::Let {
				op: Op::Eval(_), ..
			} => 0,
			Stmt::Do(op) => op_most(rt, op, &captured)?,
			_ => return None,
		};
		total = total.checked_add(size)?;
	}
	Some(total)
}

fn op_most(rt: &CodecRuntime, op: &Op, captured: &BTreeMap<VarId, usize>) -> Option<usize> {
	match op {
		Op::Eval(_) | Op::Guard { .. } | Op::Fail(_) => Some(0),
		Op::WriteFixed { scalar, .. } => super::analysis::scalar_byte_width(*scalar).ok(),
		Op::WriteBytes(IrExpr::Var(v)) => captured.get(v).copied(),
		Op::WriteBytes(IrExpr::Const(IrConst::Bytes(b))) => Some(b.len()),
		Op::CallEncode { ty, codec, val, .. } => constant_len(rt, codec, val).or_else(|| most(rt, *ty, codec)),
		Op::If {
			then_blk, else_blk, ..
		} => Some(block_most(rt, then_blk, captured)?.max(block_most(rt, else_blk, captured)?)),
		Op::Match { arms, .. } => {
			let sizes: Option<Vec<_>> = arms.iter().map(|(_, blk)| block_most(rt, blk, captured)).collect();
			Some(sizes?.into_iter().max().unwrap_or(0))
		}
		_ => None,
	}
}

/// If the length of what a block writes always takes one byte as a varint.
pub fn brief(rt: &CodecRuntime, blk: &Block) -> bool {
	block_most(rt, blk, &BTreeMap::new()).is_some_and(|most| most < 0x80)
}

/// If a type is a message whose size is noted before it is written.
pub fn noted(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	is_message(rt, id, codec) && most(rt, id, codec).is_none_or(|most| most >= 0x80)
}

/// If messages are nested in a message, whose sizes are written before them.
pub fn nests(rt: &CodecRuntime, id: TypeId, codec: &'static str) -> bool {
	struct Search<'r, 'a>(&'r CodecRuntime<'a>, bool);
	impl IrVisitor for Search<'_, '_> {
		fn visit_op(&mut self, op: &Op) {
			if let Op::CaptureEncode {
				wire: Wire::Bytes,
				body,
			} = op
				&& let Some((called, _)) = only_encodes(body)
			{
				self.1 |= noted(self.0, called.ty, called.codec);
			}
			super::ir::walk_op(self, op);
		}
	}
	if !is_message(rt, id, codec) {
		return false;
	}
	let Ok(ir) = rt.lower(id, codec) else {
		return false;
	};
	let mut search = Search(rt, false);
	search.visit_block(&ir.encode);
	search.1
}

/// Skipping a field of any wire type.
pub fn skips_field(blk: &Block) -> bool {
	let [Stmt::Do(Op::Match { arms, .. }), Stmt::Do(Op::NoteSkip(_))] = blk.stmts.as_slice() else {
		return false;
	};
	let consts: Vec<_> = arms
		.iter()
		.filter_map(|(p, _)| match p {
			IrPattern::Const(c) => const_int_of(&IrExpr::Const(c.clone())),
			_ => None,
		})
		.collect();
	consts == [0, 1, 2, 5]
}

/// True if `e` is computed from `val` itself, which then agrees with it.
pub fn measures(e: &IrExpr, val: &IrExpr) -> bool {
	fn strip(mut e: &IrExpr) -> &IrExpr {
		while let IrExpr::Coerce { val, .. } | IrExpr::AsInt(val) | IrExpr::AsList(val) = e {
			e = val;
		}
		e
	}
	match strip(e) {
		IrExpr::Len(of) | IrExpr::VirtualCall { base: of, .. } => same_place(strip(of), strip(val)),
		_ => false,
	}
}

/// How often `var` is read on one way through `stmt`; a read inside of a loop counts twice.
pub fn reads_on_path(var: VarId, stmt: &Stmt) -> usize {
	let in_expr = |e: &IrExpr| count_reads(var, &[], e);
	match stmt {
		Stmt::Let { op, .. } | Stmt::Do(op) => op_reads(var, op),
		Stmt::LetMut { init: e, .. } | Stmt::Assign { val: e, .. } | Stmt::Break(e) => in_expr(e),
		Stmt::Continue => 0,
	}
}

fn block_reads(var: VarId, blk: &Block) -> usize {
	let stmts: usize = blk.stmts.iter().map(|s| reads_on_path(var, s)).sum();
	stmts + count_reads(var, &[], &blk.ret)
}

fn op_reads(var: VarId, op: &Op) -> usize {
	let in_expr = |e: &IrExpr| count_reads(var, &[], e);
	match op {
		Op::If {
			cond,
			then_blk,
			else_blk,
		} => in_expr(cond) + block_reads(var, then_blk).max(block_reads(var, else_blk)),
		Op::Match { scrutinee, arms } => {
			let arms = arms.iter().map(|(p, b)| {
				let mut lits = 0;
				if let IrPattern::Lit(e) = p {
					lits += in_expr(e);
				}
				lits + block_reads(var, b)
			});
			in_expr(scrutinee) + arms.max().unwrap_or(0)
		}
		Op::ForEach { list, body, .. } => in_expr(list) + 2 * block_reads(var, body),
		Op::Repeat { count, body, .. } => in_expr(count) + 2 * block_reads(var, body),
		Op::While { cond, body } => 2 * (in_expr(cond) + block_reads(var, body)),
		Op::Loop { body } => 2 * block_reads(var, body),
		_ => count_reads(
			var,
			&[Stmt::Do(op.clone())],
			&IrExpr::Const(IrConst::Unit),
		),
	}
}

/// True if the size of what `stmts` write depends on `var`.
pub fn sizes_by(rt: &CodecRuntime, var: VarId, stmts: &[Stmt]) -> bool {
	struct Finder<'r, 'e>(&'r CodecRuntime<'e>, VarId, bool);
	impl IrVisitor for Finder<'_, '_> {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			match stmt {
				Stmt::Assign { var, .. } if *var == self.1 => {}
				stmt => super::ir::walk_stmt(self, stmt),
			}
		}
		fn visit_op(&mut self, op: &Op) {
			match op {
				Op::Guard { .. } | Op::Fail(_) | Op::WriteFixed { .. } => {}
				Op::WriteBits { count, .. } => self.visit_expr(count),
				Op::CallEncode { ty, codec, .. } if constant_size(self.0, *ty, codec).is_some() => {}
				Op::CallEncode { val, .. } => self.visit_expr(val),
				op => super::ir::walk_op(self, op),
			}
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			self.2 |= matches!(expr, IrExpr::Var(v) if *v == self.1);
			walk_expr(self, expr);
		}
	}
	let mut finder = Finder(rt, var, false);
	for stmt in stmts {
		finder.visit_stmt(stmt);
	}
	finder.2
}

/// The variables a tuple of which can be taken apart: every item is read once.
pub fn taken_apart(var: VarId, stmts: &[Stmt], ret: &IrExpr) -> bool {
	let found = reads(var, stmts, ret);
	!found.whole && count_reads(var, stmts, ret) == found.items.len()
}

/// The expressions `stmt` evaluates before anything it does.
pub fn leading_exprs(stmt: &Stmt) -> Vec<&IrExpr> {
	match stmt {
		Stmt::LetMut { init: e, .. } | Stmt::Assign { val: e, .. } => vec![e],
		Stmt::Let { op, .. } | Stmt::Do(op) => match op {
			Op::Eval(e)
			| Op::Guard { cond: e, .. }
			| Op::If { cond: e, .. }
			| Op::Match { scrutinee: e, .. }
			| Op::WriteBytes(e)
			| Op::Utf8Decode(e)
			| Op::ReadBytes(e)
			| Op::SubInput { len: e, .. }
			| Op::Repeat { count: e, .. } => vec![e],
			_ => vec![],
		},
		_ => vec![],
	}
}

/// Variables bound to `MeasureRead` the bytes of which are only counted.
pub fn only_sizes(root: &Block) -> BTreeSet<VarId> {
	#[derive(Default)]
	struct Finder {
		measured: BTreeSet<VarId>,
		read: BTreeSet<VarId>,
	}
	impl IrVisitor for Finder {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			if let Stmt::Let {
				var,
				op: Op::MeasureRead { .. },
				..
			} = stmt
			{
				self.measured.insert(*var);
			}
			super::ir::walk_stmt(self, stmt);
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			let item = |e: &IrExpr| match e {
				IrExpr::TupleGet { tuple, index } => match tuple.as_ref() {
					IrExpr::Var(v) => Some((*v, *index)),
					_ => None,
				},
				_ => None,
			};
			match expr {
				IrExpr::Len(e) if item(e).is_some_and(|(_, i)| i == 1) => {}
				e if item(e).is_some_and(|(_, i)| i == 0) => {}
				IrExpr::Var(v) => {
					self.read.insert(*v);
				}
				e => walk_expr(self, e),
			}
		}
	}
	let mut finder = Finder::default();
	finder.visit_block(root);
	&finder.measured - &finder.read
}

/// Which test tells that a captured value is all zeros.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ZeroTest {
	Number,
	Empty,
}

/// `let buf = capture { write value }; if buf is not zero { .. }`
pub struct Implicit<'i> {
	pub test: ZeroTest,
	pub ty: TypeId,
	pub val: &'i IrExpr,
	pub then: Block,
}

pub fn implicit<'i>(capture: &'i Stmt, branch: &'i Stmt) -> Option<Implicit<'i>> {
	let Stmt::Let {
		var,
		op: Op::CaptureEncode {
			wire: Wire::Bytes,
			body,
		},
		..
	} = capture
	else {
		return None;
	};
	let Stmt::Do(Op::If {
		cond,
		then_blk,
		else_blk,
	}) = branch
	else {
		return None;
	};
	let (called, val) = only_encodes(body)?;
	let is_buf = |e: &IrExpr| matches!(e, IrExpr::Var(v) if v == var);
	let test = match cond {
		IrExpr::AnyMaskedNonZero { bytes, .. } | IrExpr::AnyNonZero(bytes) if is_buf(bytes) => {
			ZeroTest::Number
		}
		IrExpr::IntCmp {
			op: CmpOp::Ne,
			lhs,
			rhs,
		} if const_int_of(rhs) == Some(0)
			&& matches!(lhs.as_ref(), IrExpr::Len(e) if is_buf(e)) =>
		{
			ZeroTest::Empty
		}
		_ => return None,
	};
	if !else_blk.stmts.is_empty() {
		return None;
	}
	let mut then = then_blk.clone();
	let at = (then.stmts.iter()).position(|s| reads_on_path(*var, s) > 0)?;
	then.stmts.insert(at, capture.clone());
	Some(Implicit {
		test,
		ty: called.ty,
		val,
		then,
	})
}

/// `buf = Some(buf.unwrap_or([]) .. chunk)`
/// Variables gathering the parts of a message, and if it has required fields, which are only
/// known to be missing after all of its parts.
pub fn gathered(decode: &Block) -> BTreeMap<VarId, bool> {
	struct Gathered(BTreeMap<VarId, bool>);
	impl IrVisitor for Gathered {
		fn visit_block(&mut self, blk: &Block) {
			for pair in blk.stmts.windows(2) {
				if let [Stmt::Do(Op::CheckPart { missing, .. }), append] = pair
					&& let Some((var, _)) = appends(append)
				{
					self.0.insert(var, missing.is_some());
				}
			}
			super::ir::walk_block(self, blk);
		}
	}
	let mut found = Gathered(BTreeMap::new());
	found.visit_block(decode);
	found.0
}

pub fn appends(stmt: &Stmt) -> Option<(VarId, &IrExpr)> {
	let Stmt::Assign {
		var,
		val: IrExpr::Some(joined),
	} = stmt
	else {
		return None;
	};
	let IrExpr::Concat(before, chunk) = joined.as_ref() else {
		return None;
	};
	match before.as_ref() {
		IrExpr::UnwrapOr { opt, default }
			if matches!(opt.as_ref(), IrExpr::Var(v) if v == var)
				&& matches!(default.as_ref(), IrExpr::Const(IrConst::Bytes(b)) if b.is_empty()) =>
		{
			Some((*var, chunk))
		}
		_ => None,
	}
}

/// Variables read into the fields of a record with absent ones, in the order of its fields.
pub fn field_vars(blk: &Block) -> Option<Vec<(Ident, VarId)>> {
	let IrExpr::Construct {
		kind: ConstructKind::SparseRecord(entries),
		..
	} = &blk.ret
	else {
		return None;
	};
	entries
		.iter()
		.map(|(name, e)| {
			let var = match e {
				IrExpr::Var(v) => *v,
				IrExpr::Cond { then_val, .. } => match then_val.as_ref() {
					IrExpr::Some(list) => match list.as_ref() {
						IrExpr::PdsList(v) => match v.as_ref() {
							IrExpr::Var(v) => *v,
							_ => return None,
						},
						_ => return None,
					},
					_ => return None,
				},
				_ => return None,
			};
			(blk.stmts.iter())
				.any(|s| matches!(s, Stmt::LetMut { var: v, .. } if *v == var))
				.then(|| (name.clone(), var))
		})
		.collect()
}

/// Bytes gathered from several places and read as one value into `field`.
pub struct Merge<'i> {
	pub gathered: VarId,
	pub field: VarId,
	pub inner: Called<'i>,
}

pub fn merges(stmt: &Stmt) -> Option<Merge<'_>> {
	let Stmt::Do(Op::Match {
		scrutinee: IrExpr::Var(gathered),
		arms,
	}) = stmt
	else {
		return None;
	};
	let [(IrPattern::Some(_), some), (IrPattern::None, none)] = arms.as_slice() else {
		return None;
	};
	let [
		Stmt::Let {
			op: Op::DecodeFrom {
				wire: Wire::Bytes,
				body,
				..
			},
			..
		},
		Stmt::Do(Op::Guard { .. }),
		Stmt::Assign { var: field, .. },
	] = some.stmts.as_slice()
	else {
		return None;
	};
	if !none.stmts.is_empty() {
		return None;
	}
	Some(Merge {
		gathered: *gathered,
		field: *field,
		inner: only_decodes(body)?,
	})
}
