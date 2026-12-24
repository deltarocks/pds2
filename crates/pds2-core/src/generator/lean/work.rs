use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use genco::prelude::*;
use heck::ToUpperCamelCase;

use crate::codec::{
	Block, CmpOp, CodecRuntime, IrExpr, IrType, Op, RangeEnv, Stmt, VarId, const_int_of,
	scalar_byte_width,
};
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::{Element, Wire, WorkShape};
use crate::specializer::expr::Elaborator;
use crate::specializer::model::Tokens;

use super::memory::Memory;

pub const LEAN_WORK_PRELUDE: &str = include_str!("work.lean");

const LIMIT: i128 = 1 << 16;
const MAX_SLOPE: i128 = 1 << 20;
const PER_BYTE: i128 = 8;
const NEVER: i128 = -(1 << 62);

#[derive(Debug, Clone, Copy)]
pub(super) enum Growth {
	None,
	/// A value of this size is pushed to a growing list.
	Push(u64),
	/// An entry of this size is added to a map.
	Map(u64),
	/// One allocation for all items, whose least bytes are reserved.
	Reserved { least: u64, size: u64 },
}

#[derive(Debug, Clone)]
pub(super) enum Shape {
	Read(u64),
	Take,
	Rest,
	Alloc(u64),
	Native(usize),
	Skip,
	Fail,
	/// Reads again what is read elsewhere, in this many steps, and allocates these blocks.
	Peek { steps: u64, blocks: Vec<u64> },
	Grow { count: u64, size: u64 },
	Again(Box<Shape>),
	Call(usize),
	Seq(Box<Shape>, Box<Shape>),
	Alt(Box<Shape>, Box<Shape>),
	Many {
		least: u64,
		limit: Option<u64>,
		growth: Growth,
		item: Box<Shape>,
	},
	Sub(Box<Shape>),
	Twice(Box<Shape>),
}

impl Shape {
	pub(super) fn then(self, next: Shape) -> Shape {
		match (self, next) {
			(Shape::Skip, next) => next,
			(first, Shape::Skip) => first,
			(first, next) => Shape::Seq(Box::new(first), Box::new(next)),
		}
	}
	fn or(self, other: Shape) -> Shape {
		Shape::Alt(Box::new(self), Box::new(other))
	}
}

fn either(a: Option<Shape>, b: Option<Shape>) -> Option<Shape> {
	match (a, b) {
		(Some(a), Some(b)) => Some(a.or(b)),
		(a, b) => a.or(b),
	}
}

fn any(shapes: Vec<Shape>) -> Option<Shape> {
	let mut shapes = shapes;
	while shapes.len() > 1 {
		let mut paired = Vec::with_capacity(shapes.len().div_ceil(2));
		let mut rest = shapes.into_iter();
		while let Some(a) = rest.next() {
			paired.push(match rest.next() {
				Some(b) => a.or(b),
				None => a,
			});
		}
		shapes = paired;
	}
	shapes.pop()
}

#[derive(Default)]
struct Flow {
	next: Option<Shape>,
	breaks: Option<Shape>,
	continues: Option<Shape>,
	fails: Option<Shape>,
}

impl Flow {
	fn of(next: Shape) -> Self {
		Self {
			next: Some(next),
			..Self::default()
		}
	}
	fn after(self, first: &Shape) -> Self {
		let prefix = |s: Option<Shape>| s.map(|s| first.clone().then(s));
		Self {
			next: prefix(self.next),
			breaks: prefix(self.breaks),
			continues: prefix(self.continues),
			fails: prefix(self.fails),
		}
	}
	fn merge(flows: Vec<Flow>) -> Self {
		let (mut next, mut breaks, mut continues, mut fails) = (vec![], vec![], vec![], vec![]);
		for flow in flows {
			next.extend(flow.next);
			breaks.extend(flow.breaks);
			continues.extend(flow.continues);
			fails.extend(flow.fails);
		}
		Self {
			next: any(next),
			breaks: any(breaks),
			continues: any(continues),
			fails: any(fails),
		}
	}
	fn whole(self) -> Result<Shape> {
		ensure!(
			self.breaks.is_none() && self.continues.is_none(),
			"a jump leaves its block"
		);
		Ok(either(self.next, self.fails).unwrap_or(Shape::Skip))
	}
}

#[derive(Debug, Clone, Copy)]
struct Bound {
	ok: i128,
	error: i128,
}

pub(super) struct Type {
	pub id: TypeId,
	pub name: String,
	pub shape: Shape,
}

pub(super) fn holder(elab: &Elaborator, t: &Type) -> String {
	let mut id = t.id;
	for _ in 0..elab.types.0.len() {
		let mut above = None;
		for (owner, def) in &elab.types.0 {
			let TypeKind::Native(n) = &def.kind else {
				continue;
			};
			for (field, ty) in &n.fields {
				if elab.resolve(ty.target) == id {
					let owner = def.name.readable_name();
					return format!("the field {} of {owner} is not bounded", field.as_str());
				}
			}
			if n.specialization.iter().any(|(_, ty)| elab.resolve(ty.target) == id) {
				above = Some(elab.resolve(*owner));
			}
		}
		match above {
			Some(owner) => id = owner,
			None => break,
		}
	}
	format!("{} is not bounded", t.name)
}

#[derive(Default)]
pub(super) struct Work {
	pub types: Vec<Type>,
	indexes: BTreeMap<(TypeId, &'static str), usize>,
	pub natives: Vec<(String, u64)>,
	native_indexes: BTreeMap<TypeId, usize>,
}

fn reads<'e>(elab: &'e Elaborator, id: TypeId) -> &'e [TypeId] {
	match &elab.types[id].kind {
		TypeKind::Native(native) => &native.reads,
		TypeKind::Alias(_) => &[],
	}
}

fn wire_codec(elab: &Elaborator, id: TypeId) -> &'static str {
	match crate::mir::domain::wire(elab.types, elab.reg, id) {
		Some(Wire::Bits) => "bits",
		_ => "bytes",
	}
}

/// How often a loop runs that refuses to push more than a number of items to its list. The
/// last time is the one that fails.
fn entries_limit(body: &Block) -> Option<u64> {
	let mut lists = Vec::new();
	pushes(body, &mut lists);
	body.stmts.iter().find_map(|stmt| {
		let Stmt::Do(Op::Guard {
			cond: IrExpr::IntCmp {
				op: CmpOp::Lt,
				lhs,
				rhs,
			},
			..
		}) = stmt
		else {
			return None;
		};
		let IrExpr::Len(list) = lhs.as_ref() else {
			return None;
		};
		let (IrExpr::Var(list), Some(limit)) = (list.as_ref(), const_int_of(rhs)) else {
			return None;
		};
		let every_time = body.stmts.iter().any(|stmt| {
			matches!(stmt, Stmt::Assign { val: IrExpr::ListPush { .. }, .. })
		});
		(every_time && lists == [*list]).then_some(u64::try_from(limit).ok()? + 1)
	})
}

struct Scan<'a, 'b> {
	rt: &'b CodecRuntime<'a>,
	work: &'b mut Work,
	queue: &'b mut Vec<(TypeId, &'static str)>,
	env: RangeEnv,
	rewinds: BTreeMap<VarId, (Shape, Shape)>,
	owner: TypeId,
	lists: BTreeMap<VarId, IrType>,
	memory: Option<&'b Memory<'a>>,
}

fn pushes(blk: &Block, out: &mut Vec<VarId>) {
	for stmt in &blk.stmts {
		match stmt {
			Stmt::Assign {
				val: IrExpr::ListPush { list, .. },
				..
			} => {
				if let IrExpr::Var(list) = list.as_ref() {
					out.push(*list);
				}
			}
			Stmt::Let { op, .. } | Stmt::Do(op) => match op {
				Op::If {
					then_blk, else_blk, ..
				} => {
					pushes(then_blk, out);
					pushes(else_blk, out);
				}
				Op::Match { arms, .. } => arms.iter().for_each(|(_, blk)| pushes(blk, out)),
				Op::MapErr { body, .. }
				| Op::WithContext { body, .. }
				| Op::MeasureRead { body }
				| Op::SubInput { body, .. } => pushes(body, out),
				_ => {}
			},
			_ => {}
		}
	}
}

fn rewind_var(cond: &IrExpr) -> Option<VarId> {
	match cond {
		IrExpr::TupleGet { tuple, index: 0 } => match tuple.as_ref() {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		},
		IrExpr::Var(v) => Some(*v),
		_ => None,
	}
}

impl<'a> Scan<'a, '_> {
	fn elab(&self) -> &'a Elaborator<'a> {
		self.rt.elab
	}

	fn constant(&self, e: &IrExpr) -> Option<u64> {
		let elab = self.elab();
		let range = self.env.expr_range(e, elab.types, elab.reg);
		range
			.is_singleton()
			.or_else(|| const_int_of(e))
			.and_then(|n| u64::try_from(n).ok())
	}

	fn read(&self, n: &IrExpr) -> Shape {
		match (self.constant(n), self.memory) {
			(None, _) => Shape::Take,
			(Some(n), Some(memory)) if !memory.inline(self.owner) => {
				Shape::Read(n).then(Shape::Alloc(n))
			}
			(Some(n), _) => Shape::Read(n),
		}
	}

	fn block(&mut self, blk: &Block) -> Result<Flow> {
		let elab = self.elab();
		let mut done = Flow::of(Shape::Skip);
		for stmt in &blk.stmts {
			let Some(first) = done.next.take() else {
				break;
			};
			let flow = match stmt {
				Stmt::Break(_) => Flow {
					breaks: Some(Shape::Skip),
					..Flow::default()
				},
				Stmt::Continue => Flow {
					continues: Some(Shape::Skip),
					..Flow::default()
				},
				Stmt::LetMut { var, ty, .. } => {
					if let IrType::List(item) = ty {
						self.lists.insert(*var, (**item).clone());
					}
					Flow::of(Shape::Skip)
				}
				Stmt::Assign { var, val } => {
					let range = self.env.expr_range(val, elab.types, elab.reg);
					self.env.set_var(*var, range);
					Flow::of(Shape::Skip)
				}
				Stmt::Let {
					var,
					op: Op::TryCommit { body },
					..
				} => {
					let shape = self.block(body)?.whole()?;
					let again = Shape::Again(Box::new(shape.clone()));
					self.rewinds.insert(*var, (shape, again));
					Flow::of(Shape::Skip)
				}
				Stmt::Let { var, ty, op, .. } => {
					if let Op::Eval(e) = op
						&& let Some(rewind) = rewind_var(e)
						&& let Some(both) = self.rewinds.remove(&rewind)
					{
						self.rewinds.insert(*var, both);
					}
					let range = self.env.op_range(op, elab.types, elab.reg);
					let flow = self.op(op)?;
					match ty {
						IrType::Int(r) => {
							self.env.set_var(*var, range.intersect(*r).unwrap_or(range));
						}
						IrType::Pds(id) => self.env.set_pds_var(*var, *id),
						_ => {}
					}
					flow
				}
				Stmt::Do(op) => self.op(op)?,
			};
			let flow = flow.after(&first);
			done = Flow {
				next: flow.next,
				breaks: either(done.breaks, flow.breaks),
				continues: either(done.continues, flow.continues),
				fails: either(done.fails, flow.fails),
			};
		}
		Ok(done)
	}

	fn branch(&mut self, blk: &Block, narrow: impl FnOnce(&mut RangeEnv)) -> Result<Flow> {
		let env = self.env.clone();
		narrow(&mut self.env);
		let flow = self.block(blk);
		self.env = env;
		flow
	}

	fn item(&mut self, body: &Block) -> Result<(Option<Shape>, Option<Shape>, bool)> {
		let env = self.env.clone();
		self.env.widen_muts();
		let flow = self.block(body);
		self.env = env;
		self.env.widen_muts();
		let flow = flow?;
		let skips = flow.continues.is_some();
		let item = either(either(flow.next, flow.continues), flow.fails);
		Ok((item, flow.breaks, skips))
	}

	fn growth(&self, body: &Block, counted: bool) -> Result<Growth> {
		let Some(memory) = self.memory else {
			return Ok(Growth::None);
		};
		let mut lists = Vec::new();
		pushes(body, &mut lists);
		let items: Vec<&IrType> = (lists.iter())
			.map(|list| self.lists.get(list).context("a list of an unknown type grows"))
			.collect::<Result<_>>()?;
		memory.growth(self.rt, self.owner, &items, counted)
	}

	fn repeated(&mut self, count: &IrExpr, body: &Block) -> Result<Flow> {
		let elab = self.elab();
		let range = self.env.expr_range(count, elab.types, elab.reg);
		let (item, breaks, _) = self.item(body)?;
		ensure!(breaks.is_none(), "a counted loop with a break is not modelled");
		let limit = range.max.max(0);
		let least = range.min.clamp(0, LIMIT) as u64;
		let growth = self.growth(body, true)?;
		Ok(Flow::of(Shape::Many {
			least,
			limit: (limit <= LIMIT).then_some(limit as u64),
			growth,
			item: Box::new(item.unwrap_or(Shape::Skip)),
		}))
	}

	fn op(&mut self, op: &Op) -> Result<Flow> {
		let elab = self.elab();
		Ok(match op {
			Op::Eval(_) | Op::NoteSkip(_) | Op::CheckPart { .. } | Op::Remaining | Op::Utf8Decode(_) => {
				Flow::of(Shape::Skip)
			}
			Op::Guard { cond, .. } => {
				self.env.narrow(cond, elab.types, elab.reg);
				Flow::of(Shape::Skip.or(Shape::Fail))
			}
			Op::Fail(_) => Flow {
				fails: Some(Shape::Fail),
				..Flow::default()
			},
			Op::MapErr { body, .. } | Op::WithContext { body, .. } | Op::MeasureRead { body } => {
				self.block(body)?
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				let both = rewind_var(cond).and_then(|v| self.rewinds.remove(&v));
				match self.env.eval_bool(cond, elab.types, elab.reg) {
					Some(true) => return self.block(then_blk),
					Some(false) => return self.block(else_blk),
					None => {}
				}
				let yes = self.branch(then_blk, |env| env.narrow(cond, elab.types, elab.reg))?;
				let no = self.branch(else_blk, |env| env.narrow_not(cond, elab.types, elab.reg))?;
				match both {
					Some((read, rewound)) => Flow::merge(vec![yes.after(&read), no.after(&rewound)]),
					None => Flow::merge(vec![yes, no]),
				}
			}
			Op::Match { arms, .. } => {
				let mut flows = Vec::with_capacity(arms.len());
				for (_, blk) in arms {
					flows.push(self.branch(blk, |_| {})?);
				}
				Flow::merge(flows)
			}
			Op::Repeat { count, body, .. } => self.repeated(count, body)?,
			Op::ForEach { .. } => bail!("a loop over decoded values is not modelled"),
			Op::Loop { body } | Op::While { body, .. } => {
				let limit = entries_limit(body);
				let growth = self.growth(body, false)?;
				let (item, breaks, skips) = self.item(body)?;
				let limit = limit.filter(|_| !skips);
				let done = matches!(op, Op::While { .. }).then_some(Shape::Skip);
				let exit = either(breaks, done).unwrap_or(Shape::Fail);
				match item {
					Some(item) => Flow::of(
						Shape::Many {
							least: 0,
							limit,
							growth,
							item: Box::new(item),
						}
						.then(exit),
					),
					None => Flow::of(exit),
				}
			}
			Op::CallDecode { ty, codec, .. } => Flow::of(self.call(*ty, codec)?),
			Op::SubInput { body, .. } => Flow::of(Shape::Sub(Box::new(self.block(body)?.whole()?))),
			Op::DecodeFrom { body, .. } => {
				let shape = self.block(body)?.whole()?;
				Flow::of(Shape::Again(Box::new(shape)))
			}
			Op::PeekAndConsume { rest_var, body } => self.peeked(*rest_var, body)?,
			Op::ReadBytes(n) | Op::ReadBits(n) | Op::SkipBits(n) => Flow::of(self.read(n)),
			Op::ReadRestBytes | Op::ReadRestBits => Flow::of(Shape::Rest),
			Op::ReadFixed { scalar, .. } => Flow::of(Shape::Read(
				scalar_byte_width(*scalar)? as u64,
			)),
			Op::ChooseBitPattern(patterns) => {
				let least = patterns.iter().map(|p| p.len()).min().unwrap_or(0);
				Flow::of(Shape::Read(least as u64).then(Shape::Take))
			}
			Op::TryCommit { .. } => bail!("a rewound read whose result is unused is not modelled"),
			Op::Extern { op, .. } => bail!("the codec operation {:?} is not modelled", op.name()),
			Op::CallEncode { .. }
			| Op::CaptureEncode { .. }
			| Op::MeasureWriteLen { .. }
			| Op::WriteBytes(_)
			| Op::WriteFixed { .. }
			| Op::WriteBits { .. }
			| Op::WriteZeroBits(_)
			| Op::WriteBitPattern(_)
			| Op::WriteCsn1Padding { .. } => bail!("encoding inside of a decoder is not modelled"),
		})
	}

	fn peeked(&mut self, rest: VarId, body: &Block) -> Result<Flow> {
		let mut masked = vec![rest];
		let mut decoded = None;
		for stmt in &body.stmts {
			match stmt {
				Stmt::Let {
					var,
					op: Op::Eval(IrExpr::WithByteAt { bytes, .. }),
					..
				} if matches!(bytes.as_ref(), IrExpr::Var(v) if masked.contains(v)) => {
					masked.push(*var);
				}
				Stmt::Let {
					var,
					op: Op::DecodeFrom { buf, body, .. },
					..
				} if decoded.is_none() => {
					let whole = match buf {
						IrExpr::Var(v) => masked.contains(v),
						IrExpr::WithByteAt { bytes, .. } => {
							matches!(bytes.as_ref(), IrExpr::Var(v) if masked.contains(v))
						}
						_ => false,
					};
					ensure!(whole, "a peeked read of a part of the input is not modelled");
					decoded = Some((*var, self.block(body)?.whole()?));
				}
				Stmt::Let {
					op: Op::Eval(_), ..
				}
				| Stmt::Do(Op::Guard { .. }) => {}
				_ => bail!("a peeked read of this form is not modelled"),
			}
		}
		let consumed = |var: VarId| match &body.ret {
			IrExpr::Tuple(items) => matches!(
				items.as_slice(),
				[_, IrExpr::TupleGet { tuple, index: 1 }]
					if matches!(tuple.as_ref(), IrExpr::Var(v) if *v == var)
			),
			_ => false,
		};
		match decoded {
			Some((var, shape)) if consumed(var) => {
				Ok(Flow::of(Shape::Skip.or(Shape::Fail).then(shape)))
			}
			_ => bail!("a peeked read of this form is not modelled"),
		}
	}

	fn call(&mut self, ty: TypeId, codec: &'static str) -> Result<Shape> {
		let elab = self.elab();
		let id = elab.resolve(ty);
		if elab.types.is_void(id) {
			return Ok(Shape::Skip);
		}
		let boxed = match self.memory {
			Some(memory) => memory.boxed(elab, self.owner, id)?,
			None => Shape::Skip,
		};
		Ok(self.work.callee(self.rt, id, codec, self.queue).then(boxed))
	}
}

impl Work {
	pub(super) fn indexed(&self) -> impl Iterator<Item = (TypeId, &'static str, usize)> {
		(self.indexes.iter()).map(|((id, codec), index)| (*id, *codec, *index))
	}

	fn callee(
		&mut self,
		rt: &CodecRuntime,
		id: TypeId,
		codec: &'static str,
		queue: &mut Vec<(TypeId, &'static str)>,
	) -> Shape {
		let elab = rt.elab;
		match rt.has_lowering(id, codec) || !reads(elab, id).is_empty() {
			true => Shape::Call(self.index(elab, id, codec, queue)),
			false => Shape::Native(self.native(elab, id)),
		}
	}

	fn modelled(
		&mut self,
		rt: &CodecRuntime,
		model: &WorkShape,
		memory: Option<&Memory>,
		queue: &mut Vec<(TypeId, &'static str)>,
	) -> Result<Shape> {
		let elab = rt.elab;
		let mut boxed = |inner: &WorkShape| -> Result<_> {
			Ok(Box::new(self.modelled(rt, inner, memory, queue)?))
		};
		Ok(match model {
			WorkShape::Read(n) => Shape::Read(*n),
			WorkShape::Take => Shape::Take,
			WorkShape::Steps(n) => Shape::Peek {
				steps: *n,
				blocks: Vec::new(),
			},
			WorkShape::Alloc(_) | WorkShape::Grow { .. } if memory.is_none() => Shape::Skip,
			WorkShape::Alloc(n) => Shape::Alloc(*n),
			WorkShape::Grow { count, size } => Shape::Grow {
				count: *count,
				size: *size,
			},
			WorkShape::Collect(item, element) => Shape::Many {
				least: 0,
				limit: None,
				growth: match (memory, element) {
					(None, _) => Growth::None,
					(_, Element::Bytes(size)) => Growth::Push(*size),
					(Some(memory), Element::Type(id)) => Growth::Push(memory.size(elab, *id)?),
				},
				item: boxed(item)?,
			},
			WorkShape::Skip => Shape::Skip,
			WorkShape::Fail => Shape::Fail,
			WorkShape::Type(id) => {
				let id = elab.resolve(*id);
				self.callee(rt, id, wire_codec(elab, id), queue)
			}
			WorkShape::Seq(parts) => (parts.iter())
				.map(|part| self.modelled(rt, part, memory, queue))
				.try_fold(Shape::Skip, |all, part| Ok::<_, anyhow::Error>(all.then(part?)))?,
			WorkShape::Any(arms) => {
				let arms = (arms.iter())
					.map(|arm| self.modelled(rt, arm, memory, queue))
					.collect::<Result<_>>()?;
				any(arms).unwrap_or(Shape::Fail)
			}
			WorkShape::Many(item) => Shape::Many {
				least: 0,
				limit: None,
				growth: Growth::None,
				item: boxed(item)?,
			},
			WorkShape::Sub(inner) => Shape::Sub(boxed(inner)?),
			WorkShape::Twice(inner) => Shape::Twice(boxed(inner)?),
		})
	}

	fn native(&mut self, elab: &Elaborator, id: TypeId) -> usize {
		if let Some(i) = self.native_indexes.get(&id) {
			return *i;
		}
		let least = match &elab.types[id].kind {
			TypeKind::Native(n) => {
				let nothing = n
					.attr("reads")
					.is_some_and(|v| v.iter().any(|v| v.as_str() == "nothing"));
				u64::from(!nothing)
			}
			TypeKind::Alias(_) => 0,
		};
		let name = lean_name(&elab.types[id].name.readable_name());
		let taken = |name: &str| self.natives.iter().any(|(n, _)| n == name);
		let name = (1..)
			.map(|i| match i {
				1 => name.clone(),
				i => format!("{name}{i}"),
			})
			.find(|name| !taken(name))
			.expect("a free name");
		self.natives.push((name, least));
		self.native_indexes.insert(id, self.natives.len() - 1);
		self.natives.len() - 1
	}

	fn index(
		&mut self,
		elab: &Elaborator,
		id: TypeId,
		codec: &'static str,
		queue: &mut Vec<(TypeId, &'static str)>,
	) -> usize {
		if let Some(i) = self.indexes.get(&(id, codec)) {
			return *i;
		}
		let i = self.types.len();
		self.types.push(Type {
			id,
			name: elab.types[id].name.readable_name(),
			shape: Shape::Fail,
		});
		self.indexes.insert((id, codec), i);
		queue.push((id, codec));
		i
	}

	fn fixed_steps(&self, shape: &Shape, depth: usize) -> Option<u64> {
		Some(match shape {
			Shape::Read(_) => 1,
			Shape::Peek { steps, .. } => *steps,
			Shape::Skip | Shape::Fail | Shape::Alloc(_) | Shape::Grow { .. } => 0,
			Shape::Again(inner) => self.fixed_steps(inner, depth)?,
			Shape::Call(i) if depth < self.types.len() => {
				self.fixed_steps(&self.types[*i].shape, depth + 1)? + 1
			}
			Shape::Seq(a, b) => self.fixed_steps(a, depth)? + self.fixed_steps(b, depth)?,
			Shape::Alt(a, b) => self.fixed_steps(a, depth)?.max(self.fixed_steps(b, depth)?),
			_ => return None,
		})
	}

	fn fixed_blocks(&self, shape: &Shape, depth: usize) -> Option<Vec<u64>> {
		Some(match shape {
			Shape::Alloc(n) => vec![*n],
			Shape::Peek { blocks, .. } => blocks.clone(),
			Shape::Read(_) | Shape::Skip | Shape::Fail => Vec::new(),
			Shape::Again(inner) => self.fixed_blocks(inner, depth)?,
			Shape::Call(i) if depth < self.types.len() => {
				self.fixed_blocks(&self.types[*i].shape, depth + 1)?
			}
			Shape::Seq(a, b) | Shape::Alt(a, b) => {
				[self.fixed_blocks(a, depth)?, self.fixed_blocks(b, depth)?].concat()
			}
			_ => return None,
		})
	}

	fn settled(&self, shape: &Shape) -> Result<Shape> {
		let both = |a: &Shape, b: &Shape| -> Result<_> {
			Ok((Box::new(self.settled(a)?), Box::new(self.settled(b)?)))
		};
		Ok(match shape {
			Shape::Again(inner) => {
				let fixed = "input that is read twice is only modelled for a fixed number of reads";
				Shape::Peek {
					steps: self.fixed_steps(inner, 0).context(fixed)?,
					blocks: self.fixed_blocks(inner, 0).context(fixed)?,
				}
			}
			Shape::Seq(a, b) => {
				let (a, b) = both(a, b)?;
				Shape::Seq(a, b)
			}
			Shape::Alt(a, b) => {
				let (a, b) = both(a, b)?;
				Shape::Alt(a, b)
			}
			Shape::Many {
				least,
				limit,
				growth,
				item,
			} => Shape::Many {
				least: *least,
				limit: *limit,
				growth: *growth,
				item: Box::new(self.settled(item)?),
			},
			Shape::Sub(inner) => Shape::Sub(Box::new(self.settled(inner)?)),
			Shape::Twice(inner) => Shape::Twice(Box::new(self.settled(inner)?)),
			other => other.clone(),
		})
	}

	fn settle(&mut self) -> Result<()> {
		let shapes: Vec<Shape> = (self.types.iter())
			.map(|t| {
				self.settled(&t.shape)
					.with_context(|| format!("modelling the work of {}", t.name))
			})
			.collect::<Result<_>>()?;
		for (t, shape) in self.types.iter_mut().zip(shapes) {
			t.shape = shape;
		}
		Ok(())
	}

	pub(super) fn least(&self, shape: &Shape, types: &[u64]) -> u64 {
		match shape {
			Shape::Read(n) => *n,
			Shape::Take
			| Shape::Rest
			| Shape::Alloc(_)
			| Shape::Grow { .. }
			| Shape::Skip
			| Shape::Peek { .. }
			| Shape::Again(_) => 0,
			Shape::Fail => u64::MAX,
			Shape::Native(i) => self.natives[*i].1,
			Shape::Call(i) => types[*i],
			Shape::Seq(a, b) => self.least(a, types).saturating_add(self.least(b, types)),
			Shape::Alt(a, b) => self.least(a, types).min(self.least(b, types)),
			Shape::Many { least, item, .. } => match least {
				0 => 0,
				n => self.least(item, types).saturating_mul(*n),
			},
			Shape::Sub(inner) | Shape::Twice(inner) => self.least(inner, types),
		}
	}

	pub(super) fn leasts(&self) -> Vec<u64> {
		let mut types = vec![u64::MAX; self.types.len()];
		loop {
			let next: Vec<u64> = (self.types.iter())
				.map(|t| self.least(&t.shape, &types))
				.collect();
			if next == types {
				return types;
			}
			types = next;
		}
	}

	fn check(&self, elab: &Elaborator) -> Result<()> {
		let types = self.leasts();
		for t in &self.types {
			self.check_loops(&t.shape, &types)
				.with_context(|| holder(elab, t))?;
		}
		Ok(())
	}

	fn check_loops(&self, shape: &Shape, types: &[u64]) -> Result<()> {
		match shape {
			Shape::Seq(a, b) | Shape::Alt(a, b) => {
				self.check_loops(a, types)?;
				self.check_loops(b, types)
			}
			Shape::Sub(inner) | Shape::Twice(inner) => self.check_loops(inner, types),
			Shape::Many { limit, item, .. } => {
				if limit.is_none() && self.least(item, types) == 0 {
					bail!(
						"its items ({}) may read nothing and their number has no bound of at most {LIMIT}, so a small input can make the decoder work without end; bound the count with `assert`",
						self.describe(item),
					);
				}
				self.check_loops(item, types)
			}
			_ => Ok(()),
		}
	}

	pub(super) fn describe(&self, shape: &Shape) -> String {
		match shape {
			Shape::Call(i) => self.types[*i].name.clone(),
			Shape::Native(i) => self.natives[*i].0.clone(),
			Shape::Seq(a, b) | Shape::Alt(a, b) => match (self.describe(a), self.describe(b)) {
				(a, b) if a.is_empty() || a == b => b,
				(a, b) if b.is_empty() => a,
				(a, b) => format!("{a}, {b}"),
			},
			Shape::Many { item, .. } => self.describe(item),
			Shape::Sub(inner) | Shape::Twice(inner) => self.describe(inner),
			_ => String::new(),
		}
	}

	fn bound(&self, slope: i128, shape: &Shape, types: Option<&[Option<Bound>]>) -> Option<Bound> {
		Some(match shape {
			Shape::Read(n) => Bound {
				ok: 1 - slope * i128::from(*n),
				error: 1,
			},
			Shape::Take | Shape::Rest => Bound { ok: 1, error: 1 },
			Shape::Native(_) if slope < PER_BYTE => return None,
			Shape::Native(i) => Bound {
				ok: PER_BYTE - (slope - PER_BYTE) * i128::from(self.natives[*i].1),
				error: PER_BYTE,
			},
			Shape::Again(_) => return None,
			Shape::Skip | Shape::Alloc(_) | Shape::Grow { .. } => Bound { ok: 0, error: 0 },
			Shape::Fail => Bound {
				ok: NEVER,
				error: 0,
			},
			Shape::Peek { steps, .. } => Bound {
				ok: (*steps).into(),
				error: (*steps).into(),
			},
			Shape::Call(i) => {
				let t = types?[*i].unwrap_or(Bound {
					ok: NEVER,
					error: 0,
				});
				Bound {
					ok: t.ok + 1,
					error: t.error + 1,
				}
			}
			Shape::Seq(a, b) => {
				let (a, b) = (self.bound(slope, a, types)?, self.bound(slope, b, types)?);
				Bound {
					ok: (a.ok + b.ok).max(NEVER),
					error: a.error.max(a.ok + b.error),
				}
			}
			Shape::Alt(a, b) => {
				let (a, b) = (self.bound(slope, a, types)?, self.bound(slope, b, types)?);
				Bound {
					ok: a.ok.max(b.ok),
					error: a.error.max(b.error),
				}
			}
			Shape::Many {
				least, limit, item, ..
			} => {
				let item = self.bound(slope, item, types)?;
				let last = (item.error + 1).max(0);
				if item.ok < 0 {
					Bound {
						ok: (i128::from(*least) * (item.ok + 1)).max(NEVER),
						error: last,
					}
				} else {
					let all = i128::from((*limit)?) * (item.ok + 1);
					Bound {
						ok: all,
						error: all + last,
					}
				}
			}
			Shape::Sub(inner) => self.bound(slope, inner, types)?,
			Shape::Twice(inner) => {
				let inner = self.bound(slope / 2, inner, None)?;
				let again = inner.error.max(0);
				Bound {
					ok: inner.ok + again,
					error: inner.error + again,
				}
			}
		})
	}

	fn solve(&self, slope: i128) -> Option<Vec<Bound>> {
		let mut types: Vec<Option<Bound>> = vec![None; self.types.len()];
		for _ in 0..=2 * self.types.len() + 2 {
			let mut changed = false;
			for i in 0..self.types.len() {
				let new = self.bound(slope, &self.types[i].shape, Some(&types))?;
				if new.ok > 1 << 60 || new.error > 1 << 60 {
					return None;
				}
				let same = types[i].is_some_and(|old| old.ok == new.ok && old.error == new.error);
				changed |= !same;
				types[i] = Some(new);
			}
			if !changed {
				return types.into_iter().collect();
			}
		}
		None
	}

	fn smallest(&self) -> Result<(i128, Vec<Bound>)> {
		let mut high = 1;
		while self.solve(high).is_none() {
			high *= 2;
			ensure!(
				high <= MAX_SLOPE,
				"no bound on the work of up to {MAX_SLOPE} steps per byte was found"
			);
		}
		let mut low = high / 2;
		while high - low > 1 {
			let middle = low + (high - low) / 2;
			match self.solve(middle).is_some() {
				true => high = middle,
				false => low = middle,
			}
		}
		let types = self.solve(high).expect("solved before");
		Ok((high, types))
	}
}

pub fn lean_name(readable: &str) -> String {
	readable
		.split(|c: char| !c.is_alphanumeric())
		.filter(|part| !part.is_empty())
		.map(|part| part.to_upper_camel_case())
		.collect()
}

fn write_shape(out: &mut Tokens, shape: &Shape) {
	match shape {
		Shape::Read(n) => quote_in!(*out => .read $(*n)),
		Shape::Take | Shape::Rest => quote_in!(*out => .take),
		Shape::Native(i) => quote_in!(*out => .native $(*i)),
		Shape::Skip | Shape::Alloc(_) | Shape::Grow { .. } => quote_in!(*out => .skip),
		Shape::Fail => quote_in!(*out => .fail),
		Shape::Peek { steps, .. } => quote_in!(*out => .peek $(*steps)),
		Shape::Again(_) => unreachable!("settled before"),
		Shape::Call(i) => quote_in!(*out => .call $(*i)),
		Shape::Seq(a, b) => {
			quote_in!(*out => .seq ($(ref o => write_shape(o, a))) ($(ref o => write_shape(o, b))))
		}
		Shape::Alt(a, b) => {
			quote_in!(*out => .alt ($(ref o => write_shape(o, a))) ($(ref o => write_shape(o, b))))
		}
		Shape::Many {
			least, limit, item, ..
		} => {
			quote_in!(*out => .many $(*least) $(most(*limit)) ($(ref o => write_shape(o, item))))
		}
		Shape::Sub(inner) => quote_in!(*out => .sub ($(ref o => write_shape(o, inner)))),
		Shape::Twice(inner) => quote_in!(*out => .twice ($(ref o => write_shape(o, inner)))),
	}
}

pub(super) fn most(limit: Option<u64>) -> Tokens {
	match limit {
		Some(n) => quote!((some $n)),
		None => quote!(none),
	}
}

pub(super) fn table(items: &[Tokens]) -> Tokens {
	let mut out = Tokens::new();
	write_table(&mut out, items, 0, 1);
	out
}

fn write_table(out: &mut Tokens, items: &[Tokens], at: usize, stride: usize) {
	let Some(item) = items.get(at) else {
		quote_in!(*out => .leaf);
		return;
	};
	quote_in! { *out =>
		(.node $(ref o => write_table(o, items, at + stride, 2 * stride)) $item $(ref o => write_table(o, items, at + 2 * stride, 2 * stride)))
	}
}

pub(super) fn pair(ok: i128, error: i128) -> Tokens {
	quote!($("⟨")$ok, $error$("⟩"))
}

pub(super) fn doc(name: &str) -> Tokens {
	quote!($("/--") $(name.replace("-/", "")) $("-/"))
}

pub(super) fn scan<'a, 'r>(
	elab: &'a Elaborator<'a>,
	roots: &'r [(TypeId, String)],
	memory: Option<&Memory<'a>>,
) -> Result<(Work, Vec<(&'r String, usize)>)> {
	let rt = CodecRuntime::new(elab);
	let mut work = Work::default();
	let mut queue = Vec::new();
	let mut root_indexes = Vec::new();
	for (id, name) in roots {
		let resolved = elab.resolve(*id);
		let codec = wire_codec(elab, resolved);
		ensure!(
			rt.has_lowering(resolved, codec),
			"{} has no {codec} codec to model",
			elab.types[*id].name.readable_name()
		);
		let index = work.index(elab, resolved, codec, &mut queue);
		root_indexes.push((name, index));
	}
	while let Some((id, codec)) = queue.pop() {
		let name = elab.types[id].name.readable_name();
		let index = work.indexes[&(id, codec)];
		let written = match &elab.types[id].kind {
			TypeKind::Native(native) => (elab.reg.work_model_of(native))
				.map(|model| model.decode(native))
				.transpose()
				.with_context(|| format!("modelling the work of {name}"))?,
			TypeKind::Alias(_) => None,
		};
		if let Some(model) = written {
			work.types[index].shape = work
				.modelled(&rt, &model, memory, &mut queue)
				.with_context(|| format!("modelling the work of {name}"))?;
			continue;
		}
		if !rt.has_lowering(id, codec) {
			let models = reads(elab, id);
			let read_like: Vec<String> = (models.iter())
				.map(|model| elab.types[*model].name.readable_name())
				.collect();
			let model = WorkShape::Any(models.iter().copied().map(WorkShape::Type).collect());
			let shape = work.modelled(&rt, &model, memory, &mut queue)?;
			work.types[index].name =
				format!("{name}, a native that reads like {}", read_like.join(" or "));
			work.types[index].shape = shape;
			continue;
		}
		let ir = rt.lower(id, codec)?;
		let env = RangeEnv::new(
			&ir.decode,
			Some(id),
			ir.params.iter().cloned(),
			elab.types,
			elab.reg,
		);
		let mut scan = Scan {
			rt: &rt,
			work: &mut work,
			queue: &mut queue,
			env,
			rewinds: BTreeMap::new(),
			owner: id,
			lists: BTreeMap::new(),
			memory,
		};
		let shape = scan
			.block(&ir.decode)
			.and_then(Flow::whole)
			.with_context(|| format!("modelling the work of {name}"))?;
		work.types[index].shape = shape;
	}
	work.settle()?;
	Ok((work, root_indexes))
}

pub fn generate(elab: &Elaborator, roots: &[(TypeId, String)]) -> Result<Tokens> {
	let (work, root_indexes) = scan(elab, roots, None)?;
	work.check(elab)?;
	let (slope, bounds) = work.smallest()?;
	Ok(write(&work, &root_indexes, slope, &bounds))
}

fn write(work: &Work, roots: &[(&String, usize)], slope: i128, bounds: &[Bound]) -> Tokens {
	let mut out = Tokens::new();
	for (i, t) in work.types.iter().enumerate() {
		quote_in! { out =>
			$(doc(&t.name))
			def shape$i : Work.Shape :=
				$(ref o => write_shape(o, &t.shape))
		}
		out.line();
	}
	let shapes: Vec<Tokens> = (0..work.types.len()).map(|i| quote!(shape$i)).collect();
	let types: Vec<Tokens> = bounds.iter().map(|b| pair(b.ok, b.error)).collect();
	quote_in! { out =>
		def shapes : Work.Table Work.Shape :=
			$(table(&shapes))

		def bounds : Work.Bounds where
			slope := $slope
			natives := $(work.native_leasts())
			types := $(table(&types))

		$(work.assumed())
		structure Unjustified (run : Work.Native) : Prop where
			$(for (i, (name, least)) in work.natives.iter().enumerate() join($['\r']) => $(field(name)) : Work.Reads run $i $(*least))

		theorem shapes_agree : shapes.agrees bounds bounds.types = true := by
			decide +kernel

		theorem Unjustified.reads {run : Work.Native} (natives : Unjustified run) :
			$("∀") i n, bounds.natives.get i = some n $("→") Work.Reads run i n :=
			Work.Table.All.get (P := Work.Reads run) (at_ := fun i => i) (t := bounds.natives) $(work.native_proofs())
	}
	out.line();
	for (name, i) in roots {
		let b = bounds[*i];
		let ok = (b.ok + 1).max(0);
		let all = (b.error + 1).max(ok);
		let le = "≤";
		let and = "∧";
		quote_in! { out =>
			$(format!("/-- Decoding `len` units of input takes at most `{slope} * len + {all}` steps, whether it fails or"))
			$("not, and decodes no more items than that. A decoder that read `used` of them took at most")
			$(format!("`{slope} * used + {ok}`. -/"))
			theorem $(name.as_str()).decode_work {run : Work.Native} (natives : Unjustified run)
				{len used items steps : Nat} {ok : Bool}
				(h : Work.Run shapes run (.call $(*i)) len used items steps ok) :
				used $le len $and items $le steps $and steps $le $slope * len + $all $and
					(ok = true $("→") steps $le $slope * used + $ok) :=
				Work.Run.total (b := bounds) shapes_agree natives.reads h
					(x := $(pair(b.ok + 1, b.error + 1))) (by decide +kernel) (by decide) (by decide) (by decide)
		}
		out.line();
	}
	out
}

impl Work {
	pub(super) fn native_leasts(&self) -> Tokens {
		let leasts: Vec<Tokens> = self.natives.iter().map(|(_, n)| quote!($(*n))).collect();
		table(&leasts)
	}
	pub(super) fn native_proofs(&self) -> Tokens {
		let proofs: Vec<Tokens> = (self.natives.iter())
			.map(|(name, _)| quote!(natives.$(field(name))))
			.collect();
		table(&proofs)
	}
	pub(super) fn assumed(&self) -> Tokens {
		match self.natives.is_empty() {
			true => quote!($("/-- Every native has a model, so nothing is assumed. -/")),
			false => quote! {
				$("/-- UNJUSTIFIED: natives without a model. Nothing supports these numbers but the word of whoever")
				$("wrote the native. -/")
			},
		}
	}
}

pub(super) fn field(name: &str) -> String {
	let mut chars = name.chars();
	let first = chars.next().unwrap_or('n').to_lowercase().to_string();
	format!("«{first}{}»", chars.as_str())
}
