use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::ast::Ident;
use crate::codec::{CodecRuntime, IrType};
use crate::generator::boxing::{Boxed, visit_type};
use crate::generator::rust::size;
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::expr::Elaborator;
use crate::specializer::{Embed, SlotVisitor};
use crate::struct_ir::{MAX_STACK_ARRAY, SeqLen, Type as Structure, resolve_struct_ir};

use super::work::{self, Growth, Shape, Work, field, holder, write_table};

const LEAN_MEMORY_PRELUDE: &str = include_str!("memory.lean");

const MAX_SLOPE: i128 = 1 << 20;
const NEVER: i128 = -(1 << 62);
const UNSOLVED: i128 = 1 << 50;
const LISTED: usize = 200;
/// What one block costs, so that a factor can be a part of a block.
const BLOCK: u64 = 16;

/// What is counted for each block a decoder allocates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cost {
	Bytes,
	Blocks,
	/// The bytes with those glibc adds: a header of 8, blocks of 32 at least, in steps of 16.
	Heap,
}

impl Cost {
	const ALL: [Self; 3] = [Self::Bytes, Self::Blocks, Self::Heap];

	fn prefix(self) -> &'static str {
		match self {
			Self::Bytes => "memory",
			Self::Blocks => "blocks",
			Self::Heap => "heap",
		}
	}
	fn block(self, bytes: u64) -> u64 {
		match self {
			_ if bytes == 0 => 0,
			Self::Bytes => bytes,
			Self::Blocks => BLOCK,
			Self::Heap => ((bytes + 23) / 16 * 16).max(32),
		}
	}
	/// A block of any length: what it costs at all, and for each byte.
	fn bytes(self) -> (u64, u64) {
		match self {
			Self::Bytes => (0, 1),
			Self::Blocks => (BLOCK, 0),
			Self::Heap => (31, 1),
		}
	}
	/// One block for all items: what it costs at all, and for each item.
	fn list(self, size: u64) -> (u64, u64) {
		match self {
			_ if size == 0 => (0, 0),
			Self::Bytes => (0, size),
			Self::Blocks => (BLOCK, 0),
			Self::Heap => (32u64.saturating_sub(size).max(23), size),
		}
	}
	/// A growing `Vec` has room for 4 items (8 of a byte, 1 above 1024 bytes) and then
	/// doubles. While it is copied the old and the new block are there, three times the
	/// items at most. It moves once for every four items at most, that is
	/// 1 + ceil(log2(n / 4)) <= 1 + (n - 1) / 4.
	fn push(self, size: u64) -> (u64, u64) {
		match (self, size) {
			(_, 0) => (0, 0),
			(Self::Bytes, 1) => (5, 3),
			(Self::Bytes, size) => (size, 3 * size),
			(Self::Blocks, 1025..) => (0, BLOCK),
			(Self::Blocks, _) => (BLOCK * 3 / 4, BLOCK / 4),
			(Self::Heap, 1) => (28, 9),
			(Self::Heap, size) => (size + 23, 3 * size + 6),
		}
	}
	/// A node of a `BTreeMap` holds 11 entries, 12 edges, a parent and its length. An entry
	/// adds at most a leaf and an inner node.
	fn entry(self, size: u64) -> u64 {
		let nodes = 11 * (size.next_multiple_of(8) + 8) + 112;
		match self {
			Self::Bytes => nodes,
			Self::Blocks => 2 * BLOCK,
			Self::Heap => nodes + 46,
		}
	}
	fn grown(self, count: u64, size: u64) -> u64 {
		let (first, each) = self.push(size);
		match self {
			Self::Blocks => BLOCK * (1 + count.div_ceil(4).next_power_of_two().ilog2() as u64),
			_ => first + each * count,
		}
	}
	fn per_byte(self) -> i128 {
		match self {
			Self::Bytes => 64,
			Self::Blocks => BLOCK.into(),
			Self::Heap => 96,
		}
	}
}

pub(super) struct Memory<'a> {
	elab: &'a Elaborator<'a>,
	sizes: BTreeMap<TypeId, u64>,
	boxed: Boxed,
}

struct Slots(Vec<(Ident, TypeId)>);

impl SlotVisitor for Slots {
	fn slot(&mut self, name: &Ident, target: TypeId, _embed: Embed) {
		self.0.push((name.clone(), target));
	}
}

impl<'a> Memory<'a> {
	fn new(elab: &'a Elaborator<'a>) -> Result<Self> {
		let all = elab.types.with_hidden();
		let mut boxed = size::boxed(elab.types, elab.reg)?;
		boxed.extend(
			(size::boxed(&all, elab.reg)?.into_iter())
				.filter(|(owner, _)| !elab.types.0.contains_key(owner)),
		);
		Ok(Self {
			elab,
			sizes: size::sizes(&all, elab.reg, &boxed)?,
			boxed,
		})
	}

	fn slots(&self, id: TypeId) -> Vec<(Ident, TypeId)> {
		let mut slots = Slots(Vec::new());
		let _ = visit_type(self.elab.types, self.elab.reg, id, &mut slots);
		slots.0
	}

	pub(super) fn size(&self, elab: &Elaborator, id: TypeId) -> Result<u64> {
		if let Some(size) = self.sizes.get(&id) {
			return Ok(*size);
		}
		let mut seen = BTreeSet::new();
		let mut queue = vec![id];
		while let Some(id) = queue.pop() {
			let id = elab.resolve(id);
			if !seen.insert(id) || self.sizes.contains_key(&id) {
				continue;
			}
			let inner = self.slots(id);
			if inner.is_empty() {
				bail!(
					"the size of the native {} is not known, state it: `repr(rust::default) {{ layout(size: ..); }};`",
					elab.types[id].name.readable_name(),
				);
			}
			queue.extend(inner.into_iter().map(|(_, target)| target));
		}
		bail!("the size of {} is not known", elab.types[id].name.readable_name())
	}

	fn structure(&self, id: TypeId) -> Structure {
		resolve_struct_ir(self.elab.types, self.elab.reg, id).ty
	}

	/// True if the value lies in its owner, without a buffer of its own.
	pub(super) fn inline(&self, id: TypeId) -> bool {
		!matches!(
			self.structure(id),
			Structure::Seq { len: SeqLen::Dynamic, .. }
		) && !matches!(
			self.structure(id),
			Structure::Seq { len: SeqLen::Fixed(n), .. } if n > MAX_STACK_ARRAY
		)
	}

	pub(super) fn boxed(&self, elab: &Elaborator, owner: TypeId, target: TypeId) -> Result<Shape> {
		let boxed = (self.slots(owner).into_iter()).any(|(slot, to)| {
			elab.resolve(to) == target && self.boxed.contains(&(owner, slot))
		});
		match boxed {
			true => Ok(Shape::Alloc(self.size(elab, target)?)),
			false => Ok(Shape::Skip),
		}
	}

	fn size_of(&self, ty: &IrType) -> Result<u64> {
		Ok(match ty {
			IrType::Pds(id) => self.size(self.elab, *id)?,
			IrType::Tuple(parts) => {
				let sizes = parts.iter().map(|part| self.size_of(part));
				sizes.sum::<Result<u64>>()?
			}
			IrType::Unit => 0,
			IrType::Bool => 1,
			IrType::Int(_) | IrType::Float(_) => 16,
			IrType::Bytes | IrType::Bits | IrType::String | IrType::List(_) => 24,
			IrType::Option(inner) => self.size_of(inner)? + 8,
		})
	}

	pub(super) fn growth(
		&self,
		rt: &CodecRuntime,
		owner: TypeId,
		items: &[&IrType],
		counted: bool,
	) -> Result<Growth> {
		if items.is_empty() {
			return Ok(Growth::None);
		}
		match self.structure(owner) {
			Structure::Seq { len: SeqLen::Fixed(n), .. } if n <= MAX_STACK_ARRAY => {
				return Ok(Growth::None);
			}
			Structure::Map { .. } => {
				let entry = (items.iter())
					.find(|item| matches!(item, IrType::Tuple(_)))
					.context("a map without entries")?;
				return Ok(Growth::Map(self.size_of(entry)?));
			}
			_ => {}
		}
		let elab = self.elab;
		let reserves = match &elab.types[owner].kind {
			TypeKind::Native(native) => (native.specializer.as_ref())
				.and_then(|(name, _)| elab.reg.codec_lowering_of(native, name.as_str(), "bytes"))
				.is_some_and(|lowering| lowering.reserves()),
			TypeKind::Alias(_) => false,
		};
		if let ([IrType::Pds(item)], true, true) = (items, counted, reserves) {
			return Ok(Growth::Reserved {
				least: rt.min_size("bytes", *item) as u64,
				size: self.size(elab, *item)?,
			});
		}
		let sizes = items.iter().map(|item| self.size_of(item));
		Ok(Growth::Push(sizes.sum::<Result<u64>>()?))
	}
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Bound {
	ok: i128,
	error: i128,
}

/// A decoder with what it costs in one of the measures.
#[derive(Debug, Clone)]
enum Cell {
	Read(u64),
	Take { fixed: u64, each: u64 },
	Alloc(u64),
	Native(usize),
	Skip,
	Fail,
	Call(usize),
	Seq(Box<Cell>, Box<Cell>),
	Alt(Box<Cell>, Box<Cell>),
	Many {
		least: u64,
		limit: Option<u64>,
		weight: u64,
		item: Box<Cell>,
	},
	List {
		least: u64,
		limit: Option<u64>,
		claim: u64,
		fixed: u64,
		size: u64,
		item: Box<Cell>,
	},
	Sub(Box<Cell>),
	Twice(Box<Cell>),
}

impl Cell {
	fn then(self, next: Self) -> Self {
		match (self, next) {
			(Self::Skip, next) => next,
			(first, Self::Skip) => first,
			(first, next) => Self::Seq(Box::new(first), Box::new(next)),
		}
	}
	fn alloc(cost: u64) -> Self {
		match cost {
			0 => Self::Skip,
			n => Self::Alloc(n),
		}
	}
	fn calls(&self, out: &mut Vec<usize>) {
		match self {
			Self::Call(i) => out.push(*i),
			Self::Seq(a, b) | Self::Alt(a, b) => {
				a.calls(out);
				b.calls(out);
			}
			Self::Many { item, .. } | Self::List { item, .. } => item.calls(out),
			Self::Sub(inner) | Self::Twice(inner) => inner.calls(out),
			_ => {}
		}
	}
	fn write(&self, out: &mut String) {
		let most = |limit: &Option<u64>| match limit {
			Some(n) => format!("(some {n})"),
			None => "none".to_owned(),
		};
		let (head, inner) = match self {
			Self::Read(n) => (format!(".read {n}"), vec![]),
			Self::Take { fixed, each } => (format!(".take {fixed} {each}"), vec![]),
			Self::Alloc(n) => (format!(".alloc {n}"), vec![]),
			Self::Native(i) => (format!(".native {i}"), vec![]),
			Self::Skip => (".skip".to_owned(), vec![]),
			Self::Fail => (".fail".to_owned(), vec![]),
			Self::Call(i) => (format!(".call {i}"), vec![]),
			Self::Seq(a, b) => (".seq".to_owned(), vec![a, b]),
			Self::Alt(a, b) => (".alt".to_owned(), vec![a, b]),
			Self::Many {
				least,
				limit,
				weight,
				item,
			} => (format!(".many {least} {} {weight}", most(limit)), vec![item]),
			Self::List {
				least,
				limit,
				claim,
				fixed,
				size,
				item,
			} => (
				format!(".list {least} {} {claim} {fixed} {size}", most(limit)),
				vec![item],
			),
			Self::Sub(inner) => (".sub".to_owned(), vec![inner]),
			Self::Twice(inner) => (".twice".to_owned(), vec![inner]),
		};
		out.push_str(&head);
		for inner in inner {
			out.push_str(" (");
			inner.write(out);
			out.push(')');
		}
	}
}

struct Priced<'w> {
	work: &'w Work,
	leasts: &'w [u64],
	cost: Cost,
}

impl Priced<'_> {
	fn cell(&self, shape: &Shape) -> Cell {
		let boxed = |shape: &Shape| Box::new(self.cell(shape));
		let cost = self.cost;
		match shape {
			Shape::Read(n) => Cell::Read(*n),
			Shape::Take | Shape::Rest => {
				let (fixed, each) = cost.bytes();
				Cell::Take { fixed, each }
			}
			Shape::Alloc(n) => Cell::alloc(cost.block(*n)),
			Shape::Grow { count, size } => Cell::alloc(cost.grown(*count, *size)),
			Shape::Peek { blocks, .. } => {
				Cell::alloc(blocks.iter().map(|bytes| cost.block(*bytes)).sum())
			}
			Shape::Native(i) => Cell::Native(*i),
			Shape::Skip => Cell::Skip,
			Shape::Fail => Cell::Fail,
			Shape::Again(_) => unreachable!("settled before"),
			Shape::Call(i) => Cell::Call(*i),
			Shape::Seq(a, b) => self.cell(a).then(self.cell(b)),
			Shape::Alt(a, b) => Cell::Alt(boxed(a), boxed(b)),
			Shape::Sub(inner) => Cell::Sub(boxed(inner)),
			Shape::Twice(inner) => Cell::Twice(boxed(inner)),
			Shape::Many {
				least,
				limit,
				growth,
				item,
			} => {
				let limit = limit.filter(|_| {
					matches!(growth, Growth::Push(_)) || self.work.least(item, self.leasts) == 0
				});
				let item = self.cell(item);
				let many = |least, limit, weight, item| Cell::Many {
					least,
					limit,
					weight,
					item: Box::new(item),
				};
				match growth {
					Growth::None => many(*least, limit, 0, item),
					Growth::Map(size) => many(*least, limit, cost.entry(*size), item),
					Growth::Push(size) => {
						let (first, each) = cost.push(*size);
						if first == 0 || limit == Some(0) {
							return many(*least, limit, each, item);
						}
						let rest = many(
							least.saturating_sub(1),
							limit.map(|n| n - 1),
							each,
							item.clone(),
						);
						let some = item.then(Cell::Alloc(first + each)).then(rest);
						match least {
							0 => Cell::Alt(Box::new(Cell::Skip), Box::new(some)),
							_ => some,
						}
					}
					Growth::Reserved { least: claim, size } => {
						let (fixed, size) = cost.list(*size);
						Cell::List {
							least: *least,
							limit,
							claim: *claim,
							fixed,
							size,
							item: Box::new(item),
						}
					}
				}
			}
		}
	}
}

struct Solver<'w> {
	work: &'w Work,
	cost: Cost,
	cells: Vec<Cell>,
	/// Types that reach each other, those they need first.
	groups: Vec<Vec<usize>>,
	group: Vec<usize>,
	solved: BTreeMap<i128, Vec<Option<Result<(), Failure>>>>,
	bounds: BTreeMap<i128, Vec<Option<Bound>>>,
}

#[derive(Debug, Clone)]
enum Failure {
	/// Input can't pay for the items of a loop in this type.
	Items(usize, usize),
	/// The bound of a recursive type grows without end.
	Grows(usize),
}

fn components(cells: &[Cell]) -> Vec<Vec<usize>> {
	struct Search<'c> {
		cells: &'c [Cell],
		index: Vec<Option<usize>>,
		low: Vec<usize>,
		on: Vec<bool>,
		stack: Vec<usize>,
		next: usize,
		out: Vec<Vec<usize>>,
	}
	impl Search<'_> {
		fn visit(&mut self, v: usize) {
			self.index[v] = Some(self.next);
			self.low[v] = self.next;
			self.next += 1;
			self.stack.push(v);
			self.on[v] = true;
			let mut to = Vec::new();
			self.cells[v].calls(&mut to);
			for w in to {
				match self.index[w] {
					None => {
						self.visit(w);
						self.low[v] = self.low[v].min(self.low[w]);
					}
					Some(index) if self.on[w] => self.low[v] = self.low[v].min(index),
					Some(_) => {}
				}
			}
			if Some(self.low[v]) == self.index[v] {
				let at = self.stack.iter().rposition(|w| *w == v).expect("on the stack");
				let group = self.stack.split_off(at);
				for w in &group {
					self.on[*w] = false;
				}
				self.out.push(group);
			}
		}
	}
	let n = cells.len();
	let mut search = Search {
		cells,
		index: vec![None; n],
		low: vec![0; n],
		on: vec![false; n],
		stack: Vec::new(),
		next: 0,
		out: Vec::new(),
	};
	for v in 0..n {
		if search.index[v].is_none() {
			search.visit(v);
		}
	}
	search.out
}

impl<'w> Solver<'w> {
	fn new(work: &'w Work, leasts: &'w [u64], cost: Cost) -> Self {
		let priced = Priced { work, leasts, cost };
		let cells: Vec<Cell> = work.types.iter().map(|t| priced.cell(&t.shape)).collect();
		let groups = components(&cells);
		let mut group = vec![0; cells.len()];
		for (g, types) in groups.iter().enumerate() {
			for i in types {
				group[*i] = g;
			}
		}
		Self {
			work,
			cost,
			cells,
			groups,
			group,
			solved: BTreeMap::new(),
			bounds: BTreeMap::new(),
		}
	}

	fn reachable(&self, root: usize) -> Vec<usize> {
		let mut seen = BTreeSet::from([root]);
		let mut order = vec![root];
		let mut at = 0;
		while let Some(i) = order.get(at).copied() {
			let mut next = Vec::new();
			self.cells[i].calls(&mut next);
			order.extend(next.into_iter().filter(|i| seen.insert(*i)));
			at += 1;
		}
		order
	}

	fn groups_of(&self, root: usize) -> BTreeSet<usize> {
		self.reachable(root).into_iter().map(|i| self.group[i]).collect()
	}

	/// The bound of a cell, as `Bounds.of` computes it. An error names the type of the items
	/// which cost more than their input pays for.
	fn bound(
		&self,
		slope: i128,
		cell: &Cell,
		types: Option<&[Option<Bound>]>,
	) -> Result<Bound, usize> {
		let named = |item: &Cell| {
			let mut calls = Vec::new();
			item.calls(&mut calls);
			calls.last().copied().unwrap_or(usize::MAX)
		};
		Ok(match cell {
			Cell::Read(n) => Bound {
				ok: -slope * i128::from(*n),
				error: 0,
			},
			Cell::Take { fixed, each } => match slope < i128::from(*each) {
				true => return Err(usize::MAX),
				false => Bound {
					ok: (i128::from(fixed + each) - slope).max(0),
					error: 0,
				},
			},
			Cell::Skip => Bound { ok: 0, error: 0 },
			Cell::Alloc(n) => Bound {
				ok: (*n).into(),
				error: (*n).into(),
			},
			Cell::Native(i) => match self.cost.per_byte() {
				per_byte if slope < per_byte => return Err(usize::MAX),
				per_byte => Bound {
					ok: per_byte - (slope - per_byte) * i128::from(self.work.natives[*i].1),
					error: per_byte,
				},
			},
			Cell::Fail => Bound {
				ok: NEVER,
				error: 0,
			},
			Cell::Call(i) => match types {
				Some(types) => types[*i].unwrap_or(Bound {
					ok: NEVER,
					error: 0,
				}),
				None => return Err(*i),
			},
			Cell::Seq(a, b) => {
				let (a, b) = (self.bound(slope, a, types)?, self.bound(slope, b, types)?);
				Bound {
					ok: (a.ok + b.ok).max(NEVER),
					error: a.error.max(a.ok + b.error),
				}
			}
			Cell::Alt(a, b) => {
				let (a, b) = (self.bound(slope, a, types)?, self.bound(slope, b, types)?);
				Bound {
					ok: a.ok.max(b.ok),
					error: a.error.max(b.error),
				}
			}
			Cell::Many {
				least,
				limit,
				weight,
				item,
			} => {
				let x = self.bound(slope, item, types)?;
				let (each, error) = (x.ok + i128::from(*weight), x.error.max(0));
				if each <= 0 {
					return Ok(Bound {
						ok: (i128::from(*least) * each).max(NEVER),
						error,
					});
				}
				let all = i128::from(limit.ok_or_else(|| named(item))?) * each;
				Bound {
					ok: all,
					error: all + error,
				}
			}
			Cell::List {
				least,
				limit,
				claim,
				fixed,
				size,
				item,
			} => {
				let x = self.bound(slope, item, types)?;
				let (fixed, size) = (i128::from(*fixed), i128::from(*size));
				let (each, error) = (x.ok + size, x.error.max(0));
				if each <= 0 && size <= slope * i128::from(*claim) {
					return Ok(Bound {
						ok: match least {
							0 => (fixed + each).max(0),
							least => (fixed + i128::from(*least) * each).max(NEVER),
						},
						error: fixed + error + size,
					});
				}
				let n = i128::from(limit.ok_or_else(|| named(item))?);
				Bound {
					ok: fixed + n * each.max(0),
					error: fixed + n * (size + x.ok.max(0)) + error,
				}
			}
			Cell::Sub(inner) => self.bound(slope, inner, types)?,
			Cell::Twice(inner) => {
				let inner = self.bound(slope / 2, inner, None)?;
				let again = inner.error.max(0);
				Bound {
					ok: inner.ok + again,
					error: inner.error + again,
				}
			}
		})
	}

	fn solve_group(&self, slope: i128, group: &[usize], types: &mut [Option<Bound>]) -> Result<(), Failure> {
		for _ in 0..=8 * group.len() + 50 {
			let mut changed = false;
			for i in group {
				let new = self
					.bound(slope, &self.cells[*i], Some(types))
					.map_err(|item| Failure::Items(*i, item))?;
				if new.ok > UNSOLVED || new.error > UNSOLVED {
					return Err(Failure::Grows(*i));
				}
				changed |= types[*i] != Some(new);
				types[*i] = Some(new);
			}
			if !changed {
				return Ok(());
			}
		}
		Err(Failure::Grows(group[0]))
	}

	fn solve(&mut self, slope: i128, groups: &BTreeSet<usize>) -> Result<(), Failure> {
		let mut types = (self.bounds.remove(&slope)).unwrap_or_else(|| vec![None; self.cells.len()]);
		let mut solved = (self.solved.remove(&slope)).unwrap_or_else(|| vec![None; self.groups.len()]);
		let mut result = Ok(());
		for g in groups {
			let of = solved[*g]
				.get_or_insert_with(|| self.solve_group(slope, &self.groups[*g], &mut types));
			if let Err(failure) = of {
				result = Err(failure.clone());
				break;
			}
		}
		self.bounds.insert(slope, types);
		self.solved.insert(slope, solved);
		result
	}

	fn smallest(&mut self, root: usize) -> Result<(i128, Option<Failure>), Failure> {
		let groups = self.groups_of(root);
		let mut low = 0;
		let mut cause = None;
		let mut high = 1;
		while let Err(failure) = self.solve(high, &groups) {
			if high >= MAX_SLOPE {
				return Err(failure);
			}
			cause = Some(failure);
			low = high;
			high *= 2;
		}
		while high - low > 1 {
			let middle = low + (high - low) / 2;
			match self.solve(middle, &groups) {
				Ok(()) => high = middle,
				Err(failure) => {
					cause = Some(failure);
					low = middle;
				}
			}
		}
		Ok((high, cause))
	}

	fn path(&self, from: usize, to: usize) -> Vec<&str> {
		let mut before = BTreeMap::new();
		let mut queue = VecDeque::from([from]);
		while let Some(i) = queue.pop_front() {
			if i == to {
				break;
			}
			let mut next = Vec::new();
			self.cells[i].calls(&mut next);
			for n in next {
				if n != from && !before.contains_key(&n) {
					before.insert(n, i);
					queue.push_back(n);
				}
			}
		}
		let mut path = vec![to];
		while let Some(i) = before.get(path.last().expect("not empty")) {
			path.push(*i);
		}
		path.iter().rev().map(|i| self.work.types[*i].name.as_str()).collect()
	}

	/// Follows what costs most for its input, down to a block or a list.
	fn costly(&self, slope: i128, cell: &Cell, seen: &mut Vec<usize>) {
		let types = self.bounds.get(&slope);
		let ok = |cell: &Cell| {
			let types = types.map(Vec::as_slice);
			self.bound(slope, cell, types).map_or(i128::MAX, |b| b.ok)
		};
		match cell {
			Cell::Call(i) if !seen.contains(i) => {
				seen.push(*i);
				self.costly(slope, &self.cells[*i], seen);
			}
			Cell::Alt(a, b) | Cell::Seq(a, b) => match ok(b) > ok(a) {
				true => self.costly(slope, b, seen),
				false => self.costly(slope, a, seen),
			},
			Cell::Many { item, .. } | Cell::List { item, .. } => self.costly(slope, item, seen),
			Cell::Sub(inner) | Cell::Twice(inner) => self.costly(slope, inner, seen),
			_ => {}
		}
	}

	fn explain(&self, root: usize, slope: i128, failure: &Failure) -> (usize, String) {
		let at = match failure {
			Failure::Items(at, _) | Failure::Grows(at) => *at,
		};
		let mut path = self.path(root, at);
		let mut costly = vec![at];
		if let Failure::Items(_, item) = failure
			&& *item < self.cells.len()
		{
			self.costly(slope, &Cell::Call(*item), &mut costly);
		}
		let costly = costly.iter().skip(1);
		path.extend(costly.map(|i| self.work.types[*i].name.as_str()));
		(at, path.join(" / "))
	}
}

fn lists(work: &Work, leasts: &[u64], name: &str, shape: &Shape, out: &mut BTreeSet<(u64, String)>) {
	match shape {
		Shape::Many { growth, item, .. } => {
			let read = || work.least(item, leasts);
			let (size, least) = match growth {
				Growth::None => (0, 1),
				Growth::Push(size) => (4 * size, read()),
				Growth::Map(size) => (Cost::Bytes.entry(*size), read()),
				Growth::Reserved { least, size } => (*size, *least),
			};
			if size > 0 {
				let item = work.describe(item);
				out.insert((
					size.div_ceil(least.max(1)),
					format!("{name}: {item}, {size} for {least}"),
				));
			}
			lists(work, leasts, name, item, out);
		}
		Shape::Seq(a, b) | Shape::Alt(a, b) => {
			lists(work, leasts, name, a, out);
			lists(work, leasts, name, b, out);
		}
		Shape::Sub(inner) | Shape::Twice(inner) => lists(work, leasts, name, inner, out),
		_ => {}
	}
}

fn reads_rest(work: &Work) -> Vec<bool> {
	fn reads(shape: &Shape, types: &[bool]) -> bool {
		match shape {
			Shape::Rest => true,
			Shape::Call(i) => types[*i],
			Shape::Seq(a, b) | Shape::Alt(a, b) => reads(a, types) || reads(b, types),
			Shape::Many { item, .. } => reads(item, types),
			_ => false,
		}
	}
	let mut types = vec![false; work.types.len()];
	loop {
		let next: Vec<bool> = work.types.iter().map(|t| reads(&t.shape, &types)).collect();
		if next == types {
			return types;
		}
		types = next;
	}
}

fn rest_in_items(shape: &Shape, rest: &[bool]) -> bool {
	fn direct(shape: &Shape, rest: &[bool]) -> bool {
		match shape {
			Shape::Rest => true,
			Shape::Call(i) => rest[*i],
			Shape::Seq(a, b) | Shape::Alt(a, b) => direct(a, rest) || direct(b, rest),
			Shape::Many { item, .. } => direct(item, rest),
			_ => false,
		}
	}
	match shape {
		Shape::Many {
			growth: Growth::Reserved { least: 1.., .. },
			item,
			..
		} => direct(item, rest) || rest_in_items(item, rest),
		Shape::Many { item, .. } | Shape::Sub(item) | Shape::Twice(item) => {
			rest_in_items(item, rest)
		}
		Shape::Seq(a, b) | Shape::Alt(a, b) => rest_in_items(a, rest) || rest_in_items(b, rest),
		_ => false,
	}
}

struct Root<'w> {
	name: &'w str,
	index: usize,
	slope: i128,
	most: i128,
	path: String,
}

pub(super) fn generate<'a>(
	elab: &'a Elaborator<'a>,
	roots: &[(TypeId, String)],
) -> Result<(String, String)> {
	let memory = Memory::new(elab)?;
	let (work, indexes) = work::scan(elab, roots, Some(&memory))?;
	let rest = reads_rest(&work);
	for t in &work.types {
		ensure!(
			!rest_in_items(&t.shape, &rest),
			"{}: an item of a list reads the rest of the input, which is not modelled",
			t.name
		);
	}
	let leasts = work.leasts();
	for (id, codec, index) in work.indexed() {
		let (t, least) = (&work.types[index], &leasts[index]);
		if let Some(stated) = elab.types.stated_least(id, codec) {
			ensure!(
				stated <= *least,
				"{} is stated to read at least {} bytes, but its model may read only {least}",
				t.name,
				stated
			);
		}
	}
	let mut out = String::from(LEAN_MEMORY_PRELUDE);
	out.push('\n');
	let read_least: Vec<String> = work.natives.iter().map(|(_, n)| n.to_string()).collect();
	let mut natives = String::new();
	write_table(&mut natives, &read_least, 0, 1);
	write!(out, "def memoryNatives : Work.Table Nat :=\n  {natives}\n")?;
	let mut tables = Vec::new();
	for cost in Cost::ALL {
		let mut solver = Solver::new(&work, &leasts, cost);
		let mut table = Vec::new();
		for ((id, _), (name, index)) in roots.iter().zip(&indexes) {
			let (slope, cause) = match solver.smallest(*index) {
				Ok(found) => found,
				Err(failure) => {
					let (at, path) = solver.explain(*index, MAX_SLOPE, &failure);
					return Err(anyhow::anyhow!(
						"no factor bounds the memory of {name}: {path}; bound the count with `assert`, or state the `least(..)` bytes of a native in the list"
					)
					.context(holder(elab, &work.types[at])));
				}
			};
			let path = match &cause {
				Some(cause) => solver.explain(*index, slope - 1, cause).1,
				None => work.types[*index].name.clone(),
			};
			if let (Cost::Bytes, Some(factor)) = (cost, elab.types[*id].memory_factor) {
				ensure!(
					slope <= factor.into(),
					"{name} may allocate {slope} times its input, more than `factor: {factor}`: {path}"
				);
			}
			let own = solver.bounds[&slope][*index].expect("solved");
			table.push(Root {
				name,
				index: *index,
				slope,
				most: own.ok.max(own.error).max(0),
				path,
			});
		}
		write_model(&mut out, &solver, &table)?;
		tables.push(table);
	}
	let [bytes, blocks, heap] = &tables[..] else {
		unreachable!("three measures");
	};
	let per_byte = |root: &Root| root.slope as f64 / BLOCK as f64;
	let mut order: Vec<usize> = (0..bytes.len()).collect();
	order.sort_by_key(|i| (-bytes[*i].slope, -heap[*i].slope));
	let mut text = String::from(
		"What a decoder allocates at most: bytes, the same with the overhead of the allocator,\nand blocks. Each is a factor of the length of the input, and a constant.\n\n      bytes         heap         blocks\n",
	);
	for i in &order {
		let (bytes, blocks, heap) = (&bytes[*i], &blocks[*i], &heap[*i]);
		writeln!(
			text,
			"{:>4} + {:<5} {:>4} + {:<5} {:>6.3} + {:<3} {}: {}",
			bytes.slope,
			bytes.most,
			heap.slope,
			heap.most,
			per_byte(blocks),
			(blocks.most + i128::from(BLOCK) - 1) / i128::from(BLOCK),
			bytes.name,
			bytes.path
		)?;
	}
	order.sort_by_key(|i| -blocks[*i].slope);
	text.push_str("\nBlocks allocated for one byte of input:\n");
	for i in &order {
		let root = &blocks[*i];
		writeln!(text, "{:>6.3}  {}: {}", per_byte(root), root.name, root.path)?;
	}
	let mut all = BTreeSet::new();
	for t in &work.types {
		lists(&work, &leasts, &t.name, &t.shape, &mut all);
	}
	text.push_str("\nLists by the bytes they allocate for the least bytes of an item:\n");
	for (factor, name) in all.iter().rev().take(LISTED) {
		writeln!(text, "{factor:>5}  {name}")?;
	}
	Ok((out, text))
}

fn write_model(out: &mut String, solver: &Solver, table: &[Root]) -> Result<()> {
	let work = solver.work;
	let name = solver.cost.prefix();
	let title = {
		let mut chars = name.chars();
		let first = chars.next().expect("a name").to_ascii_uppercase();
		format!("{first}{}", chars.as_str())
	};
	for (i, (t, cell)) in work.types.iter().zip(&solver.cells).enumerate() {
		write!(
			out,
			"\n/-- {} -/\ndef {name}{i} : Memory.Shape :=\n  ",
			t.name.replace("-/", "")
		)?;
		cell.write(out);
		out.push('\n');
	}
	let shapes: Vec<String> = (0..work.types.len()).map(|i| format!("{name}{i}")).collect();
	write!(out, "\ndef {name}Shapes : Work.Table Memory.Shape :=\n  ")?;
	write_table(out, &shapes, 0, 1);
	out.push_str(match work.natives.is_empty() {
		true => "\n\n/-- Every native has a model, so nothing is assumed. -/\n",
		false => "\n\n/-- UNJUSTIFIED: natives without a model. Nothing supports these numbers but the word of whoever\nwrote the native. -/\n",
	});
	let per_byte = solver.cost.per_byte();
	writeln!(out, "structure Unjustified{title} (run : Memory.Native) : Prop where")?;
	for (i, (native, least)) in work.natives.iter().enumerate() {
		writeln!(out, "  {} : Memory.Allocates run {per_byte} {i} {least}", field(native))?;
	}
	write!(
		out,
		"\ntheorem Unjustified{title}.allocates {{run : Memory.Native}} (natives : Unjustified{title} run) :\n    ∀ i n, memoryNatives.get i = some n → Memory.Allocates run {per_byte} i n :=\n  Work.Table.All.get (P := Memory.Allocates run {per_byte}) (at_ := fun i => i) (t := memoryNatives) "
	)?;
	let fields: Vec<String> = (work.natives.iter())
		.map(|(name, _)| format!("natives.{}", field(name)))
		.collect();
	write_table(out, &fields, 0, 1);
	out.push('\n');
	let mut used: BTreeMap<i128, BTreeSet<usize>> = BTreeMap::new();
	for root in table {
		used.entry(root.slope).or_default().extend(solver.reachable(root.index));
	}
	for (slope, used) in &used {
		let types: Vec<String> = (solver.bounds[slope].iter().enumerate())
			.map(|(i, b)| match b {
				Some(b) if used.contains(&i) => format!("(some ⟨{}, {}⟩)", b.ok, b.error),
				_ => "none".to_owned(),
			})
			.collect();
		write!(
			out,
			"\ndef {name}Bounds{slope} : Memory.Bounds where\n  slope := {slope}\n  perByte := {per_byte}\n  natives := memoryNatives\n  types := "
		)?;
		write_table(out, &types, 0, 1);
		write!(
			out,
			"\n\ntheorem {name}_agree{slope} :\n    Memory.agrees {name}Bounds{slope} {name}Shapes {name}Bounds{slope}.types = true := by\n  decide +kernel\n"
		)?;
	}
	for root in table {
		let Root {
			name: of,
			index,
			slope,
			most,
			path,
		} = root;
		let own = solver.bounds[slope][*index].expect("solved");
		let (says, var, cost) = match solver.cost {
			Cost::Bytes => ("allocates at most this many bytes", "mem", "mem".to_owned()),
			Cost::Blocks => (
				"allocates at most this many blocks, each counted as 16",
				"blocks",
				format!("({BLOCK} * blocks)"),
			),
			Cost::Heap => (
				"allocates at most this many bytes with the overhead of glibc",
				"mem",
				"mem".to_owned(),
			),
		};
		let left = cost.trim_start_matches('(').trim_end_matches(')');
		write!(
			out,
			"
/-- Decoding `len` bytes {says}, whether it fails or not. The
factor comes from {path}. -/
theorem {of}.decode_{name} {{run : Memory.Native}} (natives : Unjustified{title} run)
    {{len used {var} : Nat}} {{ok : Bool}}
    (h : Memory.Run {name}Shapes run (.call {index}) len used {cost} ok) :
    {left} ≤ {slope} * len + {most} :=
  Memory.Run.total (b := {name}Bounds{slope}) {name}_agree{slope} natives.allocates h
    (x := ⟨{}, {}⟩) (by decide +kernel) (by decide) (by decide)
",
			own.ok, own.error,
		)?;
	}
	Ok(())
}
