use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::ast::Ident;
pub use crate::generator::boxing::Boxed;
use crate::generator::boxing::{self, Edge};
use crate::generator::common::scalar_of;
use crate::hir::{NativeLayout, TypeId};
use crate::mir::{TypeKind, TypeMap};
use crate::specializer::{Embed, Registry, Scalar};
use crate::struct_ir::{
	FloatWidth, MAX_STACK_ARRAY, Prim, SeqLen, StructEnv, StructIr, SumRepr, Type, Variant,
	resolve_struct_ir,
};

const MAX_LISTED_VARIANT: u64 = 40;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Niche {
	offset: u64,
	size: u64,
	values: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Memory {
	size: u64,
	align: u64,
	known: bool,
	niche: Option<Niche>,
	hidden: bool,
}

impl Memory {
	const UNIT: Self = Self::plain(0, 1);
	const BOX: Self = Self::pointer(8, 1);
	const VEC: Self = Self::pointer(24, 1 << 63);
	const MAP: Self = Self::plain(24, 8);
	const UNKNOWN: Self = Self {
		known: false,
		..Self::MAP
	};

	const fn plain(size: u64, align: u64) -> Self {
		Self {
			size,
			align,
			known: true,
			niche: None,
			hidden: false,
		}
	}
	const fn pointer(size: u64, values: u128) -> Self {
		Self {
			size,
			align: 8,
			known: true,
			niche: Some(Niche {
				offset: 0,
				size: 8,
				values,
			}),
			hidden: false,
		}
	}
	const fn tag(variants: u64, size: u64) -> Self {
		Self {
			size,
			align: size,
			known: true,
			niche: Some(Niche {
				offset: 0,
				size,
				values: match size {
					16 => u128::MAX - variants as u128,
					_ => (1 << (8 * size)) - variants as u128,
				},
			}),
			hidden: false,
		}
	}
	const fn native(stated: NativeLayout) -> Self {
		let niche = match stated.niche {
			true => Some(Niche {
				offset: 0,
				size: stated.size,
				values: 1,
			}),
			false => None,
		};
		Self {
			niche,
			hidden: stated.niche,
			..Self::plain(stated.size, stated.align)
		}
	}
	fn scalar(scalar: Scalar) -> Self {
		match scalar {
			Scalar::I8 | Scalar::U8 => Self::plain(1, 1),
			Scalar::I16 | Scalar::U16 => Self::plain(2, 2),
			Scalar::I32 | Scalar::U32 | Scalar::F32 => Self::plain(4, 4),
			Scalar::I64 | Scalar::U64 | Scalar::F64 => Self::plain(8, 8),
			Scalar::Bool => Self::tag(2, 1),
			Scalar::String | Scalar::Bytes => Self::VEC,
		}
	}
	fn values(&self) -> u128 {
		self.niche.map_or(0, |n| n.values)
	}
	fn array(self, len: u64) -> Self {
		Self {
			size: self.size * len,
			niche: self.niche.filter(|_| len > 0),
			..self
		}
	}
	fn niche_end(&self) -> u64 {
		self.niche.map_or(0, |n| n.offset + n.size)
	}
	fn sequence(start: Self, fields: &[Self], last: bool) -> Self {
		let mut out = start;
		for f in fields {
			let offset = out.size.next_multiple_of(f.align);
			if f.values() > out.values() || last && f.values() > 0 && f.values() == out.values() {
				out.niche = f.niche.map(|n| Niche {
					offset: offset + n.offset,
					..n
				});
			}
			out.size = offset + f.size;
			out.align = out.align.max(f.align);
			out.known &= f.known;
			out.hidden |= f.hidden;
		}
		out.size = out.size.next_multiple_of(out.align);
		out
	}
	fn group(&self, fields: &[Self], end: bool) -> u64 {
		let whole = 1 << self.align.max(self.size).trailing_zeros();
		let most = fields.iter().map(Self::values).max().unwrap_or(0);
		match end {
			_ if most == 0 => whole,
			false => whole.min(fields.iter().map(|f| f.align).max().unwrap_or(1)),
			true if self.values() == most => self.align,
			true => whole,
		}
	}
	fn sorted(fields: &[Self], end: bool) -> Self {
		let mut order = fields.to_vec();
		if end {
			order.sort_by_key(|f| {
				let tail = Reverse(f.size - f.niche_end());
				(Reverse(f.group(fields, end)), f.values(), tail)
			});
		} else {
			order.sort_by_key(|f| {
				let head = f.niche.map_or(0, |n| n.offset);
				(Reverse(f.group(fields, end)), Reverse(f.values()), head)
			});
		}
		Self::sequence(Self::UNIT, &order, end)
	}
	fn record(fields: &[Self]) -> Self {
		let start = Self::sorted(fields, false);
		let head = start.niche.map_or(0, |n| n.offset);
		if fields.len() < 2 || head == 0 || start.niche_end() == start.size {
			return start;
		}
		let end = Self::sorted(fields, true);
		if head > end.size - end.niche_end() {
			end
		} else {
			start
		}
	}
	fn tagged(variants: &[Vec<Self>]) -> Self {
		let count = variants.len() as u64;
		let smallest = if count <= 256 { 1 } else { 2 };
		let variants: Vec<Vec<Self>> = variants
			.iter()
			.map(|v| {
				let mut order = v.clone();
				order.sort_by_key(|f| (f.group(v, false), f.values()));
				order
			})
			.collect();
		let first = variants
			.iter()
			.filter_map(|v| v.iter().find(|f| (f.size, f.align) != (0, 1)))
			.map(|f| f.align)
			.min();
		let tag = Self::tag(count, first.unwrap_or(1).max(smallest));
		let mut out = tag;
		for v in &variants {
			let v = Self::sequence(Self::plain(smallest, smallest), v, false);
			out.size = out.size.max(v.size);
			out.align = out.align.max(v.align);
			out.known &= v.known;
			out.hidden |= v.hidden;
		}
		out.size = out.size.next_multiple_of(out.align);
		out
	}
	fn niched(variants: &[Self]) -> Option<Self> {
		let (at, largest) = variants.iter().enumerate().max_by_key(|(_, v)| v.size)?;
		let niche = largest.niche?;
		let between = 0 < at && at + 1 < variants.len();
		let taken = (variants.len() - usize::from(!between)) as u128;
		let fits = |(i, v): (usize, &Self)| {
			let after = largest.niche_end().next_multiple_of(v.align);
			let around = v.size <= niche.offset || after + v.size <= largest.size;
			i == at || v.size == 0 || !largest.hidden && around
		};
		let align = variants.iter().map(|v| v.align).max().unwrap_or(1);
		let fits = taken <= niche.values
			&& largest.size.is_multiple_of(align)
			&& variants.iter().enumerate().all(fits);
		fits.then(|| Self {
			size: largest.size,
			align,
			known: variants.iter().all(|v| v.known),
			hidden: variants.iter().any(|v| v.hidden),
			niche: Some(Niche {
				values: niche.values - taken,
				..niche
			}),
		})
	}
	fn union(variants: &[Vec<Self>]) -> Self {
		let records: Vec<Self> = variants.iter().map(|v| Self::record(v)).collect();
		if let [only] = records[..] {
			return only;
		}
		if records.is_empty() {
			return Self::UNIT;
		}
		let tagged = Self::tagged(variants);
		Self::niched(&records)
			.filter(|n| (n.size, tagged.values()) < (tagged.size, n.values()))
			.unwrap_or(tagged)
	}
}

struct Sizes<'a> {
	types: &'a TypeMap,
	reg: &'a Registry,
	listed: BTreeSet<TypeId>,
	boxed: Boxed,
	known: BTreeMap<TypeId, Memory>,
}

impl Sizes<'_> {
	fn structure(&self, id: TypeId) -> Option<StructIr> {
		let TypeKind::Native(n) = &self.types[id].kind else {
			return None;
		};
		if let Some(lowering) = self.reg.struct_lowering_of(n) {
			let env = StructEnv::full(self.types, self.reg, id, n);
			return lowering.lower_struct(&env).ok();
		}
		let transparent = |(name, _): &(Ident, Ident)| self.reg.is_transparent_of(n, name.as_str());
		let described = self.types.is_void(id)
			|| self.reg.is_never(self.types, id)
			|| scalar_of(self.types, id).is_some()
			|| n.specializer.as_ref().is_some_and(transparent)
			|| !n.fields.is_empty();
		described.then(|| resolve_struct_ir(self.types, self.reg, id))
	}
	fn of(&mut self, id: TypeId) -> Memory {
		if !id.is_valid() {
			return Memory::UNIT;
		}
		if let Some(known) = self.known.get(&id) {
			return *known;
		}
		let size = match &self.types[id].kind {
			TypeKind::Alias(t) => self.of(t.target),
			TypeKind::Native(_) => match (self.types.stated_layout(id), self.structure(id)) {
				(Some(stated), _) => Memory::native(stated),
				(None, Some(ir)) => self.ty(id, &ir.ty),
				(None, None) => Memory::UNKNOWN,
			},
		};
		self.known.insert(id, size);
		size
	}
	fn ty(&mut self, owner: TypeId, ty: &Type) -> Memory {
		match ty {
			Type::Prim(Prim::Int { scalar, .. }) => Memory::scalar(*scalar),
			Type::Prim(Prim::Float(FloatWidth::F32)) => Memory::scalar(Scalar::F32),
			Type::Prim(Prim::Float(FloatWidth::F64)) => Memory::scalar(Scalar::F64),
			Type::Prim(Prim::String) => Memory::VEC,
			Type::Ref { id, slot, .. } => {
				let boxed = slot
					.as_ref()
					.is_some_and(|slot| self.boxed.contains(&(owner, slot.clone())));
				if boxed { Memory::BOX } else { self.of(*id) }
			}
			Type::Product(_) => Memory::record(&self.fields(owner, ty)),
			Type::Sum {
				repr: SumRepr::Bool, ..
			} => Memory::scalar(Scalar::Bool),
			Type::Sum { variants, repr, .. } => {
				if *repr != SumRepr::Option && self.listed.contains(&owner) {
					for v in variants {
						self.shrink(owner, v);
					}
				}
				let variants: Vec<Vec<Memory>> = variants
					.iter()
					.map(|v| self.fields(owner, &v.payload))
					.collect();
				Memory::union(&variants)
			}
			Type::Seq {
				len: SeqLen::Dynamic,
				..
			} => Memory::VEC,
			Type::Seq {
				elem,
				len: SeqLen::Fixed(len),
			} => match *len > MAX_STACK_ARRAY {
				true => Memory::BOX,
				false => self.ty(owner, elem).array(*len as u64),
			},
			Type::Map { .. } => Memory::MAP,
		}
	}
	fn fields(&mut self, owner: TypeId, ty: &Type) -> Vec<Memory> {
		match ty {
			Type::Product(fields) => fields
				.iter()
				.filter(|f| f.is_stored())
				.map(|f| self.ty(owner, &f.ty))
				.collect(),
			ty => vec![self.ty(owner, ty)],
		}
	}
	fn shrink(&mut self, owner: TypeId, variant: &Variant) {
		let last = match &variant.payload {
			Type::Product(fields) => fields.last().map(|f| &f.ty),
			ty => Some(ty),
		};
		if let Some(Type::Ref {
			id,
			slot: Some(slot),
			embed: Embed::Boxable(_),
		}) = last && !self.boxed.contains(&(owner, slot.clone()))
			&& self.of(*id).size > MAX_LISTED_VARIANT
		{
			self.boxed.insert((owner, slot.clone()));
		}
	}
}

fn listed(edges: &[Edge], boxed: &Boxed) -> BTreeSet<TypeId> {
	let mut inline: BTreeMap<TypeId, Vec<TypeId>> = BTreeMap::new();
	let mut queue = Vec::new();
	for e in edges {
		if e.embed == Embed::Indirect {
			queue.push(e.target);
		} else if !boxed.contains(&(e.owner, e.slot.clone())) {
			inline.entry(e.owner).or_default().push(e.target);
		}
	}
	let mut out = BTreeSet::new();
	while let Some(id) = queue.pop() {
		if out.insert(id) {
			queue.extend(inline.get(&id).into_iter().flatten());
		}
	}
	out
}

pub fn boxed(types: &TypeMap, reg: &Registry) -> Result<Boxed> {
	let recursive = boxing::analyze(types, reg)?;
	let edges = boxing::edges(types, reg)?;
	let mut boxed = recursive.clone();
	loop {
		let mut sizes = Sizes {
			types,
			reg,
			listed: listed(&edges, &boxed),
			boxed: recursive.clone(),
			known: BTreeMap::new(),
		};
		for id in types.0.keys() {
			sizes.of(*id);
		}
		if sizes.boxed == boxed {
			return Ok(boxed);
		}
		boxed = sizes.boxed;
	}
}

pub fn sizes(types: &TypeMap, reg: &Registry, boxed: &Boxed) -> Result<BTreeMap<TypeId, u64>> {
	let mut sizes = Sizes {
		types,
		reg,
		listed: BTreeSet::new(),
		boxed: boxed.clone(),
		known: BTreeMap::new(),
	};
	for id in types.0.keys() {
		sizes.of(*id);
	}
	Ok(sizes
		.known
		.into_iter()
		.filter(|(_, m)| m.known)
		.map(|(id, m)| (id, m.size))
		.collect())
}
