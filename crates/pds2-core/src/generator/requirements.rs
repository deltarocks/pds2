use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;
use genco::Tokens;

use super::common::Codecs;
use super::{Layout, views};
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::mir::{TypeKind, TypeMap};
use crate::specializer::{Direction, Names, Registry, Repr, Requirement, repr_name};

type Key = (TypeId, String, Direction);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Bound {
	Declared(String),
	Registered {
		library: Option<String>,
		specializer: String,
		codec: String,
		direction: Direction,
		index: usize,
	},
}

pub struct Requirements<'r, L: Layout> {
	sets: BTreeMap<Key, BTreeSet<Bound>>,
	registered: BTreeMap<Bound, &'r Requirement<L>>,
}

pub struct Bounds<L: Layout> {
	pub input: Vec<Tokens<L>>,
	pub output: Vec<Tokens<L>>,
	pub size: Vec<Tokens<L>>,
}

impl<L: Layout> Bounds<L> {
	pub fn first_text(&self, direction: Direction) -> Option<String> {
		let list = match direction {
			Direction::Input => &self.input,
			Direction::Output => &self.output,
			Direction::Size => &self.size,
		};
		list.first().map(L::text)
	}
}

impl<L: Layout> Default for Bounds<L> {
	fn default() -> Self {
		Self {
			input: Vec::new(),
			output: Vec::new(),
			size: Vec::new(),
		}
	}
}

impl<L: Layout> Requirements<'_, L> {
	pub fn list(
		&self,
		id: TypeId,
		codec: Option<&str>,
		direction: Direction,
		names: &dyn Names<L>,
		declared: &dyn Fn(&str) -> Tokens<L>,
	) -> Vec<Tokens<L>> {
		let Some(set) = codec.and_then(|codec| self.sets.get(&(id, codec.to_owned(), direction)))
		else {
			return Vec::new();
		};
		let mut seen = BTreeSet::new();
		set.iter()
			.map(|bound| match bound {
				Bound::Declared(bound) => declared(bound),
				registered => (self.registered[registered])(names),
			})
			.filter(|tokens| seen.insert(L::text(tokens)))
			.collect()
	}
	pub fn of(
		&self,
		id: TypeId,
		codec: Option<&str>,
		names: &dyn Names<L>,
		declared: &dyn Fn(&str) -> Tokens<L>,
	) -> Bounds<L> {
		Bounds {
			input: self.list(id, codec, Direction::Input, names, declared),
			output: self.list(id, codec, Direction::Output, names, declared),
			size: self.list(id, codec, Direction::Size, names, declared),
		}
	}
	pub fn has(&self, id: TypeId, codec: Option<&str>, direction: Direction) -> bool {
		codec
			.and_then(|codec| self.sets.get(&(id, codec.to_owned(), direction)))
			.is_some_and(|set| !set.is_empty())
	}
	pub fn required(&self) -> impl Iterator<Item = (TypeId, &str, Direction)> {
		self.sets
			.iter()
			.filter(|(_, set)| !set.is_empty())
			.map(|((id, codec, direction), _)| (*id, codec.as_str(), *direction))
	}
}

pub fn analyze<'r, R: Repr>(
	types: &TypeMap,
	reg: &'r Registry,
	codecs: &Codecs,
) -> Result<Requirements<'r, R::Lang>>
where
	R::Lang: Layout,
{
	let repr = Ident::new(&repr_name::<R>());
	let mut registered = BTreeMap::new();
	let mut sets: BTreeMap<Key, BTreeSet<Bound>> = BTreeMap::new();
	let mut edges: Vec<(Key, Key)> = Vec::new();
	for (id, set) in codecs.iter() {
		let children = views::children(types, reg, *id)?;
		for codec in set {
			let inner = match &types[*id].kind {
				TypeKind::Native(n) => n
					.specializer
					.as_ref()
					.and_then(|(s, _)| reg.crossing_codec_of(n, s.as_str()))
					.unwrap_or(codec.as_str()),
				TypeKind::Alias(_) => codec.as_str(),
			};
			edges.push((
				(*id, codec.as_str().to_owned(), Direction::Output),
				(*id, codec.as_str().to_owned(), Direction::Size),
			));
			for direction in Direction::ALL {
				let key = (*id, codec.as_str().to_owned(), direction);
				let own = sets.entry(key.clone()).or_default();
				if let TypeKind::Native(n) = &types[*id].kind {
					let written = n.requirements.get(&(repr.clone(), codec.clone()));
					let written = written.map_or(&[][..], |r| match direction {
						Direction::Input => &r.input,
						Direction::Output => &r.output,
						Direction::Size => &r.size,
					});
					own.extend(written.iter().cloned().map(Bound::Declared));
					let bounds = reg.requirements_as::<R>(n, codec.as_str(), direction);
					for (index, requirement) in bounds.iter().enumerate() {
						let bound = Bound::Registered {
							library: n.library.as_ref().map(|l| l.as_str().to_owned()),
							specializer: n
								.specializer
								.as_ref()
								.map(|(s, _)| s.as_str().to_owned())
								.unwrap_or_default(),
							codec: codec.as_str().to_owned(),
							direction,
							index,
						};
						registered.insert(bound.clone(), requirement);
						own.insert(bound);
					}
				}
				for child in &children {
					edges.push((key.clone(), (*child, inner.to_owned(), direction)));
				}
			}
		}
	}
	loop {
		let mut grown = false;
		for (to, from) in &edges {
			let Some(add) = sets.get(from).filter(|s| !s.is_empty()).cloned() else {
				continue;
			};
			let set = sets.get_mut(to).expect("every planned codec has a set");
			let before = set.len();
			set.extend(add);
			grown |= set.len() != before;
		}
		if !grown {
			break;
		}
	}
	Ok(Requirements { sets, registered })
}
