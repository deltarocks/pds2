use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use crate::hir::TypeId;

/// A function of a type, or of its view.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Function {
	pub view: bool,
	pub id: TypeId,
	pub name: String,
}

/// Which functions are generated: those of exported types, and what they call.
///
/// Everything is generated twice. The first time it is noted what the text of every function
/// refers to, the second time functions nothing leads to are left out.
#[derive(Default)]
pub struct Demand {
	/// Functions by the path they are called by in the module being generated.
	paths: RefCell<BTreeMap<String, Function>>,
	calls: RefCell<BTreeMap<Function, BTreeSet<Function>>>,
	roots: RefCell<BTreeSet<Function>>,
	/// If a module is being generated. What is referred to elsewhere is always wanted.
	inside: Cell<bool>,
	wanted: RefCell<Option<BTreeSet<Function>>>,
}

/// All functions of a codec which are generated as one text.
pub fn unit(codec: &str) -> String {
	format!("*{codec}")
}

/// Paths and names a text consists of.
fn words(text: &str) -> impl Iterator<Item = &str> {
	text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | ':' | '#')))
		.map(|word| word.trim_end_matches(':'))
		.filter(|word| !word.is_empty())
}

impl Demand {
	pub fn is_final(&self) -> bool {
		self.wanted.borrow().is_some()
	}

	pub fn start_module(&self) {
		self.paths.borrow_mut().clear();
		self.inside.set(true);
	}

	/// Ends a module, `text` being what is always generated of it.
	pub fn end_module(&self, text: &str) {
		let referred = self.referred(text);
		self.roots.borrow_mut().extend(referred);
		self.inside.set(false);
	}

	pub fn refer(&self, path: String, function: Function) {
		let codec = ["serialize", "size", "measure", "estimate"].iter().any(|name| function.name.contains(name));
		if self.is_final() || !codec {
			return;
		}
		match self.inside.get() {
			true => _ = self.paths.borrow_mut().insert(path, function),
			false => self.root(function),
		}
	}

	fn referred(&self, text: &str) -> BTreeSet<Function> {
		let paths = self.paths.borrow();
		words(text).filter_map(|word| paths.get(word).cloned()).collect()
	}

	/// Notes what a function calls, functions of its own module by their names.
	pub fn define(&self, function: &Function, text: &str) {
		let own = words(text)
			.filter(|word| *word != function.name && !word.contains(':'))
			.map(|name| Function {
				name: name.to_owned(),
				..function.clone()
			});
		let calls = self.referred(text).into_iter().chain(own).collect::<BTreeSet<_>>();
		self.calls.borrow_mut().entry(function.clone()).or_default().extend(calls);
	}

	pub fn root(&self, function: Function) {
		self.roots.borrow_mut().insert(function);
	}

	pub fn wants(&self, function: &Function) -> bool {
		self.wanted.borrow().as_ref().is_none_or(|wanted| wanted.contains(function))
	}

	/// Ends the first time: from now on only functions roots lead to are wanted.
	pub fn resolve(&self) {
		let calls = self.calls.take();
		let mut units: BTreeMap<(bool, TypeId), Vec<&Function>> = BTreeMap::new();
		for unit in calls.keys().filter(|function| function.name.starts_with('*')) {
			units.entry((unit.view, unit.id)).or_default().push(unit);
		}
		let mut wanted = BTreeSet::new();
		let mut queue: Vec<Function> = self.roots.take().into_iter().collect();
		while let Some(function) = queue.pop() {
			if wanted.contains(&function) {
				continue;
			}
			match calls.get(&function) {
				Some(calls) => queue.extend(calls.iter().cloned()),
				None => {
					let of_type = units.get(&(function.view, function.id));
					let found = of_type
						.into_iter()
						.flatten()
						.filter(|unit| function.name.ends_with(&unit.name[1..]));
					queue.extend(found.map(|unit| (*unit).clone()));
				}
			}
			wanted.insert(function);
		}
		self.wanted.replace(Some(wanted));
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn only_what_roots_lead_to_is_wanted() {
		let function = |id: u32, name: &str| Function {
			view: false,
			id: (0..id).fold(TypeId::default(), |id, _| id.next()),
			name: name.to_owned(),
		};
		let demand = Demand::default();
		demand.start_module();
		demand.refer("super::b::serialize".to_owned(), function(2, "serialize"));
		demand.refer("super::c::serialize".to_owned(), function(3, "serialize"));
		demand.define(&function(1, "serialize"), "super::b::serialize(input)?; helper(x)");
		demand.define(&function(1, "helper"), "x + super::d::serialize()");
		demand.define(&function(1, "write"), "super::c::serialize(input)");
		demand.define(&function(2, "serialize"), "serialize(1)");
		demand.root(function(1, "serialize"));
		demand.resolve();
		assert!(demand.wants(&function(1, "serialize")));
		assert!(demand.wants(&function(1, "helper")));
		assert!(demand.wants(&function(2, "serialize")));
		assert!(!demand.wants(&function(1, "write")));
		assert!(!demand.wants(&function(3, "serialize")));
	}
}
