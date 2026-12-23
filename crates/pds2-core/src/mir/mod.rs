pub mod domain;
mod expr;
mod from_hir;
pub mod test;
mod value;
pub use expr::{Callee, Construction, Expr, Operation, Pattern};
pub use from_hir::from_hir;
pub use value::{ConstKind, ConstVal, Value};
use std::{cell::Cell, collections::BTreeMap, fmt, ops::Index};
mod pass;

use crate::{
	ast::{FieldRefSegment, Ident, Path},
	hir::TypeId,
};

#[derive(Debug, Clone)]
pub struct Type {
	pub target: TypeId,
	pub args: Vec<(Ident, Expr)>,
}

#[derive(Debug, Clone)]
pub struct Definition {
	pub name: Path,
	pub namespaced: usize,
	pub params: Vec<(Ident, TypeId)>,
	pub param_types: Vec<(Ident, TypeId)>,
	pub kind: TypeKind,
	pub derives: Vec<Ident>,
	pub mangle: bool,
	pub ts_bool: Option<Ident>,
	pub nominal: bool,
	pub error: bool,
	pub error_display: Option<String>,
	pub reprs: BTreeMap<Ident, Vec<Ident>>,
	pub memory_factor: Option<u64>,
}

#[derive(Debug, Clone)]
pub struct NativeType {
	// Which user defined function should be called to generate parser for this type,
	// and which def_native overload variant it should dispatch on ("default" unless
	// overloads are declared)
	pub specializer: Option<(Ident, Ident)>,
	pub library: Option<Ident>,
	// Which monomorphized generics this opaque type has; unbound generics are absent.
	// Wire-time value inputs arrive as reference args binding the def's params.
	pub specialization: Vec<(Ident, Type)>,
	pub virtual_fields: Vec<(Ident, Type)>,
	pub fields: Vec<(Ident, Type)>,
	// The consumed use-site body (codegen metadata: bitfield sizes, flag order, ...)
	pub body: Vec<BodyItem>,
	// Constant configuration arguments from the use-site (registryEntryHolder baseName)
	pub const_args: Vec<(Ident, crate::hir::Value)>,
	pub ref_args: Vec<(Ident, Expr)>,
	pub arg_types: Vec<(Ident, TypeId)>,
	pub arg_virtuals: Vec<Ident>,
	pub is_void: bool,
	pub is_error: bool,
	pub nested: Vec<TypeId>,
	pub error_generated: bool,
	pub throws: Vec<(Option<(Ident, Ident)>, TypeId)>,
	pub scalar: Option<Ident>,
	pub attrs: BTreeMap<Ident, Vec<Ident>>,
	pub requirements: BTreeMap<(Ident, Ident), crate::hir::Requirements>,
	pub layout: Option<crate::hir::NativeLayout>,
	pub least: BTreeMap<Ident, u64>,
	pub reads: Vec<TypeId>,
}
impl NativeType {
	pub fn attr(&self, name: &str) -> Option<&[Ident]> {
		self.attrs.get(&Ident::new(name)).map(Vec::as_slice)
	}
	pub fn const_arg(&self, name: &str) -> Option<&crate::hir::Value> {
		self.const_args
			.iter()
			.find(|(n, _)| n.as_str() == name)
			.map(|(_, v)| v)
	}
}

#[derive(Debug, Clone)]
pub struct BodyItem {
	pub kind: Ident,
	pub name: Option<Ident>,
	pub args: Vec<(Ident, Expr)>,
}
impl BodyItem {
	pub fn expect_name(&self) -> anyhow::Result<&Ident> {
		self.name
			.as_ref()
			.ok_or_else(|| anyhow::anyhow!("body item {:?} needs a name", self.kind))
	}
	pub fn arg(&self, name: &str) -> Option<&Expr> {
		self.args
			.iter()
			.find(|(n, _)| n.as_str() == name)
			.map(|(_, v)| v)
	}
	pub fn constant(&self, name: &str) -> Option<&Value> {
		match self.arg(name)? {
			Expr::Const(v) => Some(v),
			_ => None,
		}
	}
}

#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)]
pub enum TypeKind {
	Native(NativeType),
	/// An exported named alias to another type, possibly binding its arguments
	/// (`def(root_const_field) { export; } => array(size: 3) => varint`). Generators
	/// emit a forwarding type.
	Alias(Type),
}

impl TypeKind {
	pub fn is_native(&self) -> bool {
		matches!(self, TypeKind::Native(_))
	}
}

#[derive(Debug, Clone)]
pub struct TypeMap(
	pub BTreeMap<TypeId, Definition>,
	pub BTreeMap<Path, Expr>,
	pub BTreeMap<Ident, String>,
	pub BTreeMap<TypeId, Definition>,
);
impl Index<TypeId> for TypeMap {
	type Output = Definition;

	fn index(&self, index: TypeId) -> &Self::Output {
		self.0.get(&index).or_else(|| self.3.get(&index)).unwrap()
	}
}
impl TypeMap {
	/// The types with a codec or read by an expression, and who refers to each type, with
	/// true for the fields of an error of the runtime code.
	fn referrers(&self) -> (Vec<TypeId>, BTreeMap<TypeId, Vec<(TypeId, bool)>>) {
		fn exprs(e: &Expr, out: &mut Vec<TypeId>) {
			e.walk(&mut |e| out.extend(e.ty()));
		}
		let mut pinned: Vec<TypeId> = Vec::new();
		for e in self.1.values() {
			exprs(e, &mut pinned);
		}
		let mut referrers: BTreeMap<TypeId, Vec<(TypeId, bool)>> = BTreeMap::new();
		for (id, def) in &self.0 {
			if !def.reprs.is_empty() {
				pinned.push(*id);
			}
			let mut plain: Vec<TypeId> = Vec::new();
			let mut fields: Vec<TypeId> = Vec::new();
			plain.extend(def.params.iter().chain(&def.param_types).map(|(_, t)| *t));
			match &def.kind {
				TypeKind::Alias(t) => {
					plain.push(t.target);
					for (_, e) in &t.args {
						exprs(e, &mut plain);
					}
				}
				TypeKind::Native(n) => {
					let provided = n.is_error && !n.error_generated && n.nested.is_empty();
					for (_, t) in n.specialization.iter().chain(&n.virtual_fields) {
						plain.push(t.target);
						for (_, e) in &t.args {
							exprs(e, &mut plain);
						}
					}
					for (_, t) in &n.fields {
						match provided {
							true => fields.push(t.target),
							false => plain.push(t.target),
						}
						for (_, e) in &t.args {
							exprs(e, &mut plain);
						}
					}
					plain.extend(n.arg_types.iter().map(|(_, t)| *t));
					plain.extend(n.throws.iter().map(|(_, t)| *t));
					plain.extend(n.nested.iter().copied());
					for (_, e) in &n.ref_args {
						exprs(e, &mut plain);
					}
					for item in &n.body {
						for (_, e) in &item.args {
							exprs(e, &mut plain);
						}
					}
				}
			}
			for t in plain {
				referrers.entry(t).or_default().push((*id, false));
			}
			for t in fields {
				referrers.entry(t).or_default().push((*id, true));
			}
		}
		(pinned, referrers)
	}
	/// Types only the model of a native reaches are not output.
	pub(crate) fn hide_models(&mut self) {
		fn reach(
			mut queue: Vec<TypeId>,
			targets: &BTreeMap<TypeId, Vec<TypeId>>,
		) -> std::collections::BTreeSet<TypeId> {
			let mut seen = std::collections::BTreeSet::new();
			while let Some(id) = queue.pop() {
				if seen.insert(id) {
					queue.extend(targets.get(&id).into_iter().flatten());
				}
			}
			seen
		}
		let models: Vec<TypeId> = (self.0.values())
			.filter_map(|def| match &def.kind {
				TypeKind::Native(n) => Some(&n.reads),
				TypeKind::Alias(_) => None,
			})
			.flatten()
			.copied()
			.collect();
		if models.is_empty() {
			return;
		}
		let (mut kept, referrers) = self.referrers();
		let mut targets: BTreeMap<TypeId, Vec<TypeId>> = BTreeMap::new();
		for (target, by) in referrers {
			for (id, _) in by {
				targets.entry(id).or_default().push(target);
			}
		}
		let modelled = reach(models, &targets);
		kept.extend(self.0.keys().filter(|id| !modelled.contains(id)));
		let kept = reach(kept, &targets);
		for id in modelled.difference(&kept) {
			if let Some(def) = self.0.remove(id) {
				self.3.insert(*id, def);
			}
		}
	}
	/// The types with those which are not output.
	pub(crate) fn with_hidden(&self) -> Self {
		let mut all = self.clone();
		all.0.append(&mut all.3);
		all
	}
	pub(crate) fn hide_error_fields(&mut self) {
		let (pinned, referrers) = self.referrers();
		let mut hidden: std::collections::BTreeSet<TypeId> = Default::default();
		loop {
			let found: Vec<TypeId> = referrers
				.iter()
				.filter(|(id, by)| {
					!hidden.contains(*id)
						&& !pinned.contains(*id)
						&& by.iter().all(|(r, field)| *field || hidden.contains(r) || r == *id)
				})
				.map(|(id, _)| *id)
				.collect();
			if found.is_empty() {
				break;
			}
			hidden.extend(found);
		}
		for id in hidden {
			if let Some(def) = self.0.remove(&id) {
				self.3.insert(id, def);
			}
		}
	}
	pub fn deferred(&self, path: &Path) -> anyhow::Result<&Expr> {
		self.1
			.get(path)
			.ok_or_else(|| anyhow::anyhow!("no deferred {path:?}"))
	}
	pub fn stated_least(&self, id: TypeId, codec: &str) -> Option<u64> {
		match &self[id].kind {
			TypeKind::Native(n) => n.least.get(&Ident::new(codec)).copied(),
			TypeKind::Alias(_) => None,
		}
	}
	pub fn stated_layout(&self, id: TypeId) -> Option<crate::hir::NativeLayout> {
		match &self[id].kind {
			TypeKind::Native(n) => n.layout,
			TypeKind::Alias(_) => None,
		}
	}
	pub fn is_void(&self, id: TypeId) -> bool {
		match &self[id].kind {
			TypeKind::Native(n) => n.is_void,
			_ => false,
		}
	}
	pub fn nominal(&self, mut id: TypeId) -> Option<TypeId> {
		loop {
			if self[id].nominal {
				return Some(id);
			}
			let TypeKind::Alias(t) = &self[id].kind else {
				return None;
			};
			id = t.target;
		}
	}
	pub fn ts_bool(&self, mut id: TypeId, variant: &str) -> Option<bool> {
		while id.is_valid()
			&& let TypeKind::Alias(t) = &self[id].kind
		{
			id = t.target;
		}
		if !id.is_valid() {
			return None;
		}
		let truthy = self[id].ts_bool.as_ref()?;
		Some(truthy.as_str() == variant)
	}
}

#[derive(Debug, Clone)]
pub enum FieldItemKind {
	/// Can only be first
	Argument,
	Field,
	Virtual,
}

#[derive(Clone)]
pub struct FieldItem {
	pub from: Cell<TypeId>,
	pub segment: FieldRefSegment,
	pub to: Cell<TypeId>,
	pub local: Cell<bool>,
}

impl fmt::Debug for FieldItem {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if self.from.get().is_valid() {
			write!(f, "<{:?}>", self.from.get())?;
		}
		write!(f, "{:?}", self.segment)?;
		if self.to.get().is_valid() {
			write!(f, "<{:?}>", self.to.get())?;
		}
		Ok(())
	}
}

#[derive(Clone)]
pub struct Field(pub Vec<FieldItem>);

impl fmt::Debug for Field {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, ".")?;
		for item in &self.0 {
			write!(f, "/{:?}", item)?;
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::Value;
	use pds_bytes_runtime::{BitVec, NibbleVec};

	#[test]
	fn values_view_each_other_when_aligned() {
		let byte = [true, false, true, false, false, true, false, true];
		assert_eq!(
			Value::Bits(BitVec::from_bits(&byte)).bytes(),
			Some(vec![0xa5])
		);
		assert_eq!(
			Value::Bits(BitVec::from_bits(&byte)).nibbles(),
			Some(NibbleVec::from_nibbles(&[0xa, 0x5]))
		);
		assert_eq!(Value::Bits(BitVec::from_bits(&byte[..4])).bytes(), None);
		assert_eq!(Value::Bits(BitVec::from_bits(&byte[..3])).nibbles(), None);
		assert_eq!(
			Value::Nibbles(NibbleVec::from_nibbles(&[0xa, 0x5])).bytes(),
			Some(vec![0xa5])
		);
		assert_eq!(
			Value::Nibbles(NibbleVec::from_nibbles(&[0xa])).bytes(),
			None
		);
		assert_eq!(
			Value::Nibbles(NibbleVec::from_nibbles(&[0xa, 0x5])).bits(),
			Some(BitVec::from_bits(&byte))
		);
		assert_eq!(
			Value::Bytes(vec![0xa5]).nibbles(),
			Some(NibbleVec::from_nibbles(&[0xa, 0x5]))
		);
		assert_eq!(
			Value::Bytes(vec![0xa5]).bits(),
			Some(BitVec::from_bits(&byte))
		);
		assert_eq!(Value::String("a".into()).bytes(), Some(vec![b'a']));
		assert_eq!(Value::String("a".into()).bits(), None);
	}

	#[test]
	fn joins_promote_to_the_widest_aligned_string() {
		let join = |items: &[Value]| format!("{:?}", Value::concat(items));
		let bits = |n: usize| Value::Bits(BitVec::from_bits(&vec![true; n]));
		let text = |s: &str| Value::String(s.into());
		assert_eq!(join(&[text("a"), text("b")]), "Some(String(\"ab\"))");
		assert_eq!(
			join(&[text("a"), Value::Bytes(vec![1])]),
			"Some(Bytes([97, 1]))"
		);
		assert_eq!(join(&[bits(3), bits(5)]), "Some(Bytes([255]))");
		assert_eq!(
			join(&[bits(2), bits(2)]),
			"Some(Nibbles(NibbleVec { bytes: [240], remaining: true }))"
		);
		assert_eq!(
			join(&[bits(2), bits(1)]),
			"Some(Bits(BitVec { bytes: [224], unused: 5 }))"
		);
		assert_eq!(
			join(&[
				Value::Nibbles(NibbleVec::from_nibbles(&[0xa])),
				Value::Nibbles(NibbleVec::from_nibbles(&[0x5]))
			]),
			"Some(Bytes([165]))"
		);
		assert_eq!(
			join(&[
				Value::Bytes(vec![0xff]),
				Value::Nibbles(NibbleVec::from_nibbles(&[0]))
			]),
			"Some(Nibbles(NibbleVec { bytes: [255, 0], remaining: true }))"
		);
		assert_eq!(
			join(&[text("a"), bits(1)]),
			"Some(Bits(BitVec { bytes: [97, 128], unused: 7 }))"
		);
		assert_eq!(join(&[text("a"), Value::Signed(1)]), "None");
	}
}
