use pds_bytes_runtime::{BitVec, NibbleVec};
pub mod domain;
mod expr;
mod from_hir;
pub mod test;
pub use expr::{Callee, Construction, Expr, Pattern};
pub use from_hir::from_hir;
use std::{cell::Cell, collections::BTreeMap, ops::Index};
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
	pub reprs: BTreeMap<Ident, Vec<Ident>>,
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
	pub scalar: Option<Ident>,
	pub attrs: BTreeMap<Ident, Vec<Ident>>,
	pub requirements: BTreeMap<(Ident, Ident), crate::hir::Requirements>,
}
impl NativeType {
	pub fn attr(&self, name: &str) -> Option<&[Ident]> {
		self.attrs.get(&Ident::new(name)).map(Vec::as_slice)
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
pub enum Value {
	Unsigned(u128),
	Signed(i128),
	Float(f64),
	Bool(bool),
	String(String),
	Bytes(Vec<u8>),
	Bits(BitVec),
	Nibbles(NibbleVec),
	UnionDescriminator(Ident),
}

impl Value {
	pub fn bits(&self) -> Option<BitVec> {
		match self {
			Value::Bits(b) => Some(b.clone()),
			Value::Nibbles(n) => Some(BitVec::from(n)),
			Value::Bytes(b) => Some(BitVec::from_bytes(b.clone())),
			_ => None,
		}
	}

	pub fn nibbles(&self) -> Option<NibbleVec> {
		match self {
			Value::Nibbles(n) => Some(n.clone()),
			v => v.bits()?.to_nibbles(),
		}
	}

	pub fn bytes(&self) -> Option<Vec<u8>> {
		match self {
			Value::Bytes(b) => Some(b.clone()),
			Value::String(s) => Some(s.as_bytes().to_vec()),
			v => v.bits()?.to_bytes(),
		}
	}

	pub fn concat(items: &[Value]) -> Option<Value> {
		use pds_bytes_runtime::bitstring::{Joined, Piece, join};
		let pieces = items
			.iter()
			.map(|v| match v {
				Value::String(s) => Some(Piece::Text(s.clone())),
				v => v.bits().map(Piece::Bits),
			})
			.collect::<Option<Vec<_>>>()?;
		Some(match join(pieces) {
			Joined::Text(s) => Value::String(s),
			Joined::Bytes(b) => Value::Bytes(b),
			Joined::Nibbles(n) => Value::Nibbles(n),
			Joined::Bits(b) => Value::Bits(b),
		})
	}
}

#[derive(Debug)]
pub struct TypeMap(
	pub BTreeMap<TypeId, Definition>,
	pub BTreeMap<Path, Expr>,
	pub BTreeMap<Ident, String>,
);
impl Index<TypeId> for TypeMap {
	type Output = Definition;

	fn index(&self, index: TypeId) -> &Self::Output {
		self.0.get(&index).as_ref().unwrap()
	}
}
impl TypeMap {
	pub fn deferred(&self, path: &Path) -> anyhow::Result<&Expr> {
		self.1
			.get(path)
			.ok_or_else(|| anyhow::anyhow!("no deferred {path:?}"))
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

impl std::fmt::Debug for FieldItem {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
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

impl std::fmt::Debug for Field {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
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
