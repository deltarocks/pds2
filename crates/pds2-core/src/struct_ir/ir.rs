use anyhow::Result;

use crate::ast::Ident;
use crate::codec::IntRange;
use crate::hir::TypeId;
use crate::mir;
use crate::specializer::{BoxCost, Embed, Registry, Scalar, ViewPolicy};

/// Language-neutral structural definition of a native type.
///
/// Built from a 6-constructor closed algebraic type universe (`Type`),
/// separating mathematical structure from target-specific presentation and
/// specializer-owned helper functions.
#[derive(Debug, Clone)]
pub struct StructIr {
	pub ty: Type,
	/// True if this module declares a nominal type (`struct`/`enum`) rather than an alias (`type Ty = ...`).
	pub nominal: bool,
	/// True if Rust/TS callers may inline `ty` at use sites instead of referencing `module::Ty`.
	pub inline: bool,
	/// True if Rust nominal types derive `Default`.
	pub derive_default: bool,
	/// True if `RustView` (`&'i ...`) is supported for this type.
	pub supports_view: bool,
}

impl StructIr {
	/// Structural type alias (`type Ty = ...`), inlined by default.
	pub fn alias(ty: Type) -> Self {
		let inline = !ty.is_unit()
			&& !matches!(
				ty,
				Type::Prim(Prim::Int { .. })
					| Type::Sum {
						repr: SumRepr::Bool,
						..
					}
			);
		Self {
			ty,
			nominal: false,
			inline,
			derive_default: false,
			supports_view: true,
		}
	}

	/// Nominal type declaration (`struct Ty` / `enum Ty`), never inlined.
	pub fn nominal(ty: Type) -> Self {
		Self {
			ty,
			nominal: true,
			inline: false,
			derive_default: false,
			supports_view: true,
		}
	}

	pub fn with_inline(mut self, inline: bool) -> Self {
		self.inline = inline;
		self
	}

	pub fn with_derive_default(mut self, derive_default: bool) -> Self {
		self.derive_default = derive_default;
		self
	}

	pub fn with_supports_view(mut self, supports_view: bool) -> Self {
		self.supports_view = supports_view;
		self
	}
}

/// Closed 6-constructor algebraic type universe.
///
/// - `Unit` (`1`)      = `Type::Product(vec![])`
/// - `Never` (`0`)     = `Type::Sum { name: None, variants: vec![], repr: SumRepr::Tagged }`
/// - `Bool` (`1 + 1`)  = `Type::Sum { ..., repr: SumRepr::Bool }`
/// - `Option<T>` (`1 + T`) = `Type::Sum { ..., repr: SumRepr::Option }`
/// - `Bytes` (`u8*`)   = `Type::Seq { elem: Prim(u8), len: SeqLen::Dynamic }`
/// - `Transparent(T)`  = `Type::Ref { id: T, .. }`
#[derive(Debug, Clone)]
pub enum Type {
	/// Base numeric / text sorts: `Int` (with optional range refinement), `Float`, `String`.
	Prim(Prim),
	/// Reference to another PDS schema type (handles recursion & transparent aliases).
	Ref {
		id: TypeId,
		/// Slot name for boxing analysis (if this reference is an owned/boxable slot).
		slot: Option<Ident>,
		embed: Embed,
	},
	/// Cartesian product `Π (fᵢ : Tᵢ)`. Empty = Unit (`1`).
	Product(Vec<Field>),
	/// Disjoint union / coproduct `Σ (cᵢ : Tᵢ)`. Empty = Never (`0`).
	Sum {
		/// Optional name when nested inside a `Product` (hoisted to a sibling enum in Rust).
		name: Option<Ident>,
		variants: Vec<Variant>,
		repr: SumRepr,
	},
	/// Sequence `T*` (Dynamic) or `Tⁿ` (Fixed(n)).
	Seq { elem: Box<Type>, len: SeqLen },
	/// Finite partial map `K ⇀ V`.
	Map { key: Box<Type>, value: Box<Type> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prim {
	Int {
		scalar: Scalar,
		range: Option<IntRange>,
	},
	Float(FloatWidth),
	String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatWidth {
	F32,
	F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeqLen {
	Dynamic,
	Fixed(usize),
}

/// Canonical representation marker for a `Type::Sum`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SumRepr {
	/// Standard tagged sum (`enum` / `{ kind: ... }` / `inductive`).
	#[default]
	Tagged,
	/// Canonical `1 + T` option (`Option<T>` / `T | null` / `Option T`).
	Option,
	/// Canonical `1 + 1` boolean (`bool` / `boolean` / `Bool`).
	Bool,
	/// Tagged enum in Rust/Lean, untagged literal union in TS (`"A" | "B" | T`).
	UntaggedTs,
}

#[derive(Debug, Clone)]
pub struct Field {
	pub name: Option<Ident>,
	pub ty: Type,
	/// Non-stored virtual field comment (emitted as `// <name> - virtual field` in Rust structs).
	pub comment_only: bool,
}

impl Field {
	pub fn named(name: Ident, ty: Type) -> Self {
		Self {
			name: Some(name),
			ty,
			comment_only: false,
		}
	}

	pub fn comment(name: Ident) -> Self {
		Self {
			name: Some(name),
			ty: Type::unit(),
			comment_only: true,
		}
	}

	pub fn is_stored(&self) -> bool {
		!self.comment_only
	}
}

#[derive(Debug, Clone)]
pub struct Variant {
	pub name: Ident,
	pub payload: Type,
}

impl Variant {
	pub fn unit(name: Ident) -> Self {
		Self {
			name,
			payload: Type::unit(),
		}
	}

	pub fn with_payload(name: Ident, payload: Type) -> Self {
		Self { name, payload }
	}
}

impl Type {
	pub fn unit() -> Self {
		Self::Product(Vec::new())
	}

	pub fn never() -> Self {
		Self::Sum {
			name: None,
			variants: Vec::new(),
			repr: SumRepr::Tagged,
		}
	}

	pub fn bool() -> Self {
		Self::Sum {
			name: None,
			variants: vec![
				Variant::unit(Ident::new("false")),
				Variant::unit(Ident::new("true")),
			],
			repr: SumRepr::Bool,
		}
	}

	pub fn option(inner: Type) -> Self {
		Self::Sum {
			name: None,
			variants: vec![
				Variant::unit(Ident::new("none")),
				Variant::with_payload(Ident::new("some"), inner),
			],
			repr: SumRepr::Option,
		}
	}

	pub fn int(scalar: Scalar, range: Option<IntRange>) -> Self {
		Self::Prim(Prim::Int { scalar, range })
	}

	pub fn bytes() -> Self {
		Self::Seq {
			elem: Box::new(Self::int(Scalar::U8, None)),
			len: SeqLen::Dynamic,
		}
	}

	pub fn string() -> Self {
		Self::Prim(Prim::String)
	}

	pub fn seq(elem: Type) -> Self {
		Self::Seq {
			elem: Box::new(elem),
			len: SeqLen::Dynamic,
		}
	}

	pub fn array(elem: Type, len: usize) -> Self {
		Self::Seq {
			elem: Box::new(elem),
			len: SeqLen::Fixed(len),
		}
	}

	pub fn map(key: Type, value: Type) -> Self {
		Self::Map {
			key: Box::new(key),
			value: Box::new(value),
		}
	}

	pub fn ref_fixed(id: TypeId, slot: Option<Ident>) -> Self {
		Self::Ref {
			id,
			slot,
			embed: Embed::Fixed,
		}
	}

	pub fn ref_indirect(id: TypeId, slot: Option<Ident>) -> Self {
		Self::Ref {
			id,
			slot,
			embed: Embed::Indirect,
		}
	}

	pub fn ref_boxable(id: TypeId, slot: Ident, cost: BoxCost) -> Self {
		Self::Ref {
			id,
			slot: Some(slot),
			embed: Embed::Boxable(cost),
		}
	}

	pub fn product(fields: Vec<Field>) -> Self {
		Self::Product(fields)
	}

	pub fn sum(variants: Vec<Variant>, repr: SumRepr) -> Self {
		Self::Sum {
			name: None,
			variants,
			repr,
		}
	}

	pub fn is_unit(&self) -> bool {
		matches!(self, Self::Product(fields) if fields.is_empty())
	}

	pub fn is_bytes(&self) -> bool {
		matches!(
			self,
			Self::Seq {
				elem,
				len: SeqLen::Dynamic,
			} if matches!(elem.as_ref(), Self::Prim(Prim::Int { scalar: Scalar::U8, range: None }))
		)
	}

	/// If this type is a `SumRepr::Option` sum, return the inner `some` payload type.
	pub fn as_option(&self) -> Option<&Type> {
		match self {
			Self::Sum {
				variants,
				repr: SumRepr::Option,
				..
			} => variants.iter().find(|v| !v.payload.is_unit()).map(|v| &v.payload),
			_ => None,
		}
	}

	/// Extract the top-level boxing slot name if this type is a boxed-slot `Ref`.
	pub fn ref_slot(&self) -> Option<&Ident> {
		match self {
			Self::Ref { slot, .. } => slot.as_ref(),
			_ => None,
		}
	}
}

/// Context passed to `StructLowering::lower_struct`.
#[derive(Clone, Copy)]
pub struct StructEnv<'a> {
	pub types: Option<&'a mir::TypeMap>,
	pub reg: Option<&'a Registry>,
	pub id: TypeId,
	pub native: &'a mir::NativeType,
}

impl<'a> StructEnv<'a> {
	pub fn full(
		types: &'a mir::TypeMap,
		reg: &'a Registry,
		id: TypeId,
		native: &'a mir::NativeType,
	) -> Self {
		Self {
			types: Some(types),
			reg: Some(reg),
			id,
			native,
		}
	}

	pub fn native_only(id: TypeId, native: &'a mir::NativeType) -> Self {
		Self {
			types: None,
			reg: None,
			id,
			native,
		}
	}

	pub fn with_types(types: &'a mir::TypeMap, id: TypeId, native: &'a mir::NativeType) -> Self {
		Self {
			types: Some(types),
			reg: None,
			id,
			native,
		}
	}

	pub fn is_void(&self, ty: TypeId) -> bool {
		self.types.is_some_and(|t| t.is_void(ty))
	}

	pub fn is_never(&self, ty: TypeId) -> bool {
		match (self.types, self.reg) {
			(Some(t), Some(r)) => r.is_never(t, ty),
			_ => false,
		}
	}

	pub fn check_helper(&self, name: &str, scalar: Scalar) -> Result<()> {
		let Some(types) = self.types else {
			return Ok(());
		};
		let id = crate::specializer::specialization_use(self.native, name)
			.ok_or_else(|| anyhow::anyhow!("missing helper type `{name}`"))?
			.target;
		anyhow::ensure!(
			crate::generator::common::scalar_of(types, id) == Some(scalar),
			"`{name}` is {}, it has to be a `@scalar {}`",
			types[id].name.readable_name(),
			format!("{scalar:?}").to_lowercase()
		);
		Ok(())
	}
}

/// Trait implemented by specializers to describe their structural type definition once.
pub trait StructLowering {
	fn is_nominal(&self) -> bool {
		false
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Opaque
	}
	fn view_moves(&self) -> bool {
		false
	}
	/// True if a `Seq` of byte scalars (`u8`/`i8`) borrows `&'i [u8]`/`&'i [i8]` in `RustView`.
	fn view_borrows_bytes(&self) -> bool {
		false
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr>;
}

/// Resolve the `StructIr` for `id`, if its specializer implements `StructLowering`.
pub fn resolve_struct_ir(
	types: &mir::TypeMap,
	reg: &Registry,
	id: TypeId,
) -> Result<Option<StructIr>> {
	if !id.is_valid() {
		return Ok(Some(StructIr::alias(Type::unit())));
	}
	let resolved = crate::generator::common::resolve_alias(types, id);
	if types.is_void(resolved) {
		return Ok(Some(StructIr::alias(Type::unit())));
	}
	if reg.is_never(types, resolved) {
		return Ok(Some(StructIr::alias(Type::never())));
	}
	let mir::TypeKind::Native(native) = &types[resolved].kind else {
		return Ok(Some(StructIr::alias(Type::unit())));
	};
	if let Some(lowering) = reg.struct_lowering_of(native) {
		return Ok(Some(
			lowering.lower_struct(&StructEnv::full(types, reg, resolved, native))?,
		));
	}
	Ok(None)
}
