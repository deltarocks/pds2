use anyhow::Result;

use crate::ast::Ident;
use crate::codec::IntRange;
use crate::hir::TypeId;
use crate::mir;
use crate::specializer::{BoxCost, Embed, Registry, Scalar, ViewPolicy};

use super::layout::MAX_STACK_ARRAY;

/// Caller-side wire encode check exposed by a native module (`check_count` / `debug_assert_tag`).
#[derive(Debug, Clone)]
pub enum EncodeCheck {
	/// Target module exposes `check_count(&val, &arg)` (Rust) / `check_count(val, arg)` (TS).
	CheckCount { arg: Ident },
	/// Target module exposes `debug_assert_tag(&val, &arg)` (Rust) / `assert_tag(val, arg)` (TS).
	AssertTag { arg: Ident },
}

/// Implicit default value for a field when omitted during sparse record construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldDefault {
	/// Scalar/numeric zero default (`0` / `0n` / `false` / `""` / empty bytes).
	Zero,
	/// Named enum variant whose wire value is `0`.
	Variant(Ident),
}

/// View of a single field looked up in a `Type::Product` during sparse record access/construction.
#[derive(Debug, Clone)]
pub enum SparseField<'a> {
	Direct {
		ty: TypeId,
		default: Option<&'a FieldDefault>,
	},
	Optional {
		ty: TypeId,
	},
	Repeated {
		ty: TypeId,
	},
	Oneof {
		group: &'a Ident,
		ty: TypeId,
	},
}

/// Structural summary of a `Variant`'s payload for wire codec codegen.
#[derive(Debug, Clone)]
pub struct VariantPayload<'a> {
	/// Boxing slot name on the last payload (`embed != Embed::Fixed`), if any.
	pub slot: Option<&'a Ident>,
	/// Payload PDS types in order matching `IrPattern::Variant::payloads`.
	pub payload_tys: Vec<TypeId>,
	/// Payload field names in TS object representation (`[]`, `["value"]`, `["tag", "value"]`, ...).
	pub ts_fields: Vec<&'static str>,
	/// If `Some(elem)`, the payload in TS is a typed-array/array of `elem`.
	pub ts_list_elem: Option<TypeId>,
}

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
	/// Optional caller-side wire encode check (`check_count` / `debug_assert_tag`).
	pub encode_check: Option<EncodeCheck>,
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
			encode_check: None,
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
			encode_check: None,
		}
	}

	pub fn from_scalar(s: Scalar) -> Self {
		let ty = match s {
			Scalar::Bool => Type::bool(),
			Scalar::String => Type::string(),
			Scalar::Bytes => Type::bytes(),
			Scalar::F32 => Type::Prim(Prim::Float(FloatWidth::F32)),
			Scalar::F64 => Type::Prim(Prim::Float(FloatWidth::F64)),
			other => Type::int(other, None),
		};
		Self::alias(ty)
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

	pub fn with_encode_check(mut self, check: Option<EncodeCheck>) -> Self {
		self.encode_check = check;
		self
	}

	/// True when this type represents the non-nominal unit type `()`.
	pub fn is_unit(&self) -> bool {
		!self.nominal && self.ty.is_unit()
	}

	/// True when this type represents the uninhabited never type (`0`).
	pub fn is_never(&self) -> bool {
		self.ty.is_never()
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
	/// Implicit default when omitted during sparse record construction (e.g. protobuf implicit presence).
	pub default: Option<FieldDefault>,
}

impl Field {
	pub fn named(name: Ident, ty: Type) -> Self {
		Self {
			name: Some(name),
			ty,
			comment_only: false,
			default: None,
		}
	}

	pub fn comment(name: Ident) -> Self {
		Self {
			name: Some(name),
			ty: Type::unit(),
			comment_only: true,
			default: None,
		}
	}

	pub fn with_default(mut self, default: FieldDefault) -> Self {
		self.default = Some(default);
		self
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

	/// Project this variant's payload to the slot/type/TS-field metadata needed by wire codec emitters.
	pub fn payload_info(&self) -> Option<VariantPayload<'_>> {
		match &self.payload {
			Type::Product(fs) if fs.is_empty() => Some(VariantPayload {
				slot: None,
				payload_tys: vec![],
				ts_fields: vec![],
				ts_list_elem: None,
			}),
			Type::Ref { id, slot, embed } => Some(VariantPayload {
				slot: (*embed != Embed::Fixed).then_some(slot.as_ref()).flatten(),
				payload_tys: vec![*id],
				ts_fields: vec!["value"],
				ts_list_elem: None,
			}),
			Type::Seq { elem, .. } => match elem.as_ref() {
				Type::Ref { id, .. } => Some(VariantPayload {
					slot: None,
					payload_tys: vec![],
					ts_fields: vec!["value"],
					ts_list_elem: Some(*id),
				}),
				_ => None,
			},
			Type::Product(fs) => {
				let mut payload_tys = Vec::with_capacity(fs.len());
				let mut ts_fields = Vec::with_capacity(fs.len());
				let mut slot = None;
				for f in fs {
					let Type::Ref {
						id,
						slot: fslot,
						embed,
					} = &f.ty
					else {
						return None;
					};
					payload_tys.push(*id);
					let label: &'static str = match f.name.as_ref().map(Ident::as_str) {
						Some("tag") => "tag",
						_ => "value",
					};
					ts_fields.push(label);
					if *embed != Embed::Fixed && fslot.is_some() {
						slot = fslot.as_ref();
					}
				}
				Some(VariantPayload {
					slot,
					payload_tys,
					ts_fields,
					ts_list_elem: None,
				})
			}
			_ => None,
		}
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

	pub fn is_never(&self) -> bool {
		matches!(self, Self::Sum { variants, .. } if variants.is_empty())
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

	pub fn as_scalar(&self) -> Option<Scalar> {
		match self {
			Self::Prim(Prim::Int { scalar, .. }) => Some(*scalar),
			Self::Prim(Prim::Float(FloatWidth::F32)) => Some(Scalar::F32),
			Self::Prim(Prim::Float(FloatWidth::F64)) => Some(Scalar::F64),
			Self::Prim(Prim::String) => Some(Scalar::String),
			Self::Sum {
				repr: SumRepr::Bool,
				..
			} => Some(Scalar::Bool),
			t if t.is_bytes() => Some(Scalar::Bytes),
			_ => None,
		}
	}

	pub fn as_transparent(&self) -> Option<TypeId> {
		match self {
			Self::Ref { id, .. } => Some(*id),
			_ => None,
		}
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

	/// If this type is a `SumRepr::Option` wrapping a `Type::Ref`, return `(target_id, slot_name)`.
	pub fn as_option_ref(&self) -> Option<(TypeId, &str)> {
		match self.as_option() {
			Some(Self::Ref { id, slot, .. }) => Some((
				*id,
				slot.as_ref().map_or("value", Ident::as_str),
			)),
			_ => None,
		}
	}

	/// If this type is a non-bytes dynamic `Seq` of `Type::Ref`, return the element `TypeId`.
	pub fn as_list(&self) -> Option<TypeId> {
		if self.is_bytes() {
			return None;
		}
		match self {
			Self::Seq {
				elem,
				len: SeqLen::Dynamic,
			} => match elem.as_ref() {
				Self::Ref { id, .. } => Some(*id),
				_ => None,
			},
			_ => None,
		}
	}

	/// If this type is a fixed-length `Seq` of `Type::Ref`, return `(elem_id, len, boxed)`.
	pub fn as_fixed_array(&self) -> Option<(TypeId, usize, bool)> {
		match self {
			Self::Seq {
				elem,
				len: SeqLen::Fixed(n),
			} => match elem.as_ref() {
				Self::Ref { id, .. } => Some((*id, *n, *n > MAX_STACK_ARRAY)),
				_ => None,
			},
			_ => None,
		}
	}

	/// If this type is a `Map` of `Type::Ref` key/value, return `(key_id, value_id)`.
	pub fn as_map(&self) -> Option<(TypeId, TypeId)> {
		match self {
			Self::Map { key, value } => match (key.as_ref(), value.as_ref()) {
				(Self::Ref { id: k, .. }, Self::Ref { id: v, .. }) => Some((*k, *v)),
				_ => None,
			},
			_ => None,
		}
	}

	/// Stored `(name, TypeId)` pairs of a flat `Type::Product` (whose fields are `Type::Ref`).
	pub fn record_fields(&self) -> Option<Vec<(Ident, TypeId)>> {
		let Self::Product(fields) = self else {
			return None;
		};
		let mut out = Vec::new();
		for f in fields {
			if !f.is_stored() {
				continue;
			}
			let name = f.name.as_ref()?;
			let Self::Ref { id, .. } = &f.ty else {
				return None;
			};
			out.push((name.clone(), *id));
		}
		Some(out)
	}

	/// Look up a field (direct, optional, repeated, or inside a oneof group) in a `Type::Product`.
	pub fn find_sparse_field(&self, name: &Ident) -> Option<SparseField<'_>> {
		let Self::Product(fields) = self else {
			return None;
		};
		for f in fields {
			if !f.is_stored() {
				continue;
			}
			if f.name.as_ref() == Some(name) {
				return match &f.ty {
					Self::Ref { id, .. } => Some(SparseField::Direct {
						ty: *id,
						default: f.default.as_ref(),
					}),
					Self::Sum {
						repr: SumRepr::Option,
						..
					} => match f.ty.as_option() {
						Some(Self::Ref { id, .. }) => Some(SparseField::Optional { ty: *id }),
						_ => None,
					},
					Self::Seq {
						elem,
						len: SeqLen::Dynamic,
					} => match elem.as_ref() {
						Self::Ref { id, .. } => Some(SparseField::Repeated { ty: *id }),
						_ => None,
					},
					_ => None,
				};
			}
			if let Some(group) = &f.name
				&& let Some(Self::Sum {
					name: Some(_),
					variants,
					..
				}) = f.ty.as_option()
				&& let Some(v) = variants.iter().find(|v| v.name == *name)
				&& let Self::Ref { id, .. } = &v.payload
			{
				return Some(SparseField::Oneof { group, ty: *id });
			}
		}
		None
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
	/// True if a value of the wrapped type can be cast to this one, its codec checks it.
	fn casts_from_value(&self) -> bool {
		false
	}
	fn view_moves(&self) -> bool {
		false
	}
	/// True if a `Seq` of byte scalars (`u8`/`i8`) borrows `&'i [u8]`/`&'i [i8]` in `RustView`.
	fn view_borrows_bytes(&self) -> bool {
		false
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr>;
	fn lower_field(
		&self,
		_cx: &crate::codec::LoweringCx,
		base: crate::codec::IrExpr,
		_id: TypeId,
		_native: &mir::NativeType,
		name: &Ident,
		_scope: &crate::codec::MirScope,
	) -> Result<crate::codec::IrExpr> {
		Ok(crate::codec::IrExpr::RecordField {
			base: Box::new(base),
			field: name.clone(),
		})
	}
	fn lower_virtual_field(
		&self,
		cx: &crate::codec::LoweringCx,
		_base: crate::codec::IrExpr,
		id: TypeId,
		_native: &mir::NativeType,
		name: &Ident,
		_scope: &crate::codec::MirScope,
	) -> Result<crate::codec::IrExpr> {
		anyhow::bail!("{} has no virtual field {name:?}", cx.name(id))
	}
	fn lower_cast(
		&self,
		cx: &crate::codec::LoweringCx,
		_base: crate::codec::IrExpr,
		id: TypeId,
		_native: &mir::NativeType,
		to: TypeId,
	) -> Result<crate::codec::IrExpr> {
		anyhow::bail!("{} can't be cast to {}", cx.name(id), cx.name(to))
	}
}

/// Resolve the `StructIr` for `id`, falling back to scalar, transparent wrapper,
/// plain record fields, or unit when no `StructLowering` is registered.
pub fn resolve_struct_ir(types: &mir::TypeMap, reg: &Registry, id: TypeId) -> StructIr {
	if !id.is_valid() {
		return StructIr::alias(Type::unit());
	}
	let resolved = crate::generator::common::resolve_alias(types, id);
	if types.is_void(resolved) {
		return StructIr::alias(Type::unit());
	}
	if reg.is_never(types, resolved) {
		return StructIr::alias(Type::never());
	}
	let mir::TypeKind::Native(n) = &types[resolved].kind else {
		return StructIr::alias(Type::unit());
	};
	if let Some(lowering) = reg.struct_lowering_of(n)
		&& let Ok(ir) = lowering.lower_struct(&StructEnv::full(types, reg, resolved, n))
	{
		return ir;
	}
	if let Some(s) = crate::generator::common::scalar_of(types, resolved) {
		return StructIr::from_scalar(s);
	}
	if let Some((spec, _)) = &n.specializer
		&& reg.is_transparent_of(n, spec.as_str())
		&& let Some(inner) = crate::specializer::specialization_use(n, crate::specializer::VALUE)
	{
		return StructIr::alias(Type::ref_fixed(inner.target, None));
	}
	if !n.fields.is_empty() {
		let fields = n
			.fields
			.iter()
			.map(|(k, t)| Field::named(k.clone(), Type::ref_fixed(t.target, None)))
			.collect();
		return StructIr::nominal(Type::product(fields));
	}
	StructIr::alias(Type::unit())
}
