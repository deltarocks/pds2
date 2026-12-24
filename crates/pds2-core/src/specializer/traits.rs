use anyhow::{Result, bail, ensure};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use super::context::{CheckCx, LowerCx};
use super::expr::{Elaborator, Traced};
use super::repr::{Codec, LanguageTokens, Repr};
use crate::ast::Ident;
use crate::hir::{HirSpecializerCtx, TypeId};
use crate::lang::JavaScript;
use crate::{hir, mir};

/// Object-safe: registered per native, invoked during AST->HIR to produce type fields.
pub trait AstHir {
	fn fields(&self, _ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		Ok(vec![])
	}
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		Ok(Projection {
			fields: self.fields(ctx)?,
			..Default::default()
		})
	}
}

#[derive(Default)]
pub struct Projection {
	pub fields: Vec<(Ident, hir::TypeKind)>,
	pub virtual_fields: Vec<(Ident, hir::TypeKind)>,
	pub arg_virtuals: Vec<Ident>,
	pub unused: Vec<Ident>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GeneratorKind {
	Rust,
	Typescript,
	Lean,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
	I8,
	U8,
	I16,
	U16,
	I32,
	U32,
	I64,
	U64,
	F32,
	F64,
	Bool,
	String,
	Bytes,
}

impl Scalar {
	pub fn is_number(self) -> bool {
		!matches!(self, Self::Bool | Self::String | Self::Bytes)
	}
	pub fn is_float(self) -> bool {
		matches!(self, Self::F32 | Self::F64)
	}
	pub const fn rust_type(self) -> &'static str {
		match self {
			Self::I8 => "i8",
			Self::U8 => "u8",
			Self::I16 => "i16",
			Self::U16 => "u16",
			Self::I32 => "i32",
			Self::U32 => "u32",
			Self::I64 => "i64",
			Self::U64 => "u64",
			Self::Bool => "bool",
			Self::F32 => "f32",
			Self::F64 => "f64",
			Self::String => "String",
			Self::Bytes => "Vec<u8>",
		}
	}
	pub fn parse(s: &str) -> Option<Self> {
		Some(match s {
			"bool" => Self::Bool,
			"string" => Self::String,
			"bytes" => Self::Bytes,
			"i8" => Self::I8,
			"u8" => Self::U8,
			"i16" => Self::I16,
			"u16" => Self::U16,
			"i32" => Self::I32,
			"u32" => Self::U32,
			"i64" => Self::I64,
			"u64" => Self::U64,
			"f32" => Self::F32,
			"f64" => Self::F64,
			_ => return None,
		})
	}
}

/// Name resolution for generated code: genco imports for another pds type's items,
/// so cross-module imports are collected and deduplicated by genco.
pub trait Names<L: Lang> {
	fn ty(&self, id: TypeId) -> Tokens<L>;
	fn serialize(&self, id: TypeId) -> Tokens<L>;
	fn deserialize(&self, id: TypeId) -> Tokens<L>;
	fn size_of(&self, id: TypeId) -> Tokens<L>;
	/// Has to be given every function which is only generated when something calls it.
	fn define(&self, _name: &str, function: Tokens<L>) -> Tokens<L> {
		function
	}
	/// If the functions of a type are generated from the codec IR.
	fn from_ir(&self, id: TypeId, codec: &str) -> bool;
	/// If something is required of the input, output or size context of a type.
	fn requires(&self, id: TypeId, direction: Direction) -> bool;
	fn sized_in_context(&self, id: TypeId) -> bool {
		self.requires(id, Direction::Size)
	}
	fn sized(&self, id: TypeId, value: Tokens<L>) -> Tokens<L> {
		self.sized_from(id, value, quote!(context))
	}
	fn sized_from(&self, id: TypeId, value: Tokens<L>, context: Tokens<L>) -> Tokens<L> {
		let size_of = self.size_of(id);
		if self.sized_in_context(id) {
			quote!($size_of($value, $context))
		} else {
			quote!($size_of($value))
		}
	}
	fn boxed(&self, owner: TypeId, slot: &Ident) -> bool;
	fn slot_ty(&self, owner: TypeId, slot: &Ident, target: TypeId) -> Tokens<L>;
	fn slot_new(&self, owner: TypeId, slot: &Ident, value: Tokens<L>) -> Tokens<L>;
	fn scalar(&self, id: TypeId) -> Option<Scalar>;
	fn nominal(&self, _id: TypeId) -> bool {
		false
	}
	fn codec_fn(&self, id: TypeId, name: &str, _codec: Option<&str>) -> Tokens<L> {
		self.item(id, name)
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens<L>;
	fn owned(&self, id: TypeId) -> Tokens<L> {
		self.ty(id)
	}
	fn view_fn(&self, id: TypeId) -> Tokens<L> {
		self.item(id, "view")
	}
	fn into_view_fn(&self, id: TypeId) -> Tokens<L> {
		self.item(id, "into_view")
	}
	fn runtime(&self, item: &str) -> Tokens<L>;
	fn runtime_type(&self, item: &str) -> Tokens<L> {
		self.runtime(item)
	}
	fn error(&self) -> Tokens<L> {
		self.runtime("Error")
	}
	fn result(&self) -> Tokens<L> {
		self.runtime("Result")
	}
	fn field(&self, _owner: TypeId, name: &str) -> String {
		name.to_owned()
	}
	fn variant(&self, _owner: TypeId, name: &str) -> String {
		name.to_owned()
	}
	fn owned_item(&self, id: TypeId, name: &str) -> Tokens<L> {
		self.item(id, name)
	}
	fn member_type(&self, _owner: TypeId, name: &str) -> String {
		name.to_owned()
	}
	fn arg(&self, _owner: TypeId, name: &str) -> String {
		name.to_owned()
	}
	fn guarded(&self, _id: TypeId) -> bool {
		false
	}
}

#[derive(Clone, Debug, Default)]
pub struct Members {
	pub fields: Vec<Ident>,
	pub variants: Vec<Ident>,
	pub types: Vec<Ident>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewPolicy {
	Opaque,
	Composite,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoxCost {
	Low,
	High,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Embed {
	Indirect,
	Fixed,
	Boxable(BoxCost),
}

pub trait SlotVisitor {
	fn slot(&mut self, name: &Ident, target: TypeId, embed: Embed);
}

pub use crate::struct_ir::EncodeCheck;

pub trait NativeLayout {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor);
	fn members(&self, _native: &mir::NativeType) -> Members {
		Members::default()
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Direction {
	Input,
	Output,
	Size,
}

impl Direction {
	pub const ALL: [Self; 3] = [Self::Input, Self::Output, Self::Size];
	pub const fn name(self) -> &'static str {
		match self {
			Self::Input => "input",
			Self::Output => "output",
			Self::Size => "size",
		}
	}
	pub const fn subject(self) -> &'static str {
		match self {
			Self::Input => "input",
			Self::Output => "output",
			Self::Size => "size context",
		}
	}
}

pub type Requirement<L> = Box<dyn Fn(&dyn Names<L>) -> Tokens<L>>;

pub struct IoRequirements<'a, L: Lang> {
	pub input: &'a [Tokens<L>],
	pub output: &'a [Tokens<L>],
	pub size: &'a [Tokens<L>],
}

impl<L: Lang> Clone for IoRequirements<'_, L> {
	fn clone(&self) -> Self {
		*self
	}
}

impl<L: Lang> Copy for IoRequirements<'_, L> {}

impl<L: Lang> IoRequirements<'_, L> {
	pub fn own_io(&self, direction: Direction, types: &mir::TypeMap, id: TypeId) -> Result<()> {
		let (list, way) = match direction {
			Direction::Input => (self.input, "read from an input"),
			Direction::Output => (self.output, "written through an output"),
			Direction::Size => (self.size, "sized in a context"),
		};
		ensure!(
			list.is_empty(),
			"{} is {way} of its own, which has nothing its values require",
			types[id].name.readable_name()
		);
		Ok(())
	}
}

pub trait FunctionCodegen<L: LanguageTokens, C: Codec<R>, R: Repr<Lang = L>> {
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<L>>;
	/// If the functions are generated from the codec IR, with all of their variants.
	fn from_ir(&self) -> bool {
		false
	}
}

pub trait CodecFunctions<R: Repr> {
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<R::Lang>>;
	fn from_ir(&self) -> bool;
}

pub(super) struct OfCodec<S, C, R>(pub(super) S, pub(super) std::marker::PhantomData<(C, R)>);

impl<R: Repr, C: Codec<R>, S: FunctionCodegen<R::Lang, C, R>> CodecFunctions<R>
	for OfCodec<S, C, R>
{
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<R::Lang>> {
		self.0.functions(ctx)
	}
	fn from_ir(&self) -> bool {
		self.0.from_ir()
	}
}

pub type CodecList<R> = Vec<(&'static str, Box<dyn CodecFunctions<R>>)>;

/// Object-safe per language: registered per specializer, produces the module
/// contents for a concrete native instance in the generator's language.
pub trait StructCodegen<L: LanguageTokens, R: Repr<Lang = L>> {
	fn generate(&self, ctx: &R::Cx<'_>) -> Result<Tokens<L>> {
		bail!("{:?} is generated per codec", ctx.as_ref().id)
	}
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<L>,
	) -> Option<Tokens<L>> {
		None
	}
	fn construct(
		&self,
		_cx: &LowerCx<L>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens<L>> {
		bail!("{id:?} has no construction {c:?}")
	}
	fn cast(
		&self,
		_cx: &LowerCx<L>,
		id: TypeId,
		_native: &mir::NativeType,
		_value: Tokens<L>,
		to: TypeId,
	) -> Result<Tokens<L>> {
		bail!("{id:?} has no cast to {to:?}")
	}
	fn nominal(&self) -> bool {
		false
	}
	fn declare(&self, ctx: &R::Cx<'_>) -> Result<Tokens<L>> {
		bail!(
			"{:?} declares no type apart from its functions",
			ctx.as_ref().id
		)
	}
	fn check_ts_bool(
		&self,
		_types: &mir::TypeMap,
		_native: &mir::NativeType,
		_truthy: &Ident,
	) -> Result<()> {
		bail!("ts_bool needs a union of two variants without values")
	}
	fn nullable(&self, _native: &mir::NativeType) -> bool {
		false
	}
	fn value_traits(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn wraps_nullable(&self, _native: &mir::NativeType, _slot: &Ident) -> bool {
		false
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Opaque
	}
	fn view_borrows(&self, _types: &mir::TypeMap, _native: &mir::NativeType) -> bool {
		false
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		false
	}
	fn view_heap(&self, _native: &mir::NativeType) -> bool {
		false
	}
	fn view_moves(&self) -> bool {
		false
	}
	fn into_view(&self, _ctx: &R::Cx<'_>) -> Result<Option<Tokens<L>>> {
		Ok(None)
	}
}

pub trait Parser {
	fn parse(&self, data: &[u8]) -> Result<crate::ast::Value>;
}

pub trait Function {
	fn call(
		&self,
		cx: &Elaborator,
		ty: Option<TypeId>,
		args: &[mir::Expr],
	) -> Result<Option<mir::Expr>>;
	fn rust_check(&self, _cx: &CheckCx<Rust>, _call: &Traced) -> Result<Option<rust::Tokens>> {
		Ok(None)
	}
	fn ts_check(
		&self,
		_cx: &CheckCx<JavaScript>,
		_call: &Traced,
	) -> Result<Option<Tokens<JavaScript>>> {
		Ok(None)
	}
}
