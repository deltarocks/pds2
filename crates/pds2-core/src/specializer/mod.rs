use std::any::Any;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::lang::JavaScript;
use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

pub mod check;
pub mod eval;
pub mod model;
pub mod expr;
pub mod reflect;
pub mod ts;

use expr::{Elaborator, Traced, ValueModel};

use crate::ast::Ident;
use crate::definition::{BUILTIN_STATEMENTS, Definition};
use crate::generator::layout::{self, Layout};
use crate::hir::{HirSpecializerCtx, TypeId};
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
	fn sized_in_context(&self, id: TypeId) -> bool;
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

#[derive(Debug, Default)]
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

pub trait NativeLayout {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor);
	fn members(&self, _native: &mir::NativeType) -> Members {
		Members::default()
	}
}

pub struct NativeCx<'a, L: Lang> {
	pub id: TypeId,
	/// the selected def_native overload
	pub variant: &'a Ident,
	pub native: &'a mir::NativeType,
	/// value params of the def (`argument(size)` + closure-converted captures), with
	/// resolved types
	pub params: &'a [(Ident, TypeId)],
	pub names: &'a dyn Names<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub lower: &'a dyn Fn(&mir::Expr, bool) -> Result<Tokens<L>>,
	pub match_branch: &'a dyn Fn(Tokens<L>, &mir::Pattern, Tokens<L>) -> Result<Tokens<L>>,
	pub match_test: &'a dyn Fn(Tokens<L>, &mir::Pattern) -> Result<Tokens<L>>,
}

impl<'a, L: Lang> AsRef<NativeCx<'a, L>> for NativeCx<'a, L> {
	fn as_ref(&self) -> &NativeCx<'a, L> {
		self
	}
}

/// Everything a native codegen needs to emit the module contents for one concrete
/// (monomorphized) native instance.
pub struct CodeCx<'a, L: Lang> {
	/// resolve a top-level type by name (e.g. `u8` for raw byte IO)
	/// the `pub struct Args<'a> { ... }` declaration for this def's params (empty
	/// tokens when there are none)
	pub args_struct: &'a dyn Fn() -> Tokens<L>,
	pub args_param: &'a dyn Fn() -> Tokens<L>,
	pub pass_args: &'a dyn Fn(&mir::Type) -> Tokens<L>,
	pub exprs: &'a [mir::Expr],
	pub cast_to: &'a [TypeId],
	pub virtual_used: &'a dyn Fn(&str) -> bool,
	pub read: &'a dyn Fn(&mir::Expr, bool) -> Tokens<L>,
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

pub struct RustCx<'a> {
	pub core: NativeCx<'a, Rust>,
	pub code: CodeCx<'a, Rust>,
	pub requirements: IoRequirements<'a, Rust>,
	pub operand: &'a dyn Fn(&mir::Expr, bool) -> rust::Tokens,
	pub view: bool,
	pub take: bool,
	pub type_name: Option<&'a str>,
	pub move_only: bool,
	pub converts: bool,
}

pub struct TsCx<'a> {
	pub core: NativeCx<'a, JavaScript>,
	pub code: CodeCx<'a, JavaScript>,
	pub requirements: IoRequirements<'a, JavaScript>,
}

impl<'a> AsRef<NativeCx<'a, Rust>> for RustCx<'a> {
	fn as_ref(&self) -> &NativeCx<'a, Rust> {
		&self.core
	}
}

impl<'a> AsRef<NativeCx<'a, JavaScript>> for TsCx<'a> {
	fn as_ref(&self) -> &NativeCx<'a, JavaScript> {
		&self.core
	}
}

pub trait CodecCx<'a, L: LanguageTokens> {
	fn core(&self) -> &NativeCx<'a, L>;
	fn code(&self) -> &CodeCx<'a, L>;
	fn codec(&self) -> &'static str;
	fn func(&self, name: &str) -> String {
		format!("{name}_{}", self.codec())
	}
	/// a full `deserialize(input, args...)` call expression for a type-use,
	/// threading the use's bound arguments (assumes `input`/`args` in scope)
	fn deserialize_call(&self, u: &mir::Type) -> Tokens<L>
	where
		L: Layout,
	{
		self.deserialize_from(u, quote!(input))
	}
	fn deserialize_at(&self, u: &mir::Type, used: usize) -> Tokens<L>
	where
		L: Layout,
	{
		let pass = (self.code().pass_args)(u);
		let args = std::iter::once(quote!(input))
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call_at(self.core().names.deserialize(u.target), args, used)
	}
	fn deserialize_from(&self, u: &mir::Type, input: Tokens<L>) -> Tokens<L>
	where
		L: Layout,
	{
		let pass = (self.code().pass_args)(u);
		let args = std::iter::once(input)
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call(self.core().names.deserialize(u.target), args)
	}
	fn de_params(&self, input: Tokens<L>) -> Tokens<L> {
		let args = (self.code().args_param)();
		quote!(($input$(if !args.is_empty() => , $args)))
	}
}

pub struct RustCodecCx<'c, 'a> {
	cx: &'c RustCx<'a>,
	io: RustIo,
	pub wire: Wire,
	codec: &'static str,
}

impl<'a> std::ops::Deref for RustCodecCx<'_, 'a> {
	type Target = RustCx<'a>;
	fn deref(&self) -> &RustCx<'a> {
		self.cx
	}
}

impl<'a> CodecCx<'a, Rust> for RustCodecCx<'_, 'a> {
	fn core(&self) -> &NativeCx<'a, Rust> {
		&self.cx.core
	}
	fn code(&self) -> &CodeCx<'a, Rust> {
		&self.cx.code
	}
	fn codec(&self) -> &'static str {
		self.codec
	}
}

impl RustCodecCx<'_, '_> {
	pub fn signature(&self) -> RustSignature {
		self.io
			.signature(self.cx.requirements, self.cx.core.names.result())
	}
	pub fn io(&self) -> (rust::Tokens, rust::Tokens, rust::Tokens) {
		let signature = self.signature();
		(signature.input, signature.output, signature.result)
	}
	pub fn input(&self) -> rust::Tokens {
		quote!($(self.signature().input)$(self.cx.lt()))
	}
	pub fn scratch_output(&self) -> Result<rust::Tokens> {
		let core = &self.cx.core;
		self.cx
			.requirements
			.own_io(Direction::Output, core.types, core.id)?;
		Ok(quote!($(self.io.output())::new()))
	}
	pub fn de_generics(&self) -> rust::Tokens {
		self.signature().de_generics
	}
	pub fn de_where(&self) -> rust::Tokens {
		self.signature().de_where
	}
	pub fn ser_generics(&self) -> rust::Tokens {
		self.signature().ser_generics
	}
	pub fn ser_where(&self) -> rust::Tokens {
		self.signature().ser_where
	}
	pub fn size_generics(&self) -> rust::Tokens {
		self.signature().size_generics
	}
	pub fn size_context(&self) -> rust::Tokens {
		self.signature().size_context
	}
	pub fn size_where(&self) -> rust::Tokens {
		self.signature().size_where
	}
	pub fn sink(&self) -> rust::Tokens {
		quote!(output.sink_mut())
	}
}

pub struct TsCodecCx<'c, 'a> {
	cx: &'c TsCx<'a>,
	io: TsIo,
	pub wire: Wire,
	codec: &'static str,
}

impl<'a> std::ops::Deref for TsCodecCx<'_, 'a> {
	type Target = TsCx<'a>;
	fn deref(&self) -> &TsCx<'a> {
		self.cx
	}
}

impl<'a> CodecCx<'a, JavaScript> for TsCodecCx<'_, 'a> {
	fn core(&self) -> &NativeCx<'a, JavaScript> {
		&self.cx.core
	}
	fn code(&self) -> &CodeCx<'a, JavaScript> {
		&self.cx.code
	}
	fn codec(&self) -> &'static str {
		self.codec
	}
}

impl TsCodecCx<'_, '_> {
	fn io_type(&self, item: &str) -> Tokens<JavaScript> {
		let names = self.cx.core.names;
		match self.io.namespace {
			None => names.runtime_type(item),
			Some(namespace) => quote!($(names.runtime_type(namespace)).$item),
		}
	}
	pub fn own_io(&self, direction: Direction) -> Result<()> {
		let core = &self.cx.core;
		self.cx.requirements.own_io(direction, core.types, core.id)
	}
	pub fn input(&self) -> Tokens<JavaScript> {
		ts_narrowed(self.io_type("Input"), self.cx.requirements.input)
	}
	pub fn output(&self) -> Tokens<JavaScript> {
		ts_narrowed(self.io_type("Output"), self.cx.requirements.output)
	}
	pub fn size_context(&self) -> Tokens<JavaScript> {
		ts_size_context(self.cx.requirements.size)
	}
	pub fn sink(&self) -> Tokens<JavaScript> {
		quote!(output)
	}
}

impl<'a> RustCx<'a> {
	pub fn of_codec<C: RustWireCodec<R>, R: RustRepr>(&self) -> RustCodecCx<'_, 'a> {
		RustCodecCx {
			cx: self,
			io: C::IO,
			wire: C::WIRE,
			codec: <C as Codec<R>>::NAME,
		}
	}
}

impl<'a> TsCx<'a> {
	pub fn of_codec<C: TsWireCodec>(&self) -> TsCodecCx<'_, 'a> {
		TsCodecCx {
			cx: self,
			io: C::IO,
			wire: C::WIRE,
			codec: <C as Codec<TsDefault>>::NAME,
		}
	}
}

pub struct LowerCx<'a, L: Lang> {
	pub names: &'a dyn Names<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
}

impl<L: Lang> NativeCx<'_, L> {
	pub fn specialization_use(&self, name: &str) -> Result<&mir::Type> {
		specialization_use(self.native, name)
			.ok_or_else(|| anyhow!("generic {name:?} is not bound"))
	}
	pub fn specialization(&self, name: &str) -> Result<TypeId> {
		Ok(self.specialization_use(name)?.target)
	}
	pub fn helper(&self, name: &str, scalar: Scalar) -> Result<TypeId> {
		let id = self.specialization(name)?;
		ensure!(
			self.names.scalar(id) == Some(scalar),
			"`{name}` is {}, it has to be a `@scalar {}`",
			self.types[id].name.readable_name(),
			format!("{scalar:?}").to_lowercase()
		);
		Ok(id)
	}
	pub fn boxed(&self, slot: &Ident) -> bool {
		self.names.boxed(self.id, slot)
	}
	pub fn slot_ty(&self, slot: &Ident, target: TypeId) -> Tokens<L> {
		self.names.slot_ty(self.id, slot, target)
	}
	pub fn slot_new(&self, slot: &Ident, value: Tokens<L>) -> Tokens<L> {
		self.names.slot_new(self.id, slot, value)
	}
	pub fn field(&self, name: &str) -> String {
		self.names.field(self.id, name)
	}
	pub fn variant(&self, name: &str) -> String {
		self.names.variant(self.id, name)
	}
	pub fn member_type(&self, name: &str) -> String {
		self.names.member_type(self.id, name)
	}
	pub fn arg(&self, name: &str) -> String {
		self.names.arg(self.id, name)
	}
	pub fn runtime(&self, item: &str) -> Tokens<L> {
		self.names.runtime(item)
	}
	pub fn runtime_type(&self, item: &str) -> Tokens<L> {
		self.names.runtime_type(item)
	}
	pub fn error(&self) -> Tokens<L> {
		self.names.error()
	}
	/// an error the native lists in its `throws`
	pub fn thrown_id(&self, name: &str) -> Result<TypeId> {
		self.native
			.throws
			.iter()
			.find(|(_, id)| self.types[*id].name.item.as_str() == name)
			.map(|(_, id)| *id)
			.ok_or_else(|| {
				anyhow!(
					"{} fails with {name}: import the native from its library, or import {name} and list it in `throws`",
					self.types[self.id].name.readable_name()
				)
			})
	}
	pub fn thrown(&self, name: &str) -> Result<Tokens<L>> {
		Ok(self.names.ty(self.thrown_id(name)?))
	}
	/// the declared type of a virtual field, if the variant declares it
	pub fn virtual_field(&self, name: &str) -> Option<TypeId> {
		self.native
			.virtual_fields
			.iter()
			.find(|(n, _)| n.as_str() == name)
			.map(|(_, t)| t.target)
	}
}

impl RustCx<'_> {
	pub fn lt(&self) -> rust::Tokens {
		if self.view { quote!(<'i>) } else { quote!() }
	}
	pub fn this(&self) -> rust::Tokens {
		quote!(Ty$(self.lt()))
	}
	pub fn nominal(&self) -> rust::Tokens {
		match self.type_name {
			Some(name) => quote!($name$(self.lt())),
			None => self.this(),
		}
	}
	pub fn derive(&self) -> rust::Tokens {
		let extra = self
			.core
			.types
			.0
			.get(&self.core.id)
			.map(|d| d.derives.as_slice())
			.unwrap_or_default();
		if self.move_only {
			return quote!(#[derive(Debug$(for d in extra => , $(d.as_str())))]);
		}
		quote!(#[derive(Debug, Clone, PartialEq$(for d in extra => , $(d.as_str())))])
	}
	pub fn owned_this(&self) -> rust::Tokens {
		self.core.names.owned(self.core.id)
	}
	pub fn into_path(&self) -> rust::Tokens {
		if self.take {
			self.owned_this()
		} else {
			quote!(Ty)
		}
	}
	pub fn into_view_fn(&self, body: rust::Tokens) -> rust::Tokens {
		let owned = self.owned_this();
		if self.take {
			quote! {
				pub fn into_view(_0: &mut $(&owned)) -> $(&owned) {
					$body
				}
			}
		} else {
			quote! {
				pub fn into_view<'i>(_0: &'i mut $(&owned)) -> Ty<'i> {
					$body
				}
			}
		}
	}
}

/// A token type a generator produces, tied to its dedicated codegen storage in
/// [`Registry`] (one field per language: trait objects of different `T` can't share
/// a map).
pub trait Codec<R: Repr>: 'static {
	const NAME: &'static str;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Wire {
	Bytes,
	Bits,
}

impl Wire {
	pub const fn name(self) -> &'static str {
		match self {
			Self::Bytes => "bytes",
			Self::Bits => "bits",
		}
	}
	pub const fn bit_sized(self) -> bool {
		matches!(self, Self::Bits)
	}
}

pub trait WireCodec: 'static {
	const NAME: &'static str;
	const WIRE: Wire;
}

#[derive(Debug, Clone, Copy)]
pub struct RustBacking {
	pub bound: (&'static str, &'static str),
	pub over_slice: (&'static str, &'static str),
}

#[derive(Debug, Clone, Copy)]
pub struct RustIo {
	pub input: (&'static str, &'static str),
	pub output: (&'static str, &'static str),
	pub from_slice: &'static str,
	pub backing: Option<RustBacking>,
}

pub struct RustSignature {
	pub input: rust::Tokens,
	pub output: rust::Tokens,
	pub result: rust::Tokens,
	pub de_generics: rust::Tokens,
	pub de_where: rust::Tokens,
	pub ser_generics: rust::Tokens,
	pub ser_where: rust::Tokens,
	pub size_generics: rust::Tokens,
	pub size_context: rust::Tokens,
	pub size_where: rust::Tokens,
}

fn rust_where(param: &str, bounds: Vec<rust::Tokens>) -> rust::Tokens {
	if bounds.is_empty() {
		return quote!();
	}
	quote!($[' ']where $param: $(for b in bounds join ( + ) => $b))
}

pub fn ts_narrowed(
	base: Tokens<JavaScript>,
	requirements: &[Tokens<JavaScript>],
) -> Tokens<JavaScript> {
	quote!($base$(for r in requirements => $[' ']& $r))
}

pub fn ts_size_context(requirements: &[Tokens<JavaScript>]) -> Tokens<JavaScript> {
	if requirements.is_empty() {
		return quote!();
	}
	quote!(, context: $(for r in requirements join ( & ) => $r))
}

impl RustIo {
	pub fn input(&self) -> rust::Import {
		rust::import(self.input.0, self.input.1)
	}
	pub fn output(&self) -> rust::Import {
		rust::import(self.output.0, self.output.1)
	}
	pub fn over_slice(&self) -> rust::Import {
		let (module, name) = self.backing.map_or(self.input, |b| b.over_slice);
		rust::import(module, name)
	}
	pub fn signature(&self, requirements: IoRequirements<Rust>, result: rust::Tokens) -> RustSignature {
		let Some(backing) = self.backing else {
			return RustSignature {
				input: quote!($(self.input())),
				output: quote!($(self.output())),
				result,
				de_generics: quote!(),
				de_where: quote!(),
				ser_generics: quote!(),
				ser_where: quote!(),
				size_generics: quote!(),
				size_context: quote!(),
				size_where: quote!(),
			};
		};
		let sized = !requirements.size.is_empty();
		let backing = rust::import(backing.bound.0, backing.bound.1);
		RustSignature {
			input: quote!($(self.input())<'static, B>),
			output: quote!($(self.output())<S>),
			result,
			de_generics: quote!(<B>),
			de_where: rust_where(
				"B",
				std::iter::once(quote!($backing<'static>))
					.chain(requirements.input.iter().cloned())
					.collect(),
			),
			ser_generics: quote!(<S>),
			ser_where: rust_where("S", requirements.output.to_vec()),
			size_generics: if sized { quote!(<S>) } else { quote!() },
			size_context: if sized { quote!(, context: &mut S) } else { quote!() },
			size_where: rust_where("S", requirements.size.to_vec()),
		}
	}
}

pub trait RustWireCodec<R: RustRepr>: Codec<R> + WireCodec {
	const IO: RustIo;
}

#[derive(Debug, Clone, Copy)]
pub struct TsIo {
	pub namespace: Option<&'static str>,
}

pub trait TsWireCodec: Codec<TsDefault> + WireCodec {
	const IO: TsIo;
}

pub trait Repr: 'static {
	type Lang: LanguageTokens;
	const NAME: &'static str;
	const TEST_ROOTS: bool;
	type Cx<'a>: AsRef<NativeCx<'a, Self::Lang>>;
}

pub trait RustRepr: for<'a> Repr<Lang = Rust, Cx<'a> = RustCx<'a>> {}

pub struct RustDefault;

impl Repr for RustDefault {
	type Lang = Rust;
	const NAME: &'static str = "default";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustDefault {}

pub struct RustShared;

impl Repr for RustShared {
	type Lang = Rust;
	const NAME: &'static str = "shared";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustShared {}

pub struct RustView;

impl Repr for RustView {
	type Lang = Rust;
	const NAME: &'static str = "view";
	const TEST_ROOTS: bool = false;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustView {}

pub struct TsDefault;

impl Repr for TsDefault {
	type Lang = JavaScript;
	const NAME: &'static str = "default";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = TsCx<'a>;
}

pub struct LeanModel;

impl Repr for LeanModel {
	type Lang = crate::lang::Lean;
	const NAME: &'static str = "model";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = NativeCx<'a, crate::lang::Lean>;
}

pub trait FunctionCodegen<L: LanguageTokens, C: Codec<R>, R: Repr<Lang = L>> {
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<L>>;
}

pub trait CodecFunctions<R: Repr> {
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<R::Lang>>;
}

struct OfCodec<S, C, R>(S, std::marker::PhantomData<(C, R)>);

impl<R: Repr, C: Codec<R>, S: FunctionCodegen<R::Lang, C, R>> CodecFunctions<R> for OfCodec<S, C, R> {
	fn functions(&self, ctx: &R::Cx<'_>) -> Result<Tokens<R::Lang>> {
		self.0.functions(ctx)
	}
}

pub type CodecList<R> = Vec<(&'static str, Box<dyn CodecFunctions<R>>)>;

pub trait LanguageTokens: Lang + Sized + 'static {
	const NAME: &'static str;
}

impl LanguageTokens for Rust {
	const NAME: &'static str = "rust";
}

impl LanguageTokens for crate::lang::Lean {
	const NAME: &'static str = "lean";
}

impl LanguageTokens for JavaScript {
	const NAME: &'static str = "ts";
}

pub fn output_root<C: Codec<R>, R: Repr>() -> (&'static str, &'static str, &'static str) {
	(R::Lang::NAME, R::NAME, C::NAME)
}

pub fn repr_name<R: Repr>() -> String {
	format!("{}::{}", R::Lang::NAME, R::NAME)
}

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
		bail!("{:?} declares no type apart from its functions", ctx.as_ref().id)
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

pub const VALUE: &str = "Value";

pub fn specialization_use<'n>(native: &'n mir::NativeType, name: &str) -> Option<&'n mir::Type> {
	native
		.specialization
		.iter()
		.find(|(n, _)| n.as_str() == name)
		.map(|(_, t)| t)
}

pub fn visit_specialization(
	native: &mir::NativeType,
	name: &str,
	embed: Embed,
	v: &mut dyn SlotVisitor,
) {
	if let Some((n, t)) = native
		.specialization
		.iter()
		.find(|(n, _)| n.as_str() == name)
	{
		v.slot(n, t.target, embed);
	}
}

pub fn visit_fields(native: &mir::NativeType, embed: Embed, v: &mut dyn SlotVisitor) {
	for (n, t) in &native.fields {
		v.slot(n, t.target, embed);
	}
}

pub fn vec_of_value(native: &mir::NativeType, names: &dyn Names<Rust>) -> Option<rust::Tokens> {
	let value = specialization_use(native, VALUE)?.target;
	Some(quote!(Vec<$(names.ty(value))>))
}

pub fn byte_scalar(types: &mir::TypeMap, value: TypeId) -> Option<&'static str> {
	match crate::generator::common::scalar_of(types, value) {
		Some(Scalar::U8) => Some("u8"),
		Some(Scalar::I8) => Some("i8"),
		_ => None,
	}
}

pub fn view_vec(ctx: &RustCx, value: TypeId) -> rust::Tokens {
	let body = layout::chain(
		quote!(_0),
		vec![
			quote!(.iter()),
			quote!(.map(|e| $(ctx.core.names.view_fn(value))(e))),
			quote!(.collect()),
		],
		quote!(),
	);
	quote! {
		pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
			$body
		}
	}
}

pub fn into_view_vec(ctx: &RustCx, value: TypeId) -> rust::Tokens {
	ctx.into_view_fn(layout::chain(
		quote!(_0),
		vec![
			quote!(.iter_mut()),
			quote!(.map(|e| $(ctx.core.names.into_view_fn(value))(e))),
			quote!(.collect()),
		],
		quote!(),
	))
}

pub struct CheckCx<'a, L: Lang> {
	pub requirement: &'a dyn Fn(TypeId, Option<&str>, Direction) -> Option<String>,
	pub label: &'a str,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a dyn Names<L>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
	pub repr: &'a str,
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

#[derive(Default)]
pub struct Facets {
	transparent: std::collections::HashSet<String>,
	never: std::collections::HashSet<String>,
	models: HashMap<String, Box<dyn model::Model>>,
	repr_codecs: std::collections::BTreeSet<(String, &'static str)>,
	crossings: HashMap<String, &'static str>,
	asthir: HashMap<String, Box<dyn AstHir>>,
	layout: HashMap<String, Box<dyn NativeLayout>>,
	codegens: HashMap<(std::any::TypeId, String), Box<dyn Any>>,
	functions: HashMap<(std::any::TypeId, String), Box<dyn Any>>,
	requirements: HashMap<(std::any::TypeId, String, Direction, String), Box<dyn Any>>,
	value: HashMap<String, Box<dyn ValueModel>>,
	encoders: HashMap<String, Vec<(&'static str, Box<dyn Any>)>>,
}

fn insert<T: ?Sized>(map: &mut HashMap<String, Box<T>>, facet: &str, name: &str, item: Box<T>) {
	assert!(
		map.insert(name.to_owned(), item).is_none(),
		"{facet} {name:?} is registered twice"
	);
}

impl Facets {
	pub fn register_encoder<E: ?Sized + 'static>(
		&mut self,
		name: &str,
		codec: &'static str,
		encoder: Box<E>,
	) {
		let list = self.encoders.entry(name.to_owned()).or_default();
		assert!(
			list.iter().all(|(c, _)| *c != codec),
			"encoder {name:?} is registered twice for {codec}"
		);
		list.push((codec, Box::new(encoder)));
	}
	pub fn encoder<E: ?Sized + 'static>(&self, name: &str) -> Option<&E> {
		self.encoders
			.get(name)?
			.iter()
			.find_map(|(_, e)| e.downcast_ref::<Box<E>>())
			.map(|b| b.as_ref())
	}
	pub fn encoder_codecs(&self, name: &str) -> impl Iterator<Item = &'static str> + '_ {
		self.encoders
			.get(name)
			.into_iter()
			.flatten()
			.map(|(codec, _)| *codec)
	}
	pub fn has_encoder(&self, name: &str) -> bool {
		self.encoders.contains_key(name)
	}
	pub fn register_model(&mut self, name: &str, model: impl model::Model + 'static) {
		insert(&mut self.models, "model", name, Box::new(model));
	}
	pub fn model(&self, name: &str) -> Option<&dyn model::Model> {
		self.models.get(name).map(|b| b.as_ref())
	}
	pub fn set_never(&mut self, name: &str) {
		self.never.insert(name.to_owned());
	}
	pub fn is_never(&self, name: &str) -> bool {
		self.never.contains(name)
	}
	pub fn set_transparent(&mut self, name: &str) {
		self.transparent.insert(name.to_owned());
	}
	pub fn is_transparent(&self, name: &str) -> bool {
		self.transparent.contains(name)
	}
	pub fn set_crossing(&mut self, name: &str, inner: &'static str) {
		self.crossings.insert(name.to_owned(), inner);
	}
	pub fn crossing(&self, name: &str) -> Option<&'static str> {
		self.crossings.get(name).copied()
	}
	pub fn register_value(&mut self, name: &str, model: impl ValueModel + 'static) {
		insert(&mut self.value, "value model", name, Box::new(model));
	}
	pub fn value_model(&self, name: &str) -> Option<&dyn ValueModel> {
		self.value.get(name).map(|b| b.as_ref())
	}
	pub fn register_asthir(&mut self, name: &str, specializer: impl AstHir + 'static) {
		insert(&mut self.asthir, "specializer", name, Box::new(specializer));
	}
	pub fn asthir(&self, name: &str) -> Option<&dyn AstHir> {
		self.asthir.get(name).map(|b| b.as_ref())
	}
	pub fn register_layout(&mut self, name: &str, layout: impl NativeLayout + 'static) {
		insert(&mut self.layout, "layout", name, Box::new(layout));
	}
	pub fn layout(&self, name: &str) -> Option<&dyn NativeLayout> {
		self.layout.get(name).map(|b| b.as_ref())
	}
	pub fn register_codegen<R: Repr>(
		&mut self,
		name: &str,
		codegen: impl StructCodegen<R::Lang, R> + 'static,
	) {
		let codegen: Box<dyn StructCodegen<R::Lang, R>> = Box::new(codegen);
		let key = (std::any::TypeId::of::<R>(), name.to_owned());
		assert!(
			self.codegens.insert(key, Box::new(codegen)).is_none(),
			"codegen {name:?} is registered twice for {}",
			R::NAME
		);
	}
	pub fn codegen<R: Repr>(&self, name: &str) -> Option<&dyn StructCodegen<R::Lang, R>> {
		self.codegens
			.get(&(std::any::TypeId::of::<R>(), name.to_owned()))?
			.downcast_ref::<Box<dyn StructCodegen<R::Lang, R>>>()
			.map(|b| b.as_ref())
	}
	pub fn register_functions<C: Codec<R>, R: Repr>(
		&mut self,
		name: &str,
		functions: impl FunctionCodegen<R::Lang, C, R> + 'static,
	) {
		let list = self
			.functions
			.entry((std::any::TypeId::of::<R>(), name.to_owned()))
			.or_insert_with(|| Box::new(CodecList::<R>::new()))
			.downcast_mut::<CodecList<R>>()
			.expect("the list is keyed by its repr");
		assert!(
			list.iter().all(|(codec, _)| *codec != C::NAME),
			"functions of {name:?} are registered twice for {}",
			C::NAME
		);
		self.repr_codecs.insert((repr_name::<R>(), C::NAME));
		list.push((
			C::NAME,
			Box::new(OfCodec(functions, std::marker::PhantomData::<(C, R)>)),
		));
	}
	pub fn register_requirement<C: Codec<R>, R: Repr>(
		&mut self,
		name: &str,
		direction: Direction,
		bound: impl Fn(&dyn Names<R::Lang>) -> Tokens<R::Lang> + 'static,
	) {
		self.requirements
			.entry((
				std::any::TypeId::of::<R>(),
				C::NAME.to_owned(),
				direction,
				name.to_owned(),
			))
			.or_insert_with(|| Box::new(Vec::<Requirement<R::Lang>>::new()))
			.downcast_mut::<Vec<Requirement<R::Lang>>>()
			.expect("the list is keyed by its repr")
			.push(Box::new(bound));
	}
	pub fn requirements<R: Repr>(
		&self,
		name: &str,
		codec: &str,
		direction: Direction,
	) -> &[Requirement<R::Lang>] {
		self.requirements
			.get(&(
				std::any::TypeId::of::<R>(),
				codec.to_owned(),
				direction,
				name.to_owned(),
			))
			.and_then(|list| list.downcast_ref::<Vec<Requirement<R::Lang>>>())
			.map_or(&[], Vec::as_slice)
	}
	pub fn functions<R: Repr>(&self, name: &str) -> &[(&'static str, Box<dyn CodecFunctions<R>>)] {
		self.functions
			.get(&(std::any::TypeId::of::<R>(), name.to_owned()))
			.and_then(|list| list.downcast_ref::<CodecList<R>>())
			.map_or(&[], Vec::as_slice)
	}
	pub fn specializers(&self) -> BTreeSet<&str> {
		self.asthir
			.keys()
			.chain(self.layout.keys())
			.chain(self.codegens.keys().map(|(_, name)| name))
			.chain(self.value.keys())
			.map(String::as_str)
			.collect()
	}
}

/// A specializer library: facets that natives declared by its prelude (imported as
/// `specializer:<name>`) or naming it (`@specializer <name>::<specializer>`) use,
/// and the native type names its specializers look up.
#[derive(Default)]
pub struct Library {
	facets: Facets,
	prelude: Option<&'static str>,
	functions: BTreeMap<String, Box<dyn Function>>,
	wire: Option<Wire>,
}

impl Library {
	pub fn set_prelude(&mut self, prelude: &'static str) -> &mut Self {
		assert!(self.prelude.is_none(), "the library prelude is set twice");
		self.prelude = Some(prelude);
		self
	}
	pub fn set_wire(&mut self, wire: Wire) -> &mut Self {
		self.wire = Some(wire);
		self
	}
	pub fn register_function(
		&mut self,
		name: &str,
		function: impl Function + 'static,
	) -> &mut Self {
		assert!(
			self.functions
				.insert(name.to_owned(), Box::new(function))
				.is_none(),
			"function {name:?} is registered twice"
		);
		self
	}
}

impl std::ops::Deref for Library {
	type Target = Facets;
	fn deref(&self) -> &Facets {
		&self.facets
	}
}

impl std::ops::DerefMut for Library {
	fn deref_mut(&mut self) -> &mut Facets {
		&mut self.facets
	}
}

#[derive(Default)]
pub struct Registry {
	codecs: HashMap<String, Box<dyn Any>>,
	wire_codecs: Vec<(std::any::TypeId, Wire, &'static str)>,
	codec_wires: HashMap<&'static str, Wire>,
	rust_ios: HashMap<(String, Wire), RustIo>,
	ts_ios: HashMap<Wire, TsIo>,
	libraries: BTreeMap<String, Library>,
	parsers: HashMap<String, Box<dyn Parser>>,
	definitions: HashMap<String, Box<dyn Definition>>,
}

impl Registry {
	fn register_wire_codec<C: Codec<R> + WireCodec, R: Repr>(&mut self) {
		let entry = (
			std::any::TypeId::of::<R>(),
			C::WIRE,
			<C as WireCodec>::NAME,
		);
		if !self.wire_codecs.contains(&entry) {
			self.wire_codecs.push(entry);
		}
	}
	pub fn register_rust_wire_codec<C: RustWireCodec<R>, R: RustRepr>(&mut self) {
		self.register_wire_codec::<C, R>();
		self.rust_ios.insert((repr_name::<R>(), C::WIRE), C::IO);
	}
	pub fn register_ts_wire_codec<C: TsWireCodec>(&mut self) {
		self.register_wire_codec::<C, TsDefault>();
		self.ts_ios.insert(C::WIRE, C::IO);
	}
	pub fn rust_io(&self, repr: &str, wire: Wire) -> Option<RustIo> {
		self.rust_ios.get(&(repr.to_owned(), wire)).copied()
	}
	pub fn ts_io(&self, wire: Wire) -> Option<TsIo> {
		self.ts_ios.get(&wire).copied()
	}
	pub fn wire_codecs<R: Repr>(&self, wire: Wire) -> Vec<&'static str> {
		self.wire_codecs
			.iter()
			.filter(|(r, w, _)| *r == std::any::TypeId::of::<R>() && *w == wire)
			.map(|(_, _, c)| *c)
			.collect()
	}
	pub fn repr_codecs(&self, repr: &str) -> Vec<&'static str> {
		let mut out: Vec<&'static str> = self
			.libraries
			.values()
			.flat_map(|l| l.facets.repr_codecs.iter())
			.filter(|(r, _)| *r == repr)
			.map(|(_, c)| *c)
			.collect();
		out.sort_unstable();
		out.dedup();
		out
	}
	pub fn knows_codec(&self, codec: &str) -> bool {
		self.codecs.contains_key(codec) || self.wire_codecs.iter().any(|(_, _, c)| *c == codec)
	}
	pub fn all_wire_codecs<R: Repr>(&self) -> Vec<&'static str> {
		self.wire_codecs
			.iter()
			.filter(|(r, _, _)| *r == std::any::TypeId::of::<R>())
			.map(|(_, _, c)| *c)
			.collect()
	}
	pub fn register_codec_roots<T: 'static>(&mut self, name: &str, roots: T) {
		insert::<dyn Any>(&mut self.codecs, "codec", name, Box::new(roots));
	}
	pub fn codec_roots<T: 'static>(&self, name: &str) -> Option<&T> {
		self.codecs.get(name)?.downcast_ref()
	}
	pub fn library(&mut self, name: &str) -> &mut Library {
		self.libraries.entry(name.to_owned()).or_default()
	}
	pub fn libraries(&self) -> impl Iterator<Item = &str> {
		self.libraries.keys().map(String::as_str)
	}
	pub fn prelude(&self, library: &str) -> Option<&'static str> {
		self.libraries.get(library)?.prelude
	}
	fn facets(&self, library: Option<&str>) -> Option<&Facets> {
		self.libraries.get(library?).map(|l| &l.facets)
	}
	pub fn has_specializer_in(&self, library: &str, name: &str) -> bool {
		self.facets(Some(library))
			.is_some_and(|f| f.specializers().contains(name) || f.has_encoder(name))
	}
	pub fn is_never(&self, types: &mir::TypeMap, id: TypeId) -> bool {
		match &types[id].kind {
			mir::TypeKind::Native(native) => native.specializer.as_ref().is_some_and(|(name, _)| {
				self.facets(library(native))
					.is_some_and(|f| f.is_never(name.as_str()))
			}),
			mir::TypeKind::Alias(_) => false,
		}
	}
	pub fn asthir_in(&self, library: Option<&str>, name: &str) -> Option<&dyn AstHir> {
		self.facets(library)?.asthir(name)
	}
	pub fn layout_in(&self, library: Option<&str>, name: &str) -> Option<&dyn NativeLayout> {
		self.facets(library)?.layout(name)
	}
	pub fn encoder_in<E: ?Sized + 'static>(&self, library: Option<&str>, name: &str) -> Option<&E> {
		self.facets(library)?.encoder::<E>(name)
	}
	pub fn has_encoder_in(&self, library: Option<&str>, name: &str) -> bool {
		self.facets(library).is_some_and(|f| f.has_encoder(name))
	}
	pub fn function(&self, library: Option<&str>, name: &str) -> Option<&dyn Function> {
		match library {
			None => (name == expr::CONCAT).then_some(&expr::Concat as &dyn Function),
			Some(library) => self
				.libraries
				.get(library)?
				.functions
				.get(name)
				.map(|b| b.as_ref()),
		}
	}
	pub fn wire_library(&self, wire: Wire) -> Option<&str> {
		self.libraries
			.iter()
			.find(|(_, l)| l.wire == Some(wire))
			.map(|(n, _)| n.as_str())
	}
	pub fn functions_in(&self, library: &str) -> impl Iterator<Item = &str> {
		self.libraries
			.get(library)
			.into_iter()
			.flat_map(|l| l.functions.keys().map(String::as_str))
	}
	pub fn register_parser(&mut self, name: &str, parser: impl Parser + 'static) {
		insert(&mut self.parsers, "parser", name, Box::new(parser));
	}
	pub fn parser(&self, name: &str) -> Option<&dyn Parser> {
		self.parsers.get(name).map(|b| b.as_ref())
	}
	pub fn parser_names(&self) -> impl Iterator<Item = &str> {
		self.parsers.keys().map(String::as_str)
	}
	pub fn register_definition(&mut self, name: &str, definition: impl Definition + 'static) {
		assert!(
			!BUILTIN_STATEMENTS.contains(&name),
			"definition {name:?} would shadow a builtin statement"
		);
		insert(
			&mut self.definitions,
			"definition",
			name,
			Box::new(definition),
		);
	}
	/// replaces a definition another library registered, to add to what it does
	pub fn override_definition(&mut self, name: &str, definition: impl Definition + 'static) {
		assert!(
			self.definitions.insert(name.to_owned(), Box::new(definition)).is_some(),
			"definition {name:?} is not registered"
		);
	}
	pub fn definition(&self, name: &str) -> Option<&dyn Definition> {
		self.definitions.get(name).map(|b| b.as_ref())
	}
	pub fn definition_names(&self) -> impl Iterator<Item = &str> {
		self.definitions.keys().map(String::as_str)
	}
	pub fn layout_of(&self, native: &mir::NativeType) -> Option<&dyn NativeLayout> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.layout(name.as_str())
	}
	pub fn codegen_as<R: Repr>(
		&self,
		native: &mir::NativeType,
	) -> Option<&dyn StructCodegen<R::Lang, R>> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.codegen::<R>(name.as_str())
	}
	pub fn any_functions(&self, native: &mir::NativeType) -> bool {
		let Some((name, _)) = native.specializer.as_ref() else {
			return false;
		};
		self.facets(library(native))
			.is_some_and(|f| f.functions.keys().any(|(_, n)| n == name.as_str()))
	}
	pub fn functions_as<R: Repr>(
		&self,
		native: &mir::NativeType,
	) -> &[(&'static str, Box<dyn CodecFunctions<R>>)] {
		let Some((name, _)) = native.specializer.as_ref() else {
			return &[];
		};
		self.facets(library(native))
			.map_or(&[], |f| f.functions::<R>(name.as_str()))
	}
	pub fn requirements_as<R: Repr>(
		&self,
		native: &mir::NativeType,
		codec: &str,
		direction: Direction,
	) -> &[Requirement<R::Lang>] {
		let Some((name, _)) = native.specializer.as_ref() else {
			return &[];
		};
		self.facets(library(native))
			.map_or(&[], |f| f.requirements::<R>(name.as_str(), codec, direction))
	}
	pub fn value_model_of(&self, native: &mir::NativeType) -> Option<&dyn ValueModel> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.value_model(name.as_str())
	}
	pub fn encoder_of<E: ?Sized + 'static>(
		&self,
		native: &mir::NativeType,
		name: &str,
	) -> Option<&E> {
		self.encoder_in::<E>(library(native), name)
	}
	pub fn encoder_codecs_of(
		&self,
		native: &mir::NativeType,
		name: &str,
	) -> Vec<&'static str> {
		self.facets(library(native))
			.map(|f| f.encoder_codecs(name).collect())
			.unwrap_or_default()
	}
	pub fn has_encoder_of(&self, native: &mir::NativeType, name: &str) -> bool {
		self.has_encoder_in(library(native), name)
	}
	pub fn model_of(&self, native: &mir::NativeType) -> Option<&dyn model::Model> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.model(name.as_str())
	}
	pub fn is_transparent_of(&self, native: &mir::NativeType, name: &str) -> bool {
		self.facets(library(native))
			.is_some_and(|f| f.is_transparent(name))
	}
	pub fn crossing_codec_of(&self, native: &mir::NativeType, name: &str) -> Option<&'static str> {
		self.facets(library(native))?.crossing(name)
	}
	pub fn crossing_of(&self, native: &mir::NativeType, name: &str) -> Option<Wire> {
		Some(self.codec_wire(self.crossing_codec_of(native, name)?))
	}
	pub fn crossing_between(&self, outer: Wire, inner: Wire) -> Option<&str> {
		self.libraries.values().find_map(|l| {
			l.facets.crossings.iter().find_map(|(name, codec)| {
				let own = l.facets.encoder_codecs(name).next()?;
				(self.codec_wire(own) == outer && self.codec_wire(codec) == inner)
					.then_some(name.as_str())
			})
		})
	}
	pub fn register_codec_wire<C: WireCodec>(&mut self) {
		self.codec_wires.insert(C::NAME, C::WIRE);
	}
	pub fn codec_wire(&self, codec: &str) -> Wire {
		*self
			.codec_wires
			.get(codec)
			.unwrap_or_else(|| panic!("codec {codec:?} has no registered wire"))
	}
	pub fn all_specializers(&self) -> Vec<(&str, &str)> {
		self.libraries
			.iter()
			.flat_map(|(l, lib)| lib.specializers().into_iter().map(move |n| (l.as_str(), n)))
			.collect()
	}
}

fn library(native: &mir::NativeType) -> Option<&str> {
	native.library.as_ref().map(Ident::as_str)
}

/// A def param type for generated Args structs: uninferred (const-only usage) params
/// fall back to a plain integer.
pub fn param_ty(ctx: &RustCx, id: TypeId) -> rust::Tokens {
	if id.is_valid() {
		quote!($(ctx.core.names.ty(id)))
	} else {
		quote!(usize)
	}
}

pub fn list_value(
	cx: &Elaborator,
	id: TypeId,
	native: &mir::NativeType,
	value: &mir::Expr,
) -> Result<mir::Construction> {
	let mir::Expr::List(items) = value else {
		bail!("{} is written as a list `[...]`", cx.name(id));
	};
	let elem = specialization_use(native, VALUE)
		.ok_or_else(|| anyhow!("list without a value type"))?
		.target;
	let items = items
		.iter()
		.enumerate()
		.map(|(i, e)| {
			cx.coerce(e.clone(), elem)
				.with_context(|| format!("item {i}"))
		})
		.collect::<Result<_>>()?;
	Ok(mir::Construction::List(items))
}

pub fn list_items<L: Lang>(cx: &LowerCx<L>, c: &mir::Construction) -> Result<Vec<Tokens<L>>> {
	let mir::Construction::List(items) = c else {
		bail!("list is constructed from items, got {c:?}");
	};
	items.iter().map(|e| (cx.lower)(e)).collect()
}

pub fn construct_vec(cx: &LowerCx<Rust>, c: &mir::Construction) -> Result<rust::Tokens> {
	Ok(layout::array("vec![", list_items(cx, c)?))
}
