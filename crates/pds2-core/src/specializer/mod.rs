use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::lang::JavaScript;
use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

pub mod check;
pub mod eval;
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
	fn boxed(&self, owner: TypeId, slot: &Ident) -> bool;
	fn slot_ty(&self, owner: TypeId, slot: &Ident, target: TypeId) -> Tokens<L>;
	fn slot_new(&self, owner: TypeId, slot: &Ident, value: Tokens<L>) -> Tokens<L>;
	fn scalar(&self, id: TypeId) -> Option<Scalar>;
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

/// Everything a native codegen needs to emit the module contents for one concrete
/// (monomorphized) native instance.
pub struct NativeCodegenCtx<'a, L: Lang> {
	pub id: TypeId,
	/// the selected def_native overload
	pub variant: &'a Ident,
	pub native: &'a mir::NativeType,
	/// value params of the def (`argument(size)` + closure-converted captures), with
	/// resolved types
	pub params: &'a [(Ident, TypeId)],
	pub names: &'a dyn Names<L>,
	/// resolve a top-level type by name (e.g. `u8` for raw byte IO)
	/// the `pub struct Args<'a> { ... }` declaration for this def's params (empty
	/// tokens when there are none)
	pub args_struct: &'a dyn Fn() -> Tokens<L>,
	pub args_param: &'a dyn Fn() -> Tokens<L>,
	pub pass_args: &'a dyn Fn(&mir::Type) -> Tokens<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub exprs: &'a [mir::Expr],
	pub cast_to: &'a [TypeId],
	pub virtual_used: &'a dyn Fn(&str) -> bool,
	pub read: &'a dyn Fn(&mir::Expr, bool) -> Tokens<L>,
	pub operand: &'a dyn Fn(&mir::Expr, bool) -> Tokens<L>,
	pub lower: &'a dyn Fn(&mir::Expr, bool) -> Result<Tokens<L>>,
	pub match_branch: &'a dyn Fn(Tokens<L>, &mir::Pattern, Tokens<L>) -> Result<Tokens<L>>,
	pub match_test: &'a dyn Fn(Tokens<L>, &mir::Pattern) -> Result<Tokens<L>>,
	pub view: bool,
	pub take: bool,
	pub type_name: Option<&'a str>,
	pub declared: &'a Cell<bool>,
	pub move_only: bool,
	/// the wire this native reads and writes, see [`Domain`]
	pub wire: Wire,
}

pub struct LowerCx<'a, L: Lang> {
	pub names: &'a dyn Names<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
}

impl<L: Lang> NativeCodegenCtx<'_, L> {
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
	/// the declared type of a virtual field, if the variant declares it
	pub fn virtual_field(&self, name: &str) -> Option<TypeId> {
		self.native
			.virtual_fields
			.iter()
			.find(|(n, _)| n.as_str() == name)
			.map(|(_, t)| t.target)
	}
}

impl<L: Layout> NativeCodegenCtx<'_, L> {
	/// a full `deserialize(input, args...)` call expression for a type-use,
	/// threading the use's bound arguments (assumes `input`/`args` in scope)
	pub fn deserialize_call(&self, u: &mir::Type) -> Tokens<L> {
		self.deserialize_from(u, quote!(input))
	}
	pub fn deserialize_at(&self, u: &mir::Type, used: usize) -> Tokens<L> {
		let pass = (self.pass_args)(u);
		let args = std::iter::once(quote!(input))
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call_at(self.names.deserialize(u.target), args, used)
	}
	pub fn deserialize_from(&self, u: &mir::Type, input: Tokens<L>) -> Tokens<L> {
		let pass = (self.pass_args)(u);
		let args = std::iter::once(input)
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call(self.names.deserialize(u.target), args)
	}
	pub fn de_params(&self, input: Tokens<L>) -> Tokens<L> {
		let args = (self.args_param)();
		quote!(($input$(if !args.is_empty() => , $args)))
	}
}

impl NativeCodegenCtx<'_, Rust> {
	pub fn lt(&self) -> rust::Tokens {
		if self.view { quote!(<'i>) } else { quote!() }
	}
	pub fn this(&self) -> rust::Tokens {
		quote!(Ty$(self.lt()))
	}
	pub fn nominal(&self) -> rust::Tokens {
		match self.type_name {
			Some(name) => {
				self.declared.set(true);
				quote!($name$(self.lt()))
			}
			None => self.this(),
		}
	}
	pub fn io(&self) -> (rust::Import, rust::Import, rust::Import) {
		io(self.wire)
	}
	pub fn input(&self) -> rust::Tokens {
		quote!($(self.io().0)$(self.lt()))
	}
	pub fn derive(&self) -> rust::Tokens {
		let extra = self
			.types
			.0
			.get(&self.id)
			.map(|d| d.derives.as_slice())
			.unwrap_or_default();
		if self.move_only {
			return quote!(#[derive(Debug$(for d in extra => , $(d.as_str())))]);
		}
		quote!(#[derive(Debug, Clone, PartialEq$(for d in extra => , $(d.as_str())))])
	}
	pub fn owned_this(&self) -> rust::Tokens {
		self.names.owned(self.id)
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
pub trait LanguageTokens: Lang + Sized {
	fn language() -> GeneratorKind;
	fn storage(reg: &Facets) -> &HashMap<String, Box<dyn NativeCodegen<Self>>>;
	fn storage_mut(reg: &mut Facets) -> &mut HashMap<String, Box<dyn NativeCodegen<Self>>>;
}

impl LanguageTokens for Rust {
	fn language() -> GeneratorKind {
		GeneratorKind::Rust
	}
	fn storage(reg: &Facets) -> &HashMap<String, Box<dyn NativeCodegen<Self>>> {
		&reg.codegen_rust
	}
	fn storage_mut(reg: &mut Facets) -> &mut HashMap<String, Box<dyn NativeCodegen<Self>>> {
		&mut reg.codegen_rust
	}
}

impl LanguageTokens for JavaScript {
	fn language() -> GeneratorKind {
		GeneratorKind::Typescript
	}
	fn storage(reg: &Facets) -> &HashMap<String, Box<dyn NativeCodegen<Self>>> {
		&reg.codegen_ts
	}
	fn storage_mut(reg: &mut Facets) -> &mut HashMap<String, Box<dyn NativeCodegen<Self>>> {
		&mut reg.codegen_ts
	}
}

/// Object-safe per language: registered per specializer, produces the module
/// contents for a concrete native instance in the generator's language.
pub trait NativeCodegen<L: Lang> {
	fn generate(&self, ctx: &NativeCodegenCtx<L>) -> Result<Tokens<L>>;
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
	fn into_view(&self, _ctx: &NativeCodegenCtx<L>) -> Result<Option<Tokens<L>>> {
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

pub fn view_vec(ctx: &NativeCodegenCtx<Rust>, value: TypeId) -> rust::Tokens {
	let body = layout::chain(
		quote!(_0),
		vec![
			quote!(.iter()),
			quote!(.map(|e| $(ctx.names.view_fn(value))(e))),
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

pub fn into_view_vec(ctx: &NativeCodegenCtx<Rust>, value: TypeId) -> rust::Tokens {
	ctx.into_view_fn(layout::chain(
		quote!(_0),
		vec![
			quote!(.iter_mut()),
			quote!(.map(|e| $(ctx.names.into_view_fn(value))(e))),
			quote!(.collect()),
		],
		quote!(),
	))
}

pub struct CheckCx<'a, L: Lang> {
	pub label: &'a str,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a dyn Names<L>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Wire {
	Bytes,
	Bits,
}

/// How a native's encoding relates to the wire: it reads and writes `Wire`
/// itself, takes the wire of its `Value`, or holds a `Value` of the other wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Domain {
	On(Wire),
	Inherit,
	Cross { outer: Wire, inner: Wire },
}

#[derive(Default)]
pub struct Facets {
	domains: HashMap<String, Domain>,
	asthir: HashMap<String, Box<dyn AstHir>>,
	layout: HashMap<String, Box<dyn NativeLayout>>,
	codegen_rust: HashMap<String, Box<dyn NativeCodegen<Rust>>>,
	codegen_ts: HashMap<String, Box<dyn NativeCodegen<JavaScript>>>,
	value: HashMap<String, Box<dyn ValueModel>>,
	encoders: HashMap<String, Box<dyn Any>>,
}

fn insert<T: ?Sized>(map: &mut HashMap<String, Box<T>>, facet: &str, name: &str, item: Box<T>) {
	assert!(
		map.insert(name.to_owned(), item).is_none(),
		"{facet} {name:?} is registered twice"
	);
}

impl Facets {
	pub fn register_encoder<E: ?Sized + 'static>(&mut self, name: &str, encoder: Box<E>) {
		insert::<dyn Any>(&mut self.encoders, "encoder", name, Box::new(encoder));
	}
	pub fn encoder<E: ?Sized + 'static>(&self, name: &str) -> Option<&E> {
		self.encoders
			.get(name)?
			.downcast_ref::<Box<E>>()
			.map(|b| b.as_ref())
	}
	pub fn has_encoder(&self, name: &str) -> bool {
		self.encoders.contains_key(name)
	}
	pub fn set_domain(&mut self, name: &str, domain: Domain) {
		self.domains.insert(name.to_owned(), domain);
	}
	pub fn domain(&self, name: &str) -> Option<Domain> {
		self.domains.get(name).copied()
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
	pub fn register_codegen<T: LanguageTokens>(
		&mut self,
		name: &str,
		codegen: impl NativeCodegen<T> + 'static,
	) {
		insert(T::storage_mut(self), "codegen", name, Box::new(codegen));
	}
	pub fn codegen<T: LanguageTokens>(&self, name: &str) -> Option<&dyn NativeCodegen<T>> {
		T::storage(self).get(name).map(|b| b.as_ref())
	}
	pub fn specializers(&self) -> BTreeSet<&str> {
		self.asthir
			.keys()
			.chain(self.layout.keys())
			.chain(self.codegen_rust.keys())
			.chain(self.codegen_ts.keys())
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
	codec: Option<Wire>,
}

impl Library {
	pub fn set_prelude(&mut self, prelude: &'static str) -> &mut Self {
		assert!(self.prelude.is_none(), "the library prelude is set twice");
		self.prelude = Some(prelude);
		self
	}
	pub fn set_codec(&mut self, wire: Wire) -> &mut Self {
		self.codec = Some(wire);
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
	libraries: BTreeMap<String, Library>,
	parsers: HashMap<String, Box<dyn Parser>>,
	definitions: HashMap<String, Box<dyn Definition>>,
}

impl Registry {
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
	pub fn codec(&self, wire: Wire) -> Option<&str> {
		self.libraries
			.iter()
			.find(|(_, l)| l.codec == Some(wire))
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
	pub fn codegen_of<T: LanguageTokens>(
		&self,
		native: &mir::NativeType,
	) -> Option<&dyn NativeCodegen<T>> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.codegen::<T>(name.as_str())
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
	pub fn has_encoder_of(&self, native: &mir::NativeType, name: &str) -> bool {
		self.has_encoder_in(library(native), name)
	}
	pub fn domain_of(&self, native: &mir::NativeType, name: &str) -> Option<Domain> {
		self.facets(library(native))?.domain(name)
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
pub fn param_ty(ctx: &NativeCodegenCtx<Rust>, id: TypeId) -> rust::Tokens {
	if id.is_valid() {
		quote!($(ctx.names.ty(id)))
	} else {
		quote!(usize)
	}
}

pub fn io(wire: Wire) -> (rust::Import, rust::Import, rust::Import) {
	let module = match wire {
		Wire::Bytes => "crate::pds",
		Wire::Bits => "crate::pds::bits",
	};
	(
		rust::import(module, "Input"),
		rust::import(module, "Output"),
		rust::import("crate::pds", "Result"),
	)
}

/// the `crate::pds` IO types every generated module uses
pub fn pds_io() -> (rust::Import, rust::Import, rust::Import) {
	(
		rust::import("crate::pds", "Input"),
		rust::import("crate::pds", "Output"),
		rust::import("crate::pds", "Result"),
	)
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
