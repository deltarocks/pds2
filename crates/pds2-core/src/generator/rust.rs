use genco::lang::rust::import;
use genco::prelude::*;
use genco::quote;
use heck::{ToSnakeCase as _, ToUpperCamelCase as _};
use rust::Tokens;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::{BinOp, FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Field, Type, TypeKind, TypeMap, Value};

use super::GeneratorOutput;
use super::boxing::{self, Boxed};
use super::common::{self, scalar_of};
use super::layout::{self, Layout as _, use_as};
use super::naming::{self, Case, Modules, Scope};
use super::recursion;
use super::requirements::{self, Bounds, Requirements};
use super::split::{Layout, Split};
use super::views;
use crate::specializer::expr::Elaborator;
use crate::specializer::{
	CheckCx, CodeCx, Direction, IoRequirements, LowerCx, Names, NativeCx, Registry, RustCx, RustDefault, RustRepr, RustShared, RustSignature, RustView, Scalar, StructCodegen, ViewPolicy, Wire, repr_name,
};
use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::Rust;

#[derive(Clone)]
enum Mode {
	Owned,
	View(Rc<views::ViewSet>),
	OwnedInView,
}

struct MemberNames {
	fields: Scope,
	variants: Scope,
	types: Scope,
	args: Scope,
}

fn member_names(
	types: &TypeMap,
	reg: &Registry,
	modules: &Modules,
) -> Result<BTreeMap<TypeId, MemberNames>> {
	let mut out = BTreeMap::new();
	for (id, def) in &types.0 {
		let members = match &def.kind {
			TypeKind::Native(n) => reg.layout_of(n).map(|l| l.members(n)).unwrap_or_default(),
			TypeKind::Alias(_) => Default::default(),
		};
		fn strs(v: &[Ident]) -> Vec<&str> {
			v.iter().map(Ident::as_str).collect()
		}
		let own = modules
			.path(*id)
			.last()
			.and_then(|m| m.ty.as_deref())
			.unwrap_or("Ty");
		let names = (|| -> Result<MemberNames> {
			Ok(MemberNames {
				fields: if def.mangle {
					Scope::mangled(Case::Snake, strs(&members.fields))
				} else {
					Scope::new(Case::Snake, strs(&members.fields), &[]).context("fields")?
				},
				variants: if def.mangle {
					Scope::mangled(Case::Pascal, strs(&members.variants))
				} else {
					Scope::new(Case::Pascal, strs(&members.variants), &[]).context("variants")?
				},
				types: Scope::new(Case::Pascal, strs(&members.types), &["Ty", "Args", own])
					.context("inner types")?,
				args: Scope::new(Case::Snake, def.params.iter().map(|(n, _)| n.as_str()), &[])
					.context("arguments")?,
			})
		})()
		.with_context(|| format!("naming members of {}", def.name.readable_name()))?;
		out.insert(*id, names);
	}
	Ok(out)
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Loc {
	krate: Option<usize>,
	path: Vec<String>,
}

impl Loc {
	fn view(mut self) -> Self {
		self.path.insert(0, "view".to_owned());
		self
	}
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Owned {
	Default,
	Shared,
}

impl Owned {
	fn name(self) -> String {
		match self {
			Self::Default => repr_name::<RustDefault>(),
			Self::Shared => repr_name::<RustShared>(),
		}
	}
}

#[derive(Clone)]
struct RustMeta<'a> {
	raw_names: Rc<BTreeMap<TypeId, String>>,
	modules: Rc<Modules>,
	members: Rc<BTreeMap<TypeId, MemberNames>>,
	here: Rc<Loc>,
	layout: Option<Rc<Layout>>,
	deps: Rc<RefCell<BTreeMap<usize, BTreeSet<usize>>>>,
	types: &'a TypeMap,
	reg: &'a Registry,
	boxed: Rc<Boxed>,
	guarded: Rc<BTreeSet<TypeId>>,
	move_only: Rc<BTreeSet<TypeId>>,
	inlining: Rc<RefCell<BTreeSet<TypeId>>>,
	mode: Mode,
	owned: Owned,
	codecs: Rc<common::Codecs>,
	view_codecs: Rc<common::Codecs>,
	requirements: Rc<Requirements<'a, Rust>>,
	view_requirements: Rc<Requirements<'a, Rust>>,
	codec: Option<Rc<str>>,
}

fn codec_item_name(codec: &str, item: &str) -> String {
	format!("{}{item}", codec.to_upper_camel_case())
}

/// the variant of a codec error holding the errors of the runtime code
const RUNTIME_ERROR: &str = "Error";

fn codec_error(codec: &str, thrown: &[(String, Tokens)], leaves: &[String]) -> Tokens {
	let error = &codec_item_name(codec, "Error");
	let result = &codec_item_name(codec, "Result");
	let runtime: &Tokens = &quote!(crate::pds::Error);
	let too_deep: &Tokens = &quote!(crate::pds::stack::TooDeep);
	let codec_error: &Tokens = &quote!(crate::pds::CodecError);
	let all: Vec<(String, Tokens)> = std::iter::once((RUNTIME_ERROR.to_owned(), runtime.clone()))
		.chain(thrown.iter().cloned())
		.collect();
	let all = &all;
	quote! {
		#[derive(Debug)]
		pub enum $error {
			$(for (v, ty) in all join ($['\r']) => $v($ty),)
		}

		$(for (v, ty) in all join ($['\n']) =>
			impl ::core::convert::From<$ty> for $error {
				fn from(e: $ty) -> Self {
					Self::$v(e)
				}
			}
		)

		$(for leaf in leaves join ($['\n']) =>
			impl ::core::convert::From<crate::pds::$leaf> for $error {
				fn from(e: crate::pds::$leaf) -> Self {
					Self::$RUNTIME_ERROR($runtime::from(e))
				}
			}
		)

		impl ::core::convert::From<$too_deep> for $error {
			fn from(_: $too_deep) -> Self {
				Self::$RUNTIME_ERROR($runtime::from(crate::pds::TooDeep {}))
			}
		}

		impl ::core::fmt::Display for $error {
			fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
				match self {
					$(for (v, _) in all join ($['\r']) => Self::$v(e) => ::core::fmt::Display::fmt(e, f),)
				}
			}
		}

		impl ::core::error::Error for $error {}

		impl $codec_error for $error {
			fn is_not_enough_data(&self) -> bool {
				matches!(self, Self::$RUNTIME_ERROR(e) if $codec_error::is_not_enough_data(e))
			}
		}

		pub type $result<T, E = $error> = ::core::result::Result<T, E>;
	}
}

fn codec_error_crossing(outer: &str, inner: &str, thrown: &[(String, Tokens)]) -> Tokens {
	let outer = &codec_item_name(outer, "Error");
	let inner = &codec_item_name(inner, "Error");
	quote! {
		impl ::core::convert::From<$inner> for $outer {
			fn from(e: $inner) -> Self {
				match e {
					$inner::$RUNTIME_ERROR(e) => Self::$RUNTIME_ERROR(e),
					$(for (v, _) in thrown join ($['\r']) => $inner::$v(e) => Self::$v(e),)
				}
			}
		}
	}
}

fn declared_bound(bound: &str) -> Tokens {
	quote!($bound)
}

fn move_only(types: &TypeMap, reg: &Registry, owned: Owned) -> Result<BTreeSet<TypeId>> {
	let mut set: BTreeSet<TypeId> = types
		.0
		.iter()
		.filter(|(_, def)| match &def.kind {
			TypeKind::Native(n) => {
				Represented::of(reg, n, false, owned).is_some_and(|c| !c.value_traits(n))
			}
			TypeKind::Alias(_) => false,
		})
		.map(|(id, _)| *id)
		.collect();
	if set.is_empty() {
		return Ok(set);
	}
	let children = types
		.0
		.keys()
		.map(|id| Ok((*id, views::children(types, reg, *id)?)))
		.collect::<Result<BTreeMap<_, _>>>()?;
	loop {
		let before = set.len();
		for (id, kids) in &children {
			if kids.iter().any(|k| set.contains(k)) {
				set.insert(*id);
			}
		}
		if set.len() == before {
			return Ok(set);
		}
	}
}

impl<'a> RustMeta<'a> {
	fn new(source: &'a TypeMap, reg: &'a Registry, split: Option<&Split>) -> Result<Self> {
		let mut raw_names = BTreeMap::new();
		for (id, ty) in source.0.iter() {
			raw_names.insert(*id, ty.name.readable_name());
		}
		let modules = naming::rust_modules(source)?;
		let layout = split
			.map(|split| Layout::new(source, reg, &modules, split))
			.transpose()?;
		let (default, shared) = (Owned::Default.name(), Owned::Shared.name());
		let declared = |name: &str| source.2.get(&Ident::new(name));
		let owned = match (declared(&default), declared(&shared)) {
			(Some(a), Some(b)) if a == b => {
				bail!("{default} and {shared} are both output to {a:?}")
			}
			(Some(_), Some(_)) => {
				bail!("one of {default} and {shared} is generated at a time for now")
			}
			(None, Some(_)) => Owned::Shared,
			(Some(_), None) => Owned::Default,
			(None, None) => {
				let uses = |name: &str| {
					source
						.0
						.values()
						.any(|def| def.reprs.contains_key(&Ident::new(name)))
				};
				match (uses(&default), uses(&shared)) {
					(true, true) => bail!(
						"some types are {default} and some {shared}, declare which one is output"
					),
					(false, true) => Owned::Shared,
					_ => Owned::Default,
				}
			}
		};
		let codecs = match owned {
			Owned::Default => common::codecs::<RustDefault>(source, reg)?,
			Owned::Shared => common::codecs::<RustShared>(source, reg)?,
		};
		let view_codecs = common::codecs::<RustView>(source, reg)?;
		let requirements = match owned {
			Owned::Default => requirements::analyze::<RustDefault>(source, reg, &codecs)?,
			Owned::Shared => requirements::analyze::<RustShared>(source, reg, &codecs)?,
		};
		let view_requirements = requirements::analyze::<RustView>(source, reg, &view_codecs)?;
		let meta = Self {
			raw_names: Rc::new(raw_names),
			members: Rc::new(member_names(source, reg, &modules)?),
			modules: Rc::new(modules),
			here: Rc::default(),
			layout: layout.map(Rc::new),
			deps: Rc::default(),
			types: source,
			reg,
			boxed: Rc::new(boxing::analyze(source, reg)?),
			guarded: Rc::new(recursion::guarded(source, reg)?),
			move_only: Rc::new(move_only(source, reg, owned)?),
			inlining: Rc::default(),
			mode: Mode::Owned,
			owned,
			codecs: Rc::new(codecs),
			view_codecs: Rc::new(view_codecs),
			requirements: Rc::new(requirements),
			view_requirements: Rc::new(view_requirements),
			codec: None,
		};
		meta.carried(&meta.requirements, &owned.name())?;
		meta.carried(&meta.view_requirements, &repr_name::<RustView>())?;
		Ok(meta)
	}
	fn carried(&self, requirements: &Requirements<Rust>, repr: &str) -> Result<()> {
		let mut required: Vec<_> = requirements.required().collect();
		required.sort_by_key(|(_, _, direction)| *direction != Direction::Size);
		for (id, codec, direction) in required {
			let carries = self
				.reg
				.rust_io(repr, self.reg.codec_wire(codec))
				.is_some_and(|io| io.backing.is_some());
			if carries {
				continue;
			}
			let bounds = requirements.list(id, Some(codec), direction, self, &declared_bound);
			bail!(
				"{} requires `{}` of its {}, the {codec} functions of {repr} can't require it",
				self.types[id].name.readable_name(),
				bounds.iter().map(Rust::text).collect::<Vec<_>>().join(" + "),
				direction.subject()
			);
		}
		Ok(())
	}
	fn with_mode(&self, mode: Mode) -> Self {
		Self {
			mode,
			inlining: Rc::default(),
			..self.clone()
		}
	}
	fn at(&self, here: Loc) -> Self {
		Self {
			here: Rc::new(here),
			inlining: Rc::default(),
			..self.clone()
		}
	}
	fn located(&self, id: TypeId) -> (Option<usize>, &[naming::Module]) {
		let path = self.modules.path(id);
		match &self.layout {
			None => (None, path),
			Some(l) if l.strip.contains(&id) => (Some(l.of[&id]), &path[1..]),
			Some(l) => (Some(l.of[&id]), path),
		}
	}
	fn owned_module(&self, id: TypeId) -> Loc {
		let (krate, path) = self.located(id);
		Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		}
	}
	fn view_module(&self, id: TypeId) -> Loc {
		self.owned_module(id).view()
	}
	fn home(&self, id: TypeId) -> Loc {
		match self.mode {
			Mode::Owned => self.owned_module(id),
			_ => self.view_module(id),
		}
	}
	fn file(&self, id: TypeId, dir: &str) -> std::path::PathBuf {
		let (krate, path) = self.located(id);
		let stems: Vec<&str> = path.iter().map(|m| m.stem.as_str()).collect();
		self.dir_file(krate, &format!("{dir}{}.rs", stems.join("/")))
	}
	fn dir_file(&self, krate: Option<usize>, file: &str) -> std::path::PathBuf {
		match (krate, &self.layout) {
			(Some(k), Some(l)) => l.crates[k].file(file),
			_ => file.into(),
		}
	}
	fn rel(&self, to: &Loc) -> String {
		if self.here.krate == to.krate {
			let here: Vec<&str> = self.here.path.iter().map(String::as_str).collect();
			let to: Vec<&str> = to.path.iter().map(String::as_str).collect();
			return naming::rust_relative(&here, &to);
		}
		let layout = self
			.layout
			.as_ref()
			.expect("only split output spans crates");
		let target = to.krate.expect("split output places every type in a crate");
		let head: Vec<String> = match self.here.krate {
			Some(from) if layout.crates[from].module.is_none() => {
				self.deps
					.borrow_mut()
					.entry(from)
					.or_default()
					.insert(target);
				vec![format!("::{}", layout.crates[target].ident)]
			}
			_ => std::iter::once(format!("::{}", layout.umbrella))
				.chain(layout.crates[target].ns.clone())
				.collect(),
		};
		head.into_iter()
			.chain(to.path.iter().cloned())
			.collect::<Vec<_>>()
			.join("::")
	}
	fn path_to(&self, module: &Loc, item: &str) -> Tokens {
		quote!($(format!("{}::{item}", self.rel(module))))
	}
	fn members_of(&self, owner: TypeId) -> &MemberNames {
		let mut id = owner;
		while let TypeKind::Alias(t) = &self.types[id].kind {
			id = t.target;
		}
		&self.members[&id]
	}
	fn view(&self) -> Option<&views::ViewSet> {
		match &self.mode {
			Mode::View(v) => Some(v),
			_ => None,
		}
	}
	fn owned_meta(&self) -> Self {
		match self.mode {
			Mode::View(_) => self.with_mode(Mode::OwnedInView),
			_ => self.clone(),
		}
	}
	fn inline_ty(&self, type_id: TypeId) -> Option<Tokens> {
		if self.view().is_some() {
			return None;
		}
		let TypeKind::Native(native) = &self.types[type_id].kind else {
			return None;
		};
		let codegen = Represented::of(self.reg, native, false, self.owned)?;
		if !self.inlining.borrow_mut().insert(type_id) {
			return None;
		}
		let ty = codegen.inline_ty(type_id, native, self);
		self.inlining.borrow_mut().remove(&type_id);
		ty
	}
	fn wire(&self, type_id: TypeId) -> Wire {
		crate::mir::domain::wire(self.types, self.reg, type_id).unwrap_or(Wire::Bytes)
	}
	fn requirements(&self, type_id: TypeId) -> Bounds<Rust> {
		self.requirements_in(type_id, self.codec.as_deref())
	}
	fn requirements_in(&self, type_id: TypeId, codec: Option<&str>) -> Bounds<Rust> {
		if self.view().is_some() {
			return Bounds::default();
		}
		let codec = self.required_codec(type_id, codec);
		self.requirements
			.of(type_id, codec.map(Ident::as_str), self, &declared_bound)
	}
	fn required_codec(&self, type_id: TypeId, codec: Option<&str>) -> Option<&Ident> {
		self.codecs.get(&type_id).and_then(|set| {
			codec
				.and_then(|c| set.iter().find(|s| s.as_str() == c))
				.or(set.first())
		})
	}
	fn io(&self, type_id: TypeId) -> Result<RustSignature> {
		let (repr, wire) = (self.repr(), self.wire(type_id));
		let io = self
			.reg
			.rust_io(&repr, wire)
			.ok_or_else(|| anyhow!("{repr} has no {} wire", wire.name()))?;
		let bounds = self.requirements(type_id);
		Ok(io.signature(
			IoRequirements {
				input: &bounds.input,
				output: &bounds.output,
				size: &bounds.size,
			},
			self.codec_item("Result"),
		))
	}
	fn codec_item(&self, item: &str) -> Tokens {
		let Some(codec) = self.codec.as_deref() else {
			return quote!($(import("crate::pds", item)));
		};
		let root = Loc {
			krate: self.layout.as_ref().map(|_| super::split::ROOT),
			path: vec![],
		};
		quote!($(self.rel(&root))::$(codec_item_name(codec, item)))
	}
	fn name_str(&self, type_id: TypeId) -> String {
		assert!(type_id.is_valid());
		format!("pds_{}", self.raw_names[&type_id])
	}
	fn item_path(&self, type_id: TypeId, mut module: Loc, item: &str) -> Tokens {
		if item != "Ty" {
			return self.path_to(&module, item);
		}
		let ty = self.modules.path(type_id).last().and_then(|m| m.ty.clone());
		module.path.pop();
		module.path.push(ty.expect("a type module has a type name"));
		quote!($(self.rel(&module)))
	}
	fn imported(&self, type_id: TypeId, ty: impl AsRef<str>) -> Tokens {
		assert!(type_id.is_valid());
		let module = match &self.mode {
			Mode::View(v) if !v.same(type_id) || v.standalone.contains(&type_id) => {
				self.view_module(type_id)
			}
			_ => self.owned_module(type_id),
		};
		self.item_path(type_id, module, ty.as_ref())
	}
	fn owned_path(&self, type_id: TypeId, item: &str) -> Tokens {
		self.item_path(type_id, self.owned_module(type_id), item)
	}
	fn nominal_name(&self, type_id: TypeId) -> Option<&str> {
		let ty = self.modules.path(type_id).last()?.ty.as_deref()?;
		naming::nominal(ty).then_some(ty)
	}
	fn ty(&self, type_id: TypeId) -> Tokens {
		assert!(type_id.is_valid());
		if let Some(v) = self.view() {
			if v.same(type_id) {
				return self.imported(type_id, "Ty");
			}
			return quote!($(self.imported(type_id, "Ty"))<'i>);
		}
		match self.inline_ty(type_id) {
			Some(ty) => ty,
			None => self.imported(type_id, "Ty"),
		}
	}
	fn virt(&self, type_id: TypeId, field: Ident) -> Tokens {
		self.imported(type_id, format!("virtual_{}", field.as_str()))
	}
	fn args(&self, type_id: TypeId) -> Tokens {
		self.imported(type_id, "Args")
	}
	fn repr(&self) -> String {
		match self.mode {
			Mode::View(_) => repr_name::<RustView>(),
			_ => self.owned.name(),
		}
	}
	fn with_codec(&self, codec: Option<&str>) -> Self {
		Self {
			codec: codec.map(Rc::from),
			..self.clone()
		}
	}
	fn codec_name(&self, type_id: TypeId, name: &str, codec: Option<&str>) -> String {
		let plan = match &self.mode {
			Mode::View(v) if !v.same(type_id) => &self.view_codecs,
			_ => &self.codecs,
		};
		match plan.get(&type_id) {
			Some(set) if !set.is_empty() => {
				let codec = codec
					.filter(|c| set.iter().any(|s| s.as_str() == *c))
					.unwrap_or(set[0].as_str());
				format!("{name}_{codec}")
			}
			_ => name.to_owned(),
		}
	}
	fn codec_fn(&self, type_id: TypeId, name: &str, codec: Option<&str>) -> Tokens {
		self.imported(type_id, self.codec_name(type_id, name, codec))
	}
	fn serialize(&self, type_id: TypeId) -> Tokens {
		self.codec_fn(type_id, &self.entry(type_id, "serialize"), self.codec.as_deref())
	}
	fn deserialize(&self, type_id: TypeId) -> Tokens {
		self.codec_fn(type_id, &self.entry(type_id, "deserialize"), self.codec.as_deref())
	}
	fn entry(&self, type_id: TypeId, name: &str) -> String {
		if self.guarded.contains(&type_id) {
			format!("{name}_guarded")
		} else {
			name.to_owned()
		}
	}
	fn size_of(&self, type_id: TypeId) -> Tokens {
		self.codec_fn(type_id, "size_of", self.codec.as_deref())
	}
	fn boxed_slot(&self, owner: TypeId, slot: &Ident) -> bool {
		let mut id = owner;
		loop {
			if self.boxed.contains(&(id, slot.clone())) {
				return true;
			}
			match &self.types[id].kind {
				TypeKind::Alias(t) => id = t.target,
				TypeKind::Native(_) => return false,
			}
		}
	}
	fn copy(&self, id: TypeId) -> bool {
		id.is_valid()
			&& scalar_of(self.types, id).is_some_and(|s| s.is_number() || s == Scalar::Bool)
	}
}

pub struct RustNames<'a>(RustMeta<'a>);

impl<'a> RustNames<'a> {
	pub fn ty(&self, id: TypeId) -> Tokens {
		Names::ty(&self.0, id)
	}
	pub fn item(&self, id: TypeId, name: &str) -> Tokens {
		Names::item(&self.0, id, name)
	}
	pub fn module(&self, id: TypeId) -> String {
		self.0.rel(&self.0.owned_module(id))
	}
	pub fn flat_name(&self, id: TypeId) -> &str {
		&self.0.raw_names[&id]
	}
	pub fn field(&self, owner: TypeId, name: &str) -> String {
		Names::field(&self.0, owner, name)
	}
	pub fn variant(&self, owner: TypeId, name: &str) -> String {
		Names::variant(&self.0, owner, name)
	}
	pub fn boxed(&self, owner: TypeId, slot: &Ident) -> bool {
		Names::boxed(&self.0, owner, slot)
	}
	pub fn serialize(&self, id: TypeId) -> Tokens {
		Names::serialize(&self.0, id)
	}
	pub fn deserialize(&self, id: TypeId) -> Tokens {
		Names::deserialize(&self.0, id)
	}
	pub fn size_of(&self, id: TypeId) -> Tokens {
		Names::size_of(&self.0, id)
	}
	pub fn lower(&self, expr: &Expr) -> Result<Tokens> {
		lower(&self.0, expr, false)
	}
}

pub struct DefinitionRustCtx<'a> {
	meta: RustMeta<'a>,
	by_path: BTreeMap<crate::ast::Path, TypeId>,
	definitions: &'a [crate::definition::DefinitionUse],
}

impl<'a> DefinitionRustCtx<'a> {
	fn new(meta: RustMeta<'a>, definitions: &'a [crate::definition::DefinitionUse]) -> Self {
		let by_path = meta
			.types
			.0
			.iter()
			.map(|(id, def)| (def.name.clone(), *id))
			.collect();
		Self {
			meta,
			by_path,
			definitions,
		}
	}
	pub fn definitions(&self, name: &str) -> Vec<&'a crate::definition::DefinitionUse> {
		self.definitions
			.iter()
			.filter(|u| u.definition.as_str() == name)
			.collect()
	}
	pub fn all_definitions(&self) -> &'a [crate::definition::DefinitionUse] {
		self.definitions
	}
	pub fn types(&self) -> &'a TypeMap {
		self.meta.types
	}
	pub fn reg(&self) -> &'a Registry {
		self.meta.reg
	}
	pub fn type_id(&self, path: &crate::ast::Path) -> Result<TypeId> {
		self.by_path
			.get(path)
			.copied()
			.ok_or_else(|| anyhow!("no generated type {path:?}"))
	}
	pub fn names_in(&self, namespace: &[Ident]) -> Result<RustNames<'a>> {
		let (krate, path) = self.namespace_dir(namespace)?;
		Ok(RustNames(self.meta.at(Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		})))
	}
	pub fn item_in(&self, from_ns: &[Ident], to_ns: &[Ident], item: &str) -> Result<Tokens> {
		let (from_krate, from_path) = self.namespace_dir(from_ns)?;
		let (to_krate, to_path) = self.namespace_dir(to_ns)?;
		let from = self.meta.at(Loc {
			krate: from_krate,
			path: from_path.iter().map(|m| m.ident.clone()).collect(),
		});
		let to = Loc {
			krate: to_krate,
			path: to_path.iter().map(|m| m.ident.clone()).collect(),
		};
		Ok(from.path_to(&to, item))
	}
	fn namespace_dir(&self, namespace: &[Ident]) -> Result<Dir> {
		if let (Some(layout), [only]) = (&self.meta.layout, namespace)
			&& let Some(k) = layout
				.crates
				.iter()
				.position(|c| c.module.is_some() && c.namespace.as_deref() == Some(only.as_str()))
		{
			return Ok((Some(k), vec![]));
		}
		let id = self
			.meta
			.types
			.0
			.iter()
			.find(|(_, def)| def.name.path.starts_with(namespace))
			.or_else(|| {
				self.meta
					.types
					.0
					.iter()
					.find(|(_, def)| def.name.segments() == namespace)
			})
			.map(|(id, _)| *id)
			.ok_or_else(|| {
				let path: Vec<&str> = namespace.iter().map(Ident::as_str).collect();
				anyhow!("namespace {:?} has no generated module", path.join("::"))
			})?;
		let (krate, located) = self.meta.located(id);
		let dropped = self.meta.modules.path(id).len() - located.len();
		Ok((krate, located[..namespace.len() - dropped].to_vec()))
	}
}

type ExtraFiles = Vec<(Dir, crate::definition::ExtraFile, Tokens)>;

fn definition_extras(
	meta: &RustMeta,
	reg: &Registry,
	definitions: &[crate::definition::DefinitionUse],
) -> Result<(BTreeMap<Dir, Vec<Tokens>>, ExtraFiles)> {
	let mut out: BTreeMap<Dir, Vec<Tokens>> = BTreeMap::new();
	let mut files = Vec::new();
	if definitions.is_empty() {
		return Ok((out, files));
	}
	let ctx = DefinitionRustCtx::new(meta.clone(), definitions);
	for (name, uses) in crate::definition::group(definitions) {
		let definition = reg
			.definition(name)
			.ok_or_else(|| anyhow!("definition {name:?} is not registered"))?;
		let extras = definition
			.generate_rust(&uses, &ctx)
			.with_context(|| format!("generating `{name}` definitions"))?;
		for extra in extras {
			let dir = ctx.namespace_dir(&extra.namespace)?;
			match extra.file {
				Some(file) => files.push((dir, file, extra.tokens)),
				None => out.entry(dir).or_default().push(extra.tokens),
			}
		}
	}
	Ok((out, files))
}

impl Names<Rust> for RustMeta<'_> {
	fn ty(&self, id: TypeId) -> Tokens {
		RustMeta::ty(self, id)
	}
	fn serialize(&self, id: TypeId) -> Tokens {
		RustMeta::serialize(self, id)
	}
	fn deserialize(&self, id: TypeId) -> Tokens {
		RustMeta::deserialize(self, id)
	}
	fn size_of(&self, id: TypeId) -> Tokens {
		RustMeta::size_of(self, id)
	}
	fn sized_in_context(&self, id: TypeId) -> bool {
		let codec = self.required_codec(id, self.codec.as_deref());
		self.view().is_none()
			&& self
				.requirements
				.has(id, codec.map(Ident::as_str), Direction::Size)
	}
	fn codec_fn(&self, id: TypeId, name: &str, codec: Option<&str>) -> Tokens {
		RustMeta::codec_fn(self, id, name, codec.or(self.codec.as_deref()))
	}
	fn boxed(&self, owner: TypeId, slot: &Ident) -> bool {
		self.boxed.contains(&(owner, slot.clone()))
	}
	fn slot_ty(&self, owner: TypeId, slot: &Ident, target: TypeId) -> Tokens {
		let ty = RustMeta::ty(self, target);
		if Names::boxed(self, owner, slot) {
			quote!(Box<$ty>)
		} else {
			ty
		}
	}
	fn slot_new(&self, owner: TypeId, slot: &Ident, value: Tokens) -> Tokens {
		if Names::boxed(self, owner, slot) {
			quote!(Box::new($value))
		} else {
			value
		}
	}
	fn scalar(&self, id: TypeId) -> Option<Scalar> {
		scalar_of(self.types, id)
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		self.imported(id, name)
	}
	fn owned(&self, id: TypeId) -> Tokens {
		self.owned_path(id, "Ty")
	}
	fn view_fn(&self, id: TypeId) -> Tokens {
		if self.view().is_some_and(|v| v.same(id)) {
			quote!(::core::clone::Clone::clone)
		} else {
			self.imported(id, "view")
		}
	}
	fn into_view_fn(&self, id: TypeId) -> Tokens {
		let Some(v) = self.view() else {
			return self.imported(id, "into_view");
		};
		match v.into(id) {
			views::Into::Module => {
				let target = v.into_target(id);
				let item = if v.moves(target) { "into_view" } else { "view" };
				self.path_to(&self.view_module(target), item)
			}
			views::Into::Take => quote!(::core::mem::take),
			views::Into::Copy | views::Into::Alias(_) => quote!(::core::clone::Clone::clone),
		}
	}
	fn runtime(&self, item: &str) -> Tokens {
		quote!($(import("crate::pds", item)))
	}
	fn error(&self) -> Tokens {
		self.codec_item("Error")
	}
	fn result(&self) -> Tokens {
		self.codec_item("Result")
	}
	fn field(&self, owner: TypeId, name: &str) -> String {
		self.members_of(owner).fields.get(name)
	}
	fn variant(&self, owner: TypeId, name: &str) -> String {
		self.members_of(owner).variants.get(name)
	}
	fn member_type(&self, owner: TypeId, name: &str) -> String {
		self.members_of(owner).types.get(name)
	}
	fn arg(&self, owner: TypeId, name: &str) -> String {
		self.members[&owner].args.get(name)
	}
	fn guarded(&self, id: TypeId) -> bool {
		self.guarded.contains(&id)
	}
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
	Compare,
	Sum,
	Product,
	Cast,
	Unary,
	Postfix,
}

struct Ex {
	t: Tokens,
	p: Prec,
}

impl Ex {
	fn new(t: Tokens, p: Prec) -> Self {
		Self { t, p }
	}
	fn postfix(t: Tokens) -> Self {
		Self::new(t, Prec::Postfix)
	}
	fn at(self, min: Prec) -> Tokens {
		if self.p < min {
			quote!(($(self.t)))
		} else {
			self.t
		}
	}
}

enum Access {
	Ref(Tokens),
	Place(Tokens, bool),
	Value(Ex),
}

impl Access {
	fn base(self) -> Tokens {
		match self {
			Access::Ref(t) | Access::Place(t, _) => t,
			Access::Value(e) => e.at(Prec::Postfix),
		}
	}
	fn reference(self) -> Ex {
		match self {
			Access::Ref(t) => Ex::postfix(t),
			Access::Place(t, false) => Ex::new(quote!(&$t), Prec::Unary),
			Access::Place(t, true) => Ex::new(quote!(&*$t), Prec::Unary),
			Access::Value(e) => Ex::new(quote!(&$(e.at(Prec::Unary))), Prec::Unary),
		}
	}
	fn operand(self) -> Ex {
		match self {
			Access::Ref(t) | Access::Place(t, true) => Ex::new(quote!(*$t), Prec::Unary),
			Access::Place(t, false) => Ex::postfix(t),
			Access::Value(e) => e,
		}
	}
	fn owned(self, copy: bool) -> Ex {
		if copy {
			return self.operand();
		}
		match self {
			Access::Ref(t) | Access::Place(t, false) => Ex::postfix(quote!($t.clone())),
			Access::Place(t, true) => Ex::postfix(quote!((*$t).clone())),
			Access::Value(e) => e,
		}
	}
}

fn read(meta: &RustMeta, from_locals: bool, input: &Field) -> Access {
	let mut acc = Access::Ref(quote!(_0));
	for (i, field) in input.0.iter().enumerate() {
		let from = field.from.get();
		acc = match &field.segment {
			FieldRefSegment::Arg(name) => {
				assert_eq!(i, 0);
				if field.local.get() {
					Access::Ref(quote!($(common::bind_local(name))))
				} else {
					Access::Ref(quote!(args.$(Names::arg(meta, from, name.as_str()))))
				}
			}
			FieldRefSegment::Down { to, .. } if i == 0 && from_locals => {
				// deserialize locals are f_-prefixed to avoid shadowing
				// `input`/`args`
				Access::Place(quote!($(common::local(to))), false)
			}
			FieldRefSegment::Down { to, .. } => {
				let boxed = from.is_valid() && meta.boxed_slot(from, to);
				let name = Names::field(meta, from, to.as_str());
				Access::Place(quote!($(acc.base()).$name), boxed)
			}
			FieldRefSegment::Virtual(name) => {
				let f = meta.virt(from, name.clone());
				Access::Value(Ex::postfix(quote!($f($(acc.reference().t)))))
			}
		};
	}
	acc
}

fn read_or_const(
	meta: &RustMeta,
	from_locals: bool,
	input: &Expr,
	param: Option<TypeId>,
) -> Tokens {
	match input {
		Expr::Field(field) => read(meta, from_locals, field).reference().t,
		Expr::Const(v @ (Value::Signed(_) | Value::Unsigned(_))) => {
			let negative = matches!(v, Value::Signed(n) if *n < 0);
			let n = match v {
				Value::Signed(n) => n.to_string(),
				Value::Unsigned(n) => n.to_string(),
				_ => unreachable!(),
			};
			match param {
				Some(p) if !p.is_valid() => quote!(&$n),
				Some(p) => match scalar_of(meta.types, p).filter(|s| s.is_number()) {
					Some(s) => quote!(&$(literal(s, v).expect("an integer is a number literal"))),
					None if negative => quote!(&($n).try_into().expect("constant fits")),
					None => quote!(&$n.try_into().expect("constant fits")),
				},
				None if negative => quote!(&($n).try_into().expect("constant fits")),
				None => quote!(&$n.try_into().expect("constant fits")),
			}
		}
		Expr::Const(Value::Bool(b)) => quote!(&$(b.to_string())),
		Expr::Const(Value::String(s)) => quote!(&$(quoted(s.as_str())).to_owned()),
		Expr::Const(v) => unreachable!("untyped constant {v:?} as an argument"),
		e => {
			lower_access(meta, e, from_locals)
				.expect("validated before codegen")
				.reference()
				.t
		}
	}
}

fn operand(meta: &RustMeta, from_locals: bool, input: &Expr) -> Tokens {
	match input {
		Expr::Const(_) => quote!(*$(read_or_const(meta, from_locals, input, None))),
		e => lower_access(meta, e, from_locals)
			.expect("validated before codegen")
			.operand()
			.at(Prec::Sum),
	}
}

fn args_passing(meta: &RustMeta, input: &Type) -> Tokens {
	let params = &meta.types[input.target].params;
	let fields = input
		.args
		.iter()
		.map(|(name, value)| {
			let param = params.iter().find(|(n, _)| n == name).map(|(_, t)| *t);
			layout::field(
				&Names::arg(meta, input.target, name.as_str()),
				read_or_const(meta, true, value, Some(param.unwrap_or_default())),
			)
		})
		.collect();
	layout::record(meta.args(input.target), fields)
}

fn literal(s: Scalar, value: &Value) -> Result<Tokens> {
	let suffix = match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		Scalar::Bool | Scalar::String | Scalar::Bytes => "",
	};
	let bytes = |b: &[u8]| {
		layout::array(
			"vec![",
			b.iter().map(|x| quote!($(format!("{x}_u8")))).collect(),
		)
	};
	Ok(match (s, value) {
		(Scalar::Bool, Value::Bool(b)) => quote!($(b.to_string())),
		(Scalar::String, Value::String(v)) => quote!(String::from($(quoted(v.as_str())))),
		(Scalar::Bytes, Value::String(v)) => bytes(v.as_bytes()),
		(Scalar::Bytes, Value::Bytes(v)) => bytes(v),
		(Scalar::F32 | Scalar::F64, Value::Float(f)) if f.is_finite() => {
			quote!($(format!("{f:?}_{suffix}")))
		}
		(s, Value::Signed(n)) if s.is_number() => quote!($(format!("{n}_{suffix}"))),
		(s, Value::Unsigned(n)) if s.is_number() => quote!($(format!("{n}_{suffix}"))),
		(s, v) => bail!("{v:?} is not a {s:?} literal"),
	})
}

fn literal_prec(value: &Value) -> Prec {
	match value {
		Value::Signed(n) if *n < 0 => Prec::Unary,
		Value::Float(f) if f.is_sign_negative() => Prec::Unary,
		_ => Prec::Postfix,
	}
}

fn native_codegen<'m>(
	meta: &RustMeta<'m>,
	id: TypeId,
) -> Result<(&'m mir::NativeType, Represented<'m>)> {
	let TypeKind::Native(n) = &meta.types[id].kind else {
		bail!("{} is not a native", meta.name_str(id));
	};
	let (spec, _) = n
		.specializer
		.as_ref()
		.ok_or_else(|| anyhow!("{} has no specializer", meta.name_str(id)))?;
	let codegen = Represented::of(meta.reg, n, false, meta.owned)
		.ok_or_else(|| anyhow!("no rust codegen for specializer {spec:?}"))?;
	Ok((n, codegen))
}

fn lower(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Tokens> {
	Ok(lower_ex(meta, expr, from_locals)?.t)
}

fn lower_access(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Access> {
	Ok(match expr {
		Expr::Var(name, _) => Access::Ref(quote!($(name.as_str()))),
		Expr::Field(f) => read(meta, from_locals, f),
		e => Access::Value(lower_ex(meta, e, from_locals)?),
	})
}

fn lower_ex(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Ex> {
	let rec = |e: &Expr| lower(meta, e, from_locals);
	let sub = |e: &Expr| lower_ex(meta, e, from_locals);
	let owned = meta.owned_meta();
	let elab = Elaborator::new(meta.types, meta.reg);
	let cx = LowerCx {
		names: &owned,
		types: meta.types,
		elab: &elab,
		lower: &rec,
	};
	let meta_for_values = &owned;
	Ok(match expr {
		Expr::Var(_, ty) => lower_access(meta, expr, from_locals)?.owned(meta.copy(*ty)),
		Expr::Field(f) => {
			let ty = expr.ty().unwrap_or_default();
			read(meta, from_locals, f).owned(meta.copy(ty))
		}
		Expr::Const(v) => bail!("untyped constant {v:?}"),
		Expr::Record(_) => bail!("untyped record"),
		Expr::Call(f, _) => bail!("{f:?}(...) was not evaluated"),
		Expr::Typed(..) => bail!("typed expression was not elaborated"),
		Expr::List(items) => {
			let items = items.iter().map(rec).collect::<Result<Vec<_>>>()?;
			Ex::postfix(layout::array("vec![", items))
		}
		Expr::Construct(id, _) if meta.types.is_void(*id) => Ex::postfix(quote!(())),
		Expr::Construct(id, Construction::Record(fields))
			if matches!(&meta.types[*id].kind, TypeKind::Native(n) if n.is_error && n.nested.is_empty()) =>
		{
			let fields = fields
				.iter()
				.map(|(name, value)| Ok(quote!($(name.as_str().to_snake_case()): $(rec(value)?))))
				.collect::<Result<Vec<Tokens>>>()?;
			Ex::postfix(quote!(crate::pds::$(meta.types[*id].name.item.as_str()) { $(for f in fields join (, ) => $f) }))
		}
		Expr::Construct(id, c) => match (scalar_of(meta.types, *id), c) {
			(Some(s), Construction::Literal(v)) if meta.types[*id].nominal => {
				let name = meta
					.nominal_name(*id)
					.with_context(|| format!("nominal {:?} has no type name", meta.types[*id].name))?;
				Ex::postfix(quote!($(meta.imported(*id, name))($(literal(s, v)?))))
			}
			(Some(s), Construction::Literal(v)) => Ex::new(literal(s, v)?, literal_prec(v)),
			_ => {
				let (n, codegen) = native_codegen(meta_for_values, *id)?;
				Ex::postfix(codegen.construct(&cx, *id, n, c)?)
			}
		},
		Expr::Cast(e, to) => {
			let from = e
				.ty()
				.ok_or_else(|| anyhow!("cast of an untyped expression"))?;
			let from = elab.resolve(from);
			let numeric = |t: TypeId| scalar_of(meta.types, t).is_some_and(Scalar::is_number);
			if numeric(from) && numeric(*to) {
				Ex::new(
					quote!($(sub(e)?.at(Prec::Cast)) as $(meta.ty(*to))),
					Prec::Cast,
				)
			} else {
				let (n, codegen) = native_codegen(meta_for_values, from)?;
				let value = lower_access(meta, e, from_locals)?.reference().t;
				Ex::postfix(codegen.cast(&cx, from, n, value, *to)?)
			}
		}
		Expr::Binary(op, a, b) => {
			let ty = expr.ty().ok_or_else(|| anyhow!("untyped arithmetic"))?;
			let (a, b) = (sub(a)?, sub(b)?);
			match scalar_of(meta.types, ty) {
				Some(Scalar::F32 | Scalar::F64) => {
					let (left, right) = match op {
						BinOp::Add | BinOp::Sub => (Prec::Sum, Prec::Product),
						BinOp::Mul | BinOp::Div => (Prec::Product, Prec::Cast),
						_ => bail!("comparison lowered as arithmetic"),
					};
					Ex::new(quote!($(a.at(left)) $(op.symbol()) $(b.at(right))), left)
				}
				Some(Scalar::Bool | Scalar::String | Scalar::Bytes) | None => {
					bail!("arithmetic on a non-number")
				}
				Some(_) => {
					let method = match op {
						BinOp::Add => "wrapping_add",
						BinOp::Sub => "wrapping_sub",
						BinOp::Mul => "wrapping_mul",
						BinOp::Div => "wrapping_div",
						_ => bail!("comparison lowered as arithmetic"),
					};
					Ex::postfix(quote!($(a.at(Prec::Postfix)).$method($(b.t))))
				}
			}
		}
		Expr::Compare(op, a, b, _) => {
			let a = lower_access(meta, a, from_locals)?.operand();
			let a = if a.p == Prec::Cast {
				quote!(($(a.t)))
			} else {
				a.at(Prec::Sum)
			};
			let b = lower_access(meta, b, from_locals)?.operand().at(Prec::Sum);
			Ex::new(quote!($a $(op.symbol()) $b), Prec::Compare)
		}
		Expr::Eq(a, b) => {
			let a = lower_access(meta, a, from_locals)?.operand().at(Prec::Sum);
			let b = lower_access(meta, b, from_locals)?.operand().at(Prec::Sum);
			Ex::new(quote!($a == $b), Prec::Compare)
		}
		Expr::Match {
			scrutinee, arms, ..
		} => {
			let scr = lower_access(meta, scrutinee, from_locals)?.reference().t;
			let mut arm_tokens = Vec::new();
			let mut needs_fallback = false;
			for (pat, rhs) in arms {
				let mut guards = Vec::new();
				let mut unbox = Vec::new();
				let mut tmp_idx = 0usize;
				let rpat = lower_rust_pattern(meta, pat, true, &mut guards, &mut unbox, &mut tmp_idx)?;
				if !guards.is_empty() {
					needs_fallback = true;
				}
				let body = lower(meta, rhs, from_locals)?;
				let guard_tok = if guards.is_empty() {
					quote!()
				} else {
					quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
				};
				if unbox.is_empty() {
					arm_tokens.push(quote!($rpat$guard_tok => $body,));
				} else {
					arm_tokens.push(quote! {
						$rpat$guard_tok => {
							$(for u in unbox => $u$['\r'])
							$body
						}
					});
				}
			}
			// If scrutinee is not a variant enum and has no catch-all, Rust needs a fallback arm.
			let scr_ty = scrutinee.ty().unwrap_or_default();
			let has_catchall = arms.iter().any(|(p, _)| {
				matches!(p, mir::Pattern::Wildcard | mir::Pattern::Bind(..))
			});
			if !has_catchall && (needs_fallback || !elab.is_variant_type(scr_ty)) {
				arm_tokens.push(quote!(_ => unreachable!("non-exhaustive match"),));
			}
			Ex::postfix(quote!(match $scr $(layout::block(arm_tokens))))
		}
		Expr::Pattern(_) => bail!("pattern cannot be lowered as a value expression"),
	})
}

fn lower_rust_pattern(
	meta: &RustMeta,
	pat: &mir::Pattern,
	bind: bool,
	guards: &mut Vec<Tokens>,
	unbox: &mut Vec<Tokens>,
	tmp_idx: &mut usize,
) -> Result<Tokens> {
	Ok(match pat {
		mir::Pattern::Wildcard => quote!(_),
		mir::Pattern::Bind(name, _) => {
			if bind {
				quote!($(common::bind_local(name)))
			} else {
				quote!(_)
			}
		}
		mir::Pattern::At(name, _, inner) => {
			let sub = lower_rust_pattern(meta, inner, bind, guards, unbox, tmp_idx)?;
			if bind {
				quote!($(common::bind_local(name)) @ $sub)
			} else {
				sub
			}
		}
		mir::Pattern::Const(v) => bail!("unelaborated constant pattern {v:?}"),
		mir::Pattern::RawRecord { .. } => bail!("unelaborated record pattern"),
		mir::Pattern::Lit(e) => {
			let inline_lit = match e.as_ref() {
				Expr::Construct(id, Construction::Literal(v)) => {
					match scalar_of(meta.types, *id) {
						Some(s) if s.is_number() && !matches!(s, Scalar::F32 | Scalar::F64) => {
							Some(literal(s, v)?)
						}
						Some(Scalar::Bool) => Some(literal(Scalar::Bool, v)?),
						_ => None,
					}
				}
				_ => None,
			};
			if let Some(tok) = inline_lit {
				tok
			} else {
				let tmp = format!("__p{}", *tmp_idx);
				*tmp_idx += 1;
				let val = lower(meta, e, false)?;
				let ty = e.ty().unwrap_or_default();
				if meta.copy(ty) {
					guards.push(quote!(*$(&tmp) == $val));
				} else {
					guards.push(quote!($(&tmp) == &$val));
				}
				quote!($tmp)
			}
		}
		mir::Pattern::Variant {
			ty,
			variant,
			payload,
		} => {
			let ty_path = meta.imported(*ty, "Ty");
			let v = Names::variant(meta, *ty, variant.as_str());
			match payload {
				None => quote!($ty_path::$v),
				Some(sub) => {
					if meta.boxed_slot(*ty, variant) {
						let tmp = format!("__box_{}", *tmp_idx);
						*tmp_idx += 1;
						match sub.as_ref() {
							mir::Pattern::Wildcard => quote!($ty_path::$v(_)),
							mir::Pattern::Bind(name, _) => {
								if bind {
									unbox.push(quote!(let $(common::bind_local(name)) = $(&tmp).as_ref();));
									quote!($ty_path::$v($tmp))
								} else {
									quote!($ty_path::$v(_))
								}
							}
							_ => {
								let inner_p =
									lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
								guards.push(quote!(matches!($(&tmp).as_ref(), $inner_p)));
								quote!($ty_path::$v($tmp))
							}
						}
					} else {
						let inner_p = lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
						quote!($ty_path::$v($inner_p))
					}
				}
			}
		}
		mir::Pattern::Record { ty, fields, rest } => {
			let ty_path = meta.imported(*ty, "Ty");
			let mut parts = Vec::new();
			for (fname, sub) in fields {
				let rfield = Names::field(meta, *ty, fname.as_str());
				if meta.boxed_slot(*ty, fname) {
					let tmp = format!("__box_{}", *tmp_idx);
					*tmp_idx += 1;
					match sub {
						mir::Pattern::Wildcard => parts.push(quote!($rfield: _)),
						mir::Pattern::Bind(name, _) => {
							if bind {
								unbox.push(quote!(let $(common::bind_local(name)) = $(&tmp).as_ref();));
								parts.push(quote!($rfield: $tmp));
							} else {
								parts.push(quote!($rfield: _));
							}
						}
						_ => {
							let inner_p =
								lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
							guards.push(quote!(matches!($(&tmp).as_ref(), $inner_p)));
							parts.push(quote!($rfield: $tmp));
						}
					}
				} else {
					let inner_p = lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
					parts.push(quote!($rfield: $inner_p));
				}
			}
			let need_dots = *rest || {
				matches!(&meta.types[*ty].kind, TypeKind::Native(n) if n.fields.len() > fields.len())
			};
			if need_dots {
				parts.push(quote!(..));
			}
			quote!($ty_path { $(for (i, p) in parts.into_iter().enumerate() => $(if i > 0 => ,$[' '])$p) })
		}
	})
}

fn rust_match_branch(
	meta: &RustMeta,
	subject: Tokens,
	pat: &mir::Pattern,
	body: Tokens,
) -> Result<Tokens> {
	let mut guards = Vec::new();
	let mut unbox = Vec::new();
	let mut tmp_idx = 0usize;
	let rpat = lower_rust_pattern(meta, pat, true, &mut guards, &mut unbox, &mut tmp_idx)?;
	let guard_tok = if guards.is_empty() {
		quote!()
	} else {
		quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
	};
	Ok(quote! {
		#[allow(unreachable_patterns, unused_variables)]
		match $subject {
			$rpat$guard_tok => {
				$(for u in unbox => $u$['\r'])
				$body
			}
			_ => {}
		}
	})
}

fn rust_match_test(meta: &RustMeta, subject: Tokens, pat: &mir::Pattern) -> Result<Tokens> {
	let mut guards = Vec::new();
	let mut unbox = Vec::new();
	let mut tmp_idx = 0usize;
	let rpat = lower_rust_pattern(meta, pat, false, &mut guards, &mut unbox, &mut tmp_idx)?;
	let guard_tok = if guards.is_empty() {
		quote!()
	} else {
		quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
	};
	Ok(quote!(matches!($subject, $rpat$guard_tok)))
}

pub fn generator(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	generate(input, output, reg, None, None, &[])
}

pub fn generate(
	input: &mir::TypeMap,
	output: &mut GeneratorOutput,
	reg: &Registry,
	view: Option<&str>,
	split: Option<&Split>,
	definitions: &[crate::definition::DefinitionUse],
) -> Result<()> {
	let meta = RustMeta::new(input, reg, split)?;
	let (mut extras, files) = definition_extras(&meta, reg, definitions)?;
	let codecs: BTreeSet<&str> = meta
		.codecs
		.values()
		.chain(meta.view_codecs.values())
		.flatten()
		.map(Ident::as_str)
		.collect();
	let root: Dir = (meta.layout.as_ref().map(|_| super::split::ROOT), vec![]);
	let mut crossings: BTreeSet<(&str, &str)> = BTreeSet::new();
	for (id, set) in meta.codecs.iter().chain(meta.view_codecs.iter()) {
		let TypeKind::Native(native) = &input[*id].kind else {
			continue;
		};
		let Some(inner) = native
			.specializer
			.as_ref()
			.and_then(|(s, _)| reg.crossing_codec_of(native, s.as_str()))
		else {
			continue;
		};
		crossings.extend(
			set.iter()
				.map(|outer| (outer.as_str(), inner))
				.filter(|(outer, inner)| outer != inner),
		);
	}
	let mut thrown: BTreeMap<&str, BTreeSet<TypeId>> = BTreeMap::new();
	let plans = [
		(&meta.codecs, meta.owned.name()),
		(&meta.view_codecs, repr_name::<RustView>()),
	];
	let mut throwing: Vec<(TypeId, &str)> = Vec::new();
	for (plan, repr) in &plans {
		for (id, set) in plan.iter() {
			let TypeKind::Native(native) = &input[*id].kind else {
				continue;
			};
			for codec in set {
				if reg.is_never(input, *id) {
					let error = crate::specializer::specialization_use(native, "Error")
						.ok_or_else(|| {
							anyhow!("{} throws no error", input[*id].name.readable_name())
						})?
						.target;
					throwing.push((error, codec.as_str()));
				}
				for (scope, error) in &native.throws {
					if scope.as_ref().is_none_or(|(r, c)| r.as_str() == repr && c == codec) {
						throwing.push((*error, codec.as_str()));
					}
				}
			}
		}
	}
	for (error, codec) in throwing {
		ensure!(
			input[error].error || matches!(&input[error].kind, TypeKind::Native(n) if n.is_error),
			"{} is thrown, declare it with `error(...)`",
			input[error].name.readable_name()
		);
		ensure!(
			meta.located(error).0 == root.0,
			"{} is thrown, declare it outside packages: the codec errors are in the root crate",
			input[error].name.readable_name()
		);
		thrown.entry(codec).or_default().insert(error);
	}
	loop {
		let mut grown = false;
		for (outer, inner) in &crossings {
			let from: Vec<TypeId> = thrown.get(inner).into_iter().flatten().copied().collect();
			let to = thrown.entry(outer).or_default();
			let before = to.len();
			to.extend(from);
			grown |= to.len() != before;
		}
		if !grown {
			break;
		}
	}
	let at_root = meta.at(Loc {
		krate: root.0,
		path: vec![],
	});
	let variants = |codec: &str| -> Result<Vec<(String, Tokens)>> {
		let mut out: Vec<(String, Tokens)> = Vec::new();
		for id in thrown.get(codec).into_iter().flatten() {
			let name = input[*id].name.item.as_str().to_upper_camel_case();
			if name == RUNTIME_ERROR
				&& matches!(&input[*id].kind, TypeKind::Native(n) if n.is_error && !n.error_generated)
			{
				continue;
			}
			ensure!(
				name != RUNTIME_ERROR && out.iter().all(|(n, _)| *n != name),
				"two errors of codec {codec} are named {name}"
			);
			out.push((name, at_root.ty(*id)));
		}
		Ok(out)
	};
	let leaves = |codec: &str| -> Vec<String> {
		thrown
			.get(codec)
			.into_iter()
			.flatten()
			.filter_map(|id| match &input[*id].kind {
				TypeKind::Native(n)
					if n.is_error
						&& !n.error_generated && input[*id].name.item.as_str() == RUNTIME_ERROR =>
				{
					Some(n.nested.iter().map(|leaf| input[*leaf].name.item.as_str().to_owned()))
				}
				_ => None,
			})
			.flatten()
			.collect()
	};
	let mut root_extras = Vec::new();
	for codec in codecs {
		root_extras.push(codec_error(codec, &variants(codec)?, &leaves(codec)));
	}
	for (outer, inner) in crossings {
		root_extras.push(codec_error_crossing(outer, inner, &variants(inner)?));
	}
	extras.entry(root).or_default().extend(root_extras);
	let ids: Vec<TypeId> = input.0.keys().copied().collect();
	let view_repr = repr_name::<RustView>();
	let view = match (view, input.2.get(&Ident::new(&view_repr))) {
		(Some(namespace), _) => Some(Some(namespace)),
		(None, Some(output)) => {
			ensure!(
				output.trim_start_matches("./").trim_end_matches('/') == "view",
				"repr({view_repr}) is output to \"./view\", not {output:?}"
			);
			Some(None)
		}
		(None, None) => None,
	};
	let plan = view
		.map(|namespace| view_plan(&meta, input, reg, namespace))
		.transpose()?;
	let mut more: BTreeMap<Dir, DirItems> = BTreeMap::new();
	if let Some((view_meta, view_ids, view_more)) = &plan {
		let krates: BTreeSet<Option<usize>> = match &meta.layout {
			None => BTreeSet::from([None]),
			Some(layout) => view_ids
				.iter()
				.map(|id| view_meta.located(*id).0)
				.chain(view_more.keys().map(|(k, _)| *k))
				.filter(|k| k.is_some_and(|k| layout.crates[k].module.is_none()))
				.collect(),
		};
		for krate in krates {
			more.entry((krate, vec![])).or_default().mods.push((
				"view".to_owned(),
				quote!(
					pub mod view;
				),
			));
		}
	}
	for (dir, file, _) in &files {
		more.entry(dir.clone())
			.or_default()
			.mods
			.push((file.name.clone(), file.declaration.clone()));
	}
	emit(&meta, input, reg, &ids, "", &mut extras, more, output)?;
	for ((krate, path), file, tokens) in files {
		let stems: Vec<&str> = path
			.iter()
			.map(|m| m.stem.as_str())
			.chain([file.name.as_str()])
			.collect();
		let name = meta.dir_file(krate, &format!("{}.rs", stems.join("/")));
		ensure!(
			!output.contains_key(&name),
			"{} is taken by a module, rename the type that generates it",
			name.display()
		);
		output.insert(name, super::render(&tokens)?);
	}
	if let Some((view_meta, view_ids, view_more)) = plan {
		emit(
			&view_meta,
			input,
			reg,
			&view_ids,
			"view/",
			&mut BTreeMap::new(),
			view_more,
			output,
		)?;
	}
	match (split, &meta.layout) {
		(Some(split), Some(layout)) => layout.finish(split, &meta.deps.borrow(), output),
		_ => Ok(()),
	}
}

type Dir = (Option<usize>, Vec<naming::Module>);

#[derive(Default)]
struct DirItems {
	mods: Vec<(String, Tokens)>,
	uses: Vec<Tokens>,
}

#[allow(clippy::too_many_arguments)]
fn mod_files(
	meta: &RustMeta,
	ids: &[TypeId],
	exports: &BTreeMap<TypeId, bool>,
	reexports: &BTreeMap<TypeId, TypeId>,
	dir: &str,
	extras: &mut BTreeMap<Dir, Vec<Tokens>>,
	mut more: BTreeMap<Dir, DirItems>,
	output: &mut GeneratorOutput,
) -> Result<()> {
	let mut dirs: BTreeMap<Dir, BTreeMap<naming::Module, bool>> = BTreeMap::new();
	if meta.layout.is_none() {
		dirs.entry((None, vec![])).or_default();
	}
	for key in extras.keys().filter(|(_, path)| path.is_empty()) {
		dirs.entry(key.clone()).or_default();
	}
	for key in more.keys() {
		dirs.entry(key.clone()).or_default();
	}
	for id in ids {
		let (krate, path) = meta.located(*id);
		dirs.entry((krate, vec![])).or_default();
		for i in 0..path.len() {
			dirs.entry((krate, path[..i].to_vec()))
				.or_default()
				.insert(path[i].clone(), i + 1 < path.len());
		}
	}
	for (id, nominal) in exports {
		let (krate, path) = meta.located(*id);
		let (parent, last) = path.split_at(path.len() - 1);
		let m = &last[0];
		let ty = m.ty.as_ref().expect("a type module has a type name");
		more.entry((krate, parent.to_vec()))
			.or_default()
			.uses
			.push(if *nominal {
				quote!(pub use self::$(&m.ident)::$ty;)
			} else {
				quote!(pub use self::$(&m.ident)::Ty as $ty;)
			});
	}
	let mut aliased: BTreeMap<(Dir, naming::Module), TypeId> = BTreeMap::new();
	for (alias, target) in reexports {
		let (krate, path) = meta.located(*alias);
		let (parent, last) = path.split_at(path.len() - 1);
		aliased.insert(((krate, parent.to_vec()), last[0].clone()), *target);
	}
	for ((krate, path), children) in dirs {
		let mut idents = BTreeSet::new();
		for m in children.keys() {
			if !idents.insert(m.ident.as_str()) {
				bail!(
					"two modules are named {:?} in {}",
					m.ident,
					meta.dir_file(krate, dir).display()
				);
			}
		}
		let loc = Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		};
		let at = match meta.mode {
			Mode::Owned => meta.at(loc),
			_ => meta.at(loc.view()),
		};
		let key = (krate, path);
		let mut items = more.remove(&key).unwrap_or_default();
		let extra = extras.remove(&key).unwrap_or_default();
		for (m, is_dir) in &children {
			if let Some(target) = aliased.get(&(key.clone(), m.clone())) {
				ensure!(!is_dir, "alias {:?} has nested modules", m.ident);
				let module = match &at.mode {
					Mode::View(v) if v.same(*target) && !v.standalone.contains(target) => {
						at.owned_module(*target)
					}
					_ => at.home(*target),
				};
				items.uses.push(use_as(at.rel(&module), &m.ident));
				continue;
			}
			let decl = if !m.needs_path() {
				quote!(pub mod $(&m.ident);)
			} else {
				let file = if *is_dir {
					format!("{}/mod.rs", m.stem)
				} else {
					format!("{}.rs", m.stem)
				};
				quote! {
					#[path = $(quoted(file))]
					pub mod $(&m.ident);
				}
			};
			items.mods.push((m.ident.clone(), decl));
		}
		items.mods.sort_by(|a, b| {
			a.0.trim_start_matches("r#")
				.cmp(b.0.trim_start_matches("r#"))
		});
		items
			.uses
			.sort_by_cached_key(|u| super::imports::use_order(&Rust::text(u)));
		let stems: Vec<&str> = key.1.iter().map(|m| m.stem.as_str()).collect();
		let file = match (krate, stems.is_empty()) {
			(Some(k), true) if dir.is_empty() => meta
				.layout
				.as_ref()
				.expect("crates come from a layout")
				.crates[k]
				.root_file(),
			(_, true) => meta.dir_file(krate, &format!("{dir}mod.rs")),
			(_, false) => meta.dir_file(krate, &format!("{dir}{}/mod.rs", stems.join("/"))),
		};
		let tokens: Tokens = layout::paragraphs([
			layout::lines(items.mods.into_iter().map(|(_, d)| d)),
			layout::lines(items.uses),
			layout::paragraphs(extra),
		]);
		output.insert(
			file,
			super::render(&tokens).expect("formatting should succeed"),
		);
	}
	if let Some(((_, path), _)) = extras.iter().next() {
		let path: Vec<&str> = path.iter().map(|m| m.ident.as_str()).collect();
		bail!(
			"definition output for module {:?} has no place to go",
			path.join("::")
		);
	}
	Ok(())
}

pub fn view_generator(
	input: &mir::TypeMap,
	output: &mut GeneratorOutput,
	reg: &Registry,
	namespace: &str,
) -> Result<()> {
	let meta = RustMeta::new(input, reg, None)?;
	let (view_meta, ids, more) = view_plan(&meta, input, reg, Some(namespace))?;
	emit(
		&view_meta,
		input,
		reg,
		&ids,
		"view/",
		&mut BTreeMap::new(),
		more,
		output,
	)?;
	output
		.get_mut(&std::path::PathBuf::from("mod.rs"))
		.ok_or_else(|| anyhow!("views need the owned modules generated first"))?
		.push_str("pub mod view;\n");
	Ok(())
}

fn view_plan<'a>(
	owned: &RustMeta<'a>,
	input: &mir::TypeMap,
	reg: &Registry,
	namespace: Option<&str>,
) -> Result<(RustMeta<'a>, Vec<TypeId>, BTreeMap<Dir, DirItems>)> {
	let set = Rc::new(views::analyze(
		input,
		reg,
		&owned.boxed,
		namespace,
		owned.owned,
	)?);
	if let Some(id) = set.included.iter().find(|id| owned.move_only.contains(id)) {
		bail!(
			"views can't include {}: it holds a move-only value (such as a resource)",
			input[*id].name.readable_name()
		);
	}
	let meta = owned.with_mode(Mode::View(set.clone()));
	for id in input.0.keys() {
		if let Some(m) = meta.located(*id).1.first().filter(|m| m.ident == "view") {
			bail!(
				"a top-level {:?} module clashes with the generated views",
				m.ident
			);
		}
	}
	let ids: Vec<TypeId> = set
		.included
		.iter()
		.copied()
		.filter(|id| set.emitted(*id))
		.collect();
	let mut tops: BTreeMap<Option<usize>, BTreeSet<String>> = BTreeMap::new();
	for id in &ids {
		let (krate, path) = meta.located(*id);
		let names = tops.entry(krate).or_default();
		names.insert(path[0].ident.clone());
		names.extend(path[0].ty.clone());
	}
	let mut more: BTreeMap<Dir, DirItems> = BTreeMap::new();
	for (name, id) in &set.roots {
		let alias = Scope::empty(Case::Snake).get(name);
		let krate = meta.located(*id).0;
		if tops.get(&krate).is_some_and(|t| t.contains(&alias)) {
			continue;
		}
		let root = meta.at(Loc {
			krate,
			path: vec!["view".to_owned()],
		});
		let module = if set.same(*id) {
			root.owned_module(*id)
		} else {
			root.view_module(*id)
		};
		more.entry((krate, vec![]))
			.or_default()
			.uses
			.push(use_as(root.rel(&module), &alias));
	}
	Ok((meta, ids, more))
}

pub(super) enum Represented<'r> {
	Default(&'r dyn StructCodegen<Rust, RustDefault>),
	Shared(&'r dyn StructCodegen<Rust, RustShared>),
	View(&'r dyn StructCodegen<Rust, RustView>),
}

macro_rules! represented {
	($this:expr, $c:ident => $e:expr) => {
		match $this {
			Represented::Default($c) => $e,
			Represented::Shared($c) => $e,
			Represented::View($c) => $e,
		}
	};
}

impl<'r> Represented<'r> {
	pub(super) fn of(
		reg: &'r Registry,
		native: &mir::NativeType,
		view: bool,
		owned: Owned,
	) -> Option<Self> {
		Some(match (view, owned) {
			(true, _) => Self::View(reg.codegen_as::<RustView>(native)?),
			(false, Owned::Shared) => Self::Shared(reg.codegen_as::<RustShared>(native)?),
			(false, Owned::Default) => Self::Default(reg.codegen_as::<RustDefault>(native)?),
		})
	}
	fn nominal(&self) -> bool {
		represented!(self, c => c.nominal())
	}
	fn declare(&self, ctx: &RustCx) -> Result<Tokens> {
		represented!(self, c => c.declare(ctx))
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<Tokens>> {
		represented!(self, c => c.into_view(ctx))
	}
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<Tokens> {
		represented!(self, c => c.inline_ty(id, native, names))
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		represented!(self, codegen => codegen.construct(cx, id, native, c))
	}
	fn cast(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		value: Tokens,
		to: TypeId,
	) -> Result<Tokens> {
		represented!(self, c => c.cast(cx, id, native, value, to))
	}
	fn value_traits(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.value_traits(native))
	}
	pub(super) fn view_policy(&self) -> ViewPolicy {
		represented!(self, c => c.view_policy())
	}
	pub(super) fn view_borrows(&self, types: &TypeMap, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_borrows(types, native))
	}
	pub(super) fn view_take(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_take(native))
	}
	pub(super) fn view_heap(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_heap(native))
	}
	pub(super) fn view_moves(&self) -> bool {
		represented!(self, c => c.view_moves())
	}
	fn functions(
		&self,
		reg: &Registry,
		native: &mir::NativeType,
		codec: &str,
		ctx: &RustCx,
	) -> Option<Result<Tokens>> {
		match self {
			Self::Default(_) => functions_of::<RustDefault>(reg, native, codec, ctx),
			Self::Shared(_) => functions_of::<RustShared>(reg, native, codec, ctx),
			Self::View(_) => functions_of::<RustView>(reg, native, codec, ctx),
		}
	}
}

fn functions_of<R: RustRepr>(
	reg: &Registry,
	native: &mir::NativeType,
	codec: &str,
	ctx: &RustCx,
) -> Option<Result<Tokens>> {
	let (_, functions) = reg
		.functions_as::<R>(native)
		.iter()
		.find(|(name, _)| *name == codec)?;
	Some(functions.functions(ctx))
}

fn codec_set<'m>(meta: &'m RustMeta, id: TypeId) -> Vec<Option<&'m str>> {
	let plan = match meta.mode {
		Mode::View(_) => &meta.view_codecs,
		_ => &meta.codecs,
	};
	plan.get(&id)
		.into_iter()
		.flatten()
		.map(|c| Some(c.as_str()))
		.collect()
}

fn codec_suffixed(name: &str, codec: Option<&str>) -> String {
	match codec {
		Some(codec) => format!("{name}_{codec}"),
		None => name.to_owned(),
	}
}

fn codec_aliases(set: &[Option<&str>]) -> Option<Tokens> {
	let [Some(default)] = *set else {
		return None;
	};
	Some(quote! {
		pub use self::{
			deserialize_$default as deserialize, serialize_$default as serialize,
			size_of_$default as size_of,
		};
	})
}

fn native_functions(meta: &RustMeta, id: TypeId, lt: &Tokens, args_param: &Tokens) -> Result<Tokens> {
	let has_args = !Rust::text(args_param).is_empty();
	let mut parts = Vec::new();
	for codec in codec_set(meta, id).into_iter().flatten() {
		let meta = &meta.with_codec(Some(codec));
		let io = &meta.io(id)?;
		let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
		let raw = meta.reg.rust_io(&meta.repr(), meta.wire(id));
		let any_lifetime = raw
			.and_then(|raw| Some((raw.input(), raw.backing?)))
			.filter(|_| meta.requirements(id).input.is_empty() && Rust::text(lt).is_empty());
		let deserialize = match any_lifetime {
			Some((input, backing)) => quote! {
				pub fn deserialize_$codec<'i, B: $(import(backing.bound.0, backing.bound.1))<'i>>(input: &mut $input<'i, B>$(if has_args => , $args_param)) -> $presult<Ty> {
					Ok(deserialize(input$(if has_args => , args))?)
				}
			},
			None => quote! {
				pub fn deserialize_$codec$lt$(&io.de_generics)(input: &mut $pinput$lt$(if has_args => , $args_param)) -> $presult<Ty$lt>$(&io.de_where) {
					Ok(deserialize(input$(if has_args => , args))?)
				}
			},
		};
		parts.push(quote! {
			pub fn serialize_$codec$lt$(&io.ser_generics)(_0: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
				Ok(serialize(_0, output)?)
			}

			$deserialize

			pub use self::size_of as size_of_$codec;
		});
	}
	Ok(layout::paragraphs(parts))
}

fn native_view(meta: &RustMeta, id: TypeId, lt: &Tokens, args_param: &Tokens) -> Result<Tokens> {
	Ok(layout::paragraphs([
		quote! {
			pub use $(format!("crate::pds_native::view::{}", meta.name_str(id)))::*;
		},
		native_functions(meta, id, lt, args_param)?,
	]))
}

#[allow(clippy::too_many_arguments)]
fn emit(
	meta: &RustMeta,
	input: &mir::TypeMap,
	reg: &Registry,
	ids: &[TypeId],
	dir: &str,
	extras: &mut BTreeMap<Dir, Vec<Tokens>>,
	more: BTreeMap<Dir, DirItems>,
	output: &mut GeneratorOutput,
) -> Result<()> {
	common::check_nominals(input)?;
	let virtuals_used = common::virtuals_used(input);
	let elab = Elaborator::new(input, reg);
	let elaborated = common::elaborate(&elab)?;
	for id in ids {
		let def = &input[*id];
		for e in def.exprs() {
			if !matches!(e, Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_)) {
				lower(meta, e, true).with_context(|| format!("in {:?}", def.name))?;
			}
		}
	}

	let view = meta.view();
	let lt = &if view.is_some() {
		quote!(<'i>)
	} else {
		quote!()
	};
	let mut exports = BTreeMap::new();
	let mut reexports = BTreeMap::new();

	for id in ids {
		let ty = &input[*id];
		if let TypeKind::Alias(target) = &ty.kind
			&& ty.params.is_empty()
			&& target.args.is_empty()
			&& !meta.guarded.contains(id)
			&& !ty.nominal
		{
			reexports.insert(*id, target.target);
			exports.insert(*id, false);
			continue;
		}
		let meta = &meta.at(meta.home(*id));
		let mut declared = false;
		let has_args = !ty.params.is_empty();
		let kind = view.map(|v| v.kind(*id));
		let forward = kind == Some(views::Kind::Native);
		let standalone = view.is_some_and(|v| v.standalone.contains(id));
		let take = kind == Some(views::Kind::Same) && !standalone;
		let converts = view.is_some() && meta.owned == Owned::Default;
		let owned_items = meta.path_to(&meta.owned_module(*id), "*");
		let lt = &match standalone {
			true => quote!(),
			false => lt.clone(),
		};
		// Params with no inferred type (only ever bound to constants) fall back to a
		// plain integer.
		let param_lt = |par: TypeId| par.is_valid() && view.is_some_and(|v| !v.same(par));
		let param_ty = |par: TypeId| -> Tokens {
			if !par.is_valid() {
				quote!(usize)
			} else if view.is_some() && !param_lt(par) {
				meta.owned_path(par, "Ty")
			} else {
				meta.ty(par)
			}
		};
		let args_lt = !forward && ty.params.iter().any(|(_, p)| param_lt(*p));
		let args_struct = quote! {
			$(if has_args =>
				pub struct Args<'a$(if args_lt => , 'i)> {
					$(for (name, par) in ty.params.iter() join($['\r']) => pub $(Names::arg(meta, *id, name.as_str())): &'a $(param_ty(*par)),)
				}
			)
		};
		let args_param = &if !has_args {
			quote!()
		} else if args_lt {
			quote!(args: Args<'_, 'i>)
		} else {
			quote!(args: Args<'_>)
		};
		// args to pass when referencing `target` from generated code
		let args_of = |target: TypeId, ty: &Type| -> Tokens {
			if input[target].params.is_empty() {
				quote!()
			} else {
				args_passing(meta, ty)
			}
		};
		let def = if forward {
			native_view(meta, *id, lt, args_param)?
		} else if !ty.kind.is_native() {
			match &ty.kind {
				TypeKind::Alias(target) if ty.nominal => {
					let name = meta
						.nominal_name(*id)
						.with_context(|| format!("nominal {:?} has no type name", ty.name))?;
					declared = true;
					let mut parts = vec![match standalone {
						true => quote!(pub use $(&owned_items);),
						false => quote! {
							#[derive(Debug, Clone, PartialEq$(for d in &ty.derives => , $(d.as_str())))]
							pub struct $name(pub $(meta.ty(target.target)));
						},
					}];
					let set = codec_set(meta, *id);
					for codec in &set {
						let meta = &meta.with_codec(*codec);
						let io = &meta.io(*id)?;
						let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
						parts.push(quote! {
							pub fn $(codec_suffixed("serialize", *codec))$(&io.ser_generics)(_0: &Ty, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
								$(meta.serialize(target.target))(&_0.0, output)
							}

							pub fn $(codec_suffixed("deserialize", *codec))$(&io.de_generics)(input: &mut $pinput$lt) -> $presult<Ty>$(&io.de_where) {
								Ok($name($(meta.deserialize(target.target))(input)?))
							}

							pub fn $(codec_suffixed("size_of", *codec))$(&io.size_generics)(_0: &Ty$(&io.size_context)) -> usize$(&io.size_where) {
								$(meta.sized(target.target, quote!(&_0.0)))
							}
						});
					}
					parts.extend(codec_aliases(&set));
					layout::paragraphs(parts)
				}
				TypeKind::Alias(target) => {
					let pass = args_of(target.target, target);
					let de_args: Vec<Tokens> = std::iter::once(quote!(input))
						.chain((!pass.is_empty()).then_some(pass))
						.collect();
					let mut parts = vec![
						args_struct.clone(),
						match standalone {
							true => quote!(pub use $(&owned_items);),
							false => quote!(pub type Ty$lt = $(meta.ty(target.target));),
						},
					];
					let set = codec_set(meta, *id);
					for codec in &set {
						let meta = &meta.with_codec(*codec);
						let io = &meta.io(*id)?;
						let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
						parts.push(quote! {
							pub fn $(codec_suffixed("serialize", *codec))$lt$(&io.ser_generics)(_0: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
								$(meta.serialize(target.target))(_0, output)
							}

							pub fn $(codec_suffixed("deserialize", *codec))$lt$(&io.de_generics)(input: &mut $pinput$lt$(if has_args => , $args_param)) -> $presult<Ty$lt>$(&io.de_where) {
								$(layout::call(meta.deserialize(target.target), de_args.clone()))
							}

							pub fn $(codec_suffixed("size_of", *codec))$lt$(&io.size_generics)(_0: &Ty$lt$(&io.size_context)) -> usize$(&io.size_where) {
								$(meta.sized(target.target, quote!(_0)))
							}
						});
					}
					parts.extend(codec_aliases(&set));
					parts.push(quote! {
						$(if view.is_some() =>
							pub fn view<'i>(_0: &'i $(meta.owned_path(*id, "Ty"))) -> Ty<'i> {
								$(meta.imported(target.target, "view"))(_0)
							}
						)

						$(if view.is_some_and(|v| v.moves(*id)) =>
							pub fn into_view<'i>(_0: &'i mut $(meta.owned_path(*id, "Ty"))) -> Ty<'i> {
								$(meta.into_view_fn(target.target))(_0)
							}
						)
					});
					layout::paragraphs(parts)
				}
				TypeKind::Native(_) => unreachable!("handled by the native branch"),
			}
		} else {
			let TypeKind::Native(native) = &ty.kind else {
				unreachable!();
			};
			match native {
				mir::NativeType {
					specializer: Some((specializer, variant)),
					..
				} => {
					let Some(codegen) = Represented::of(reg, native, view.is_some(), meta.owned) else {
						anyhow::bail!("no rust codegen for specializer {specializer:?}");
					};
					let set = match codec_set(meta, *id) {
						set if take || set.is_empty() => vec![None],
						set => set,
					};
					declared = !take && codegen.nominal() && meta.nominal_name(*id).is_some();
					let mut parts = Vec::new();
					for (index, codec) in set.iter().enumerate() {
						let meta = &meta.with_codec(*codec);
						let args_struct_gen = || args_struct.clone();
						let args_param_gen = || args_param.clone();
						let pass_args = |u: &Type| args_of(u.target, u);
						let virtual_used =
							|name: &str| virtuals_used.contains(&(*id, Ident::new(name)));
						let bounds = &meta.requirements(*id);
						let read = |v: &Expr, from_locals| read_or_const(meta, from_locals, v, None);
						let read_operand = |v: &Expr, from_locals| operand(meta, from_locals, v);
						let lower_expr = |e: &Expr, from_locals| lower(meta, e, from_locals);
						let match_branch = |subject, pat: &mir::Pattern, body| {
							rust_match_branch(meta, subject, pat, body)
						};
						let match_test = |subject, pat: &mir::Pattern| {
							rust_match_test(meta, subject, pat)
						};
						let ctx = RustCx {
							core: NativeCx {
								id: *id,
								variant,
								native,
								params: &ty.params,
								names: meta,
								types: input,
								elab: &elab,
								lower: &lower_expr,
								match_branch: &match_branch,
								match_test: &match_test,
							},
							code: CodeCx {
								args_struct: &args_struct_gen,
								args_param: &args_param_gen,
								pass_args: &pass_args,
								exprs: elaborated.exprs(*id),
								cast_to: elaborated.cast_to(*id),
								virtual_used: &virtual_used,
								read: &read,
							},
							operand: &read_operand,
							view: view.is_some() && !standalone,
							take,
							type_name: meta.nominal_name(*id),
							move_only: meta.move_only.contains(id),
							converts,
							requirements: IoRequirements {
								input: &bounds.input,
								output: &bounds.output,
								size: &bounds.size,
							},
						};
						let into_view = || -> Result<Tokens> {
							codegen
								.into_view(&ctx)?
								.ok_or_else(|| anyhow!("specializer {specializer:?} has no into_view"))
						};
						let part = if take {
							into_view().with_context(|| format!("into_view for {:?}", ty.name))?
						} else if let Some(codec) = codec {
							if index == 0 && standalone {
								parts.push(quote!(pub use $(&owned_items);));
							} else if index == 0 {
								parts.push(
									codegen
										.declare(&ctx)
										.with_context(|| format!("declaration of {:?}", ty.name))?,
								);
								if view.is_some_and(|v| v.moves(*id)) {
									parts.push(
										into_view()
											.with_context(|| format!("into_view for {:?}", ty.name))?,
									);
								}
							}
							codegen
								.functions(reg, native, codec, &ctx)
								.with_context(|| format!("{:?} has no codec {codec}", ty.name))?
								.with_context(|| format!("{codec} functions of {:?}", ty.name))?
						} else {
							let module = codegen
								.declare(&ctx)
								.with_context(|| format!("declaration of {:?}", ty.name))?;
							match view {
								Some(v) if v.moves(*id) => {
									let into = into_view()
										.with_context(|| format!("into_view for {:?}", ty.name))?;
									layout::paragraphs([module, into])
								}
								_ => module,
							}
						};
						parts.push(part);
					}
					parts.extend(codec_aliases(&set));
					layout::paragraphs(parts)
				}
				mir::NativeType {
					is_error: true,
					error_generated: false,
					..
				} => quote!(pub type Ty = crate::pds::$(ty.name.item.as_str());),
				mir::NativeType {
					is_error: true,
					nested,
					..
				} => {
					declared = meta.nominal_name(*id).is_some();
					let name = meta.nominal_name(*id).unwrap_or("Ty");
					let members: Vec<(String, Tokens)> = nested
						.iter()
						.map(|member| {
							(
								input[*member].name.item.as_str().to_upper_camel_case(),
								meta.ty(*member),
							)
						})
						.collect();
					let members = &members;
					quote! {
						#[derive(Debug)]
						pub enum $name {
							$(for (v, ty) in members join ($['\r']) => $v($ty),)
						}

						$(for (v, ty) in members join ($['\n']) =>
							impl ::core::convert::From<$ty> for $name {
								fn from(e: $ty) -> Self {
									Self::$v(e)
								}
							}
						)

						impl ::core::fmt::Display for $name {
							fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
								match self {
									$(for (v, _) in members join ($['\r']) => Self::$v(e) => ::core::fmt::Display::fmt(e, f),)
								}
							}
						}

						impl ::core::error::Error for $name {}
					}
				}
				_ => {
					let import = import(
						"crate::pds_native",
						format!("pds_{}", ty.name.readable_name()),
					);
					layout::paragraphs([
						quote! {
							pub use $import::*;
						},
						native_functions(meta, *id, lt, args_param)?,
					])
				}
			}
		};
		let def = match meta.nominal_name(*id) {
			Some(name) if declared && !standalone => {
				layout::paragraphs([def, quote!(pub type Ty$lt = $name$lt;)])
			}
			_ => def,
		};
		if !take {
			exports.insert(*id, declared);
		}
		let def = if meta.guarded.contains(id) && !forward && !take {
			let check = &import("crate::pds::stack", "check").qualified();
			let mut parts = vec![def];
			for codec in codec_set(meta, *id) {
				let meta = &meta.with_codec(codec);
				let io = &meta.io(*id)?;
				let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
				let de_params = if has_args {
					quote!(input: &mut $pinput$lt, $args_param)
				} else {
					quote!(input: &mut $pinput$lt)
				};
				parts.push(quote! {
					pub fn $(codec_suffixed("serialize_guarded", codec))$lt$(&io.ser_generics)(_0: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
						$check()?;
						$(codec_suffixed("serialize", codec))(_0, output)
					}

					pub fn $(codec_suffixed("deserialize_guarded", codec))$lt$(&io.de_generics)($(&de_params)) -> $presult<Ty$lt>$(&io.de_where) {
						$check()?;
						$(codec_suffixed("deserialize", codec))(input$(if has_args => , args))
					}
				});
			}
			layout::paragraphs(parts)
		} else {
			def
		};
		let (krate, located) = meta.located(*id);
		let def = match extras.remove(&(krate, located.to_vec())) {
			Some(extra) => layout::paragraphs(std::iter::once(def).chain(extra)),
			None => def,
		};
		output.insert(
			meta.file(*id, dir),
			super::render(&def).expect("formatting should succeed"),
		);
	}
	mod_files(meta, ids, &exports, &reexports, dir, extras, more, output)
}

fn test_value(meta: &RustMeta, e: &Expr) -> Result<Tokens> {
	Ok(match e {
		Expr::Const(Value::Bytes(b)) => {
			let bytes: Vec<String> = b.iter().map(|b| format!("{b:#04x}")).collect();
			quote!(Vec::<u8>::from([$(bytes.join(", "))]))
		}
		Expr::Const(Value::String(s)) => quote!(String::from($(quoted(s.as_str())))),
		Expr::Const(Value::Bool(b)) => quote!($(b.to_string())),
		Expr::Const(v) => bail!("{v:?} has no type, cast one side of the check"),
		e => lower(meta, e, false)?,
	})
}

pub(crate) fn test_module(
	ctx: &DefinitionRustCtx,
	tests: &[mir::test::Test],
) -> Result<Option<crate::definition::ExtraModule>> {
	if tests.is_empty() || ctx.meta.layout.is_some() {
		return Ok(None);
	}
	let (input, reg) = (ctx.meta.types, ctx.meta.reg);
	let meta = ctx.meta.at(Loc {
		krate: None,
		path: vec!["tests".to_owned()],
	});
	let elab = Elaborator::new(input, reg);
	let lower_value = |e: &Expr| lower(&meta, e, false);
	let requirement = |id: TypeId, codec: Option<&str>, direction| {
		let bounds = meta.requirements_in(id, codec);
		let list = match direction {
			crate::specializer::Direction::Input => bounds.input,
			crate::specializer::Direction::Output => bounds.output,
			crate::specializer::Direction::Size => bounds.size,
		};
		list.first().map(Rust::text)
	};
	let mut fns = Vec::new();
	let mut names = BTreeSet::new();
	for test in tests {
		let base = test
			.path
			.iter()
			.map(|s| naming::escape(&s.as_str().to_snake_case()))
			.collect::<Vec<_>>()
			.join("_");
		let mut name = base.clone();
		let mut n = 2;
		while !names.insert(name.clone()) {
			name = format!("{base}_{n}");
			n += 1;
		}
		let mut body: Vec<Tokens> = Vec::new();
		let mut seen = BTreeSet::new();
		for outcome in mir::test::evaluate(input, reg, test)? {
			let label = outcome.label.as_str();
			let cx = CheckCx {
				requirement: &requirement,
				repr: &meta.repr(),
				elab: &elab,
				names: &meta,
				lower: &lower_value,
				label,
			};
			for call in &outcome.calls {
				if !seen.insert(format!("{:?} {:?} {:?}", call.callee, call.args, call.ty)) {
					continue;
				}
				let Some(function) = reg.function(
					call.callee.library.as_ref().map(Ident::as_str),
					call.callee.name.as_str(),
				) else {
					continue;
				};
				let Some(check) = function
					.rust_check(&cx, call)
					.with_context(|| format!("test({}) {label}: {}", test.name(), call.callee))?
				else {
					continue;
				};
				body.push(check);
			}
			if let mir::test::Verdict::Equal { actual, expected } = &outcome.verdict {
				let actual = test_value(&meta, actual)?;
				let expected = test_value(&meta, expected)?;
				body.push(quote!(assert_eq!($actual, $expected, $(quoted(label)));));
			}
		}
		fns.push(quote! {
			#[test]
			fn $name() {
				$(for b in body join ($['\r']) => $b)
			}
		});
	}
	Ok(Some(crate::definition::ExtraModule {
		namespace: vec![],
		tokens: layout::paragraphs(fns),
		file: Some(crate::definition::ExtraFile {
			name: "tests".to_owned(),
			declaration: quote!(
				#[cfg(test)]
				mod tests;
			),
		}),
	}))
}
