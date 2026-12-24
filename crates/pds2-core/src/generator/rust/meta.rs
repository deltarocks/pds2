use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, anyhow, bail};
use genco::lang::Rust;
use genco::lang::rust::import;
use genco::prelude::*;
use rust::Tokens;

use super::errors::codec_item_name;
use super::expr::{lower, lower_ref};
use super::size::{self, Boxed};
use crate::ast::Ident;
use crate::generator::demand::{Demand, Function};
use crate::generator::common::{self, Inlining, scalar_of};
use crate::generator::layout::Layout as _;
use crate::generator::naming::{self, Case, Modules, Scope};
use crate::generator::recursion;
use crate::generator::requirements::{self, Bounds, Requirements};
use crate::generator::split::{Layout, Split};
use crate::generator::views;
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, TypeKind, TypeMap};
use crate::specializer::{
	Direction, IoRequirements, LowerCx, Names, Registry, RustBacking, RustCx, RustDefault, RustRepr,
	RustShared, RustSignature, RustView, Scalar, StructCodegen, ViewPolicy, Wire, repr_name,
};

#[derive(Clone)]
pub(super) enum Mode {
	Owned,
	View(Rc<views::ViewSet>),
	OwnedInView,
}

pub(super) struct MemberNames {
	pub(super) fields: Scope,
	pub(super) variants: Scope,
	pub(super) types: Scope,
	pub(super) args: Scope,
}

fn member_names(
	types: &TypeMap,
	reg: &Registry,
	modules: &Modules,
) -> Result<BTreeMap<TypeId, MemberNames>> {
	let mut out = BTreeMap::new();
	for (id, def) in &types.0 {
		let members = match &def.kind {
			TypeKind::Native(n) => reg.members_of(types, *id, n),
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
pub(super) struct Loc {
	pub(super) krate: Option<usize>,
	pub(super) path: Vec<String>,
}

impl Loc {
	pub(super) fn view(mut self) -> Self {
		self.path.insert(0, "view".to_owned());
		self
	}
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Owned {
	Default,
	Shared,
}

impl Owned {
	pub(super) fn name(self) -> String {
		match self {
			Self::Default => repr_name::<RustDefault>(),
			Self::Shared => repr_name::<RustShared>(),
		}
	}
}

#[derive(Clone)]
pub(super) struct RustMeta<'a> {
	pub(super) raw_names: Rc<BTreeMap<TypeId, String>>,
	pub(super) modules: Rc<Modules>,
	pub(super) members: Rc<BTreeMap<TypeId, MemberNames>>,
	pub(super) here: Rc<Loc>,
	pub(super) layout: Option<Rc<Layout>>,
	pub(super) deps: Rc<RefCell<BTreeMap<usize, BTreeSet<usize>>>>,
	pub(super) types: &'a TypeMap,
	pub(super) reg: &'a Registry,
	pub(super) boxed: Rc<Boxed>,
	pub(super) guarded: Rc<BTreeSet<TypeId>>,
	pub(super) move_only: Rc<BTreeSet<TypeId>>,
	pub(super) inlining: Rc<Inlining>,
	pub(super) mode: Mode,
	pub(super) owned: Owned,
	pub(super) codecs: Rc<common::Codecs>,
	pub(super) requirements: Rc<Requirements<'a, Rust>>,
	pub(super) codec: Option<Rc<str>>,
	pub(super) within: Option<TypeId>,
	pub(super) calls: Option<&'a RustCalls<'a>>,
	pub(super) demand: Rc<Demand>,
}

pub type RustCalls<'a> = dyn Fn(&mir::Callee, &[Expr], TypeId) -> Result<Tokens> + 'a;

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
	pub(super) fn new(source: &'a TypeMap, reg: &'a Registry, split: Option<&Split>) -> Result<Self> {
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
		let requirements = match owned {
			Owned::Default => requirements::analyze::<RustDefault>(source, reg, &codecs)?,
			Owned::Shared => requirements::analyze::<RustShared>(source, reg, &codecs)?,
		};
		let meta = Self {
			raw_names: Rc::new(common::raw_names(source)),
			members: Rc::new(member_names(source, reg, &modules)?),
			modules: Rc::new(modules),
			here: Rc::default(),
			layout: layout.map(Rc::new),
			deps: Rc::default(),
			types: source,
			reg,
			boxed: Rc::new(size::boxed(source, reg)?),
			guarded: Rc::new(recursion::guarded(source, reg)?),
			move_only: Rc::new(move_only(source, reg, owned)?),
			inlining: Rc::default(),
			mode: Mode::Owned,
			owned,
			codecs: Rc::new(codecs),
			requirements: Rc::new(requirements),
			codec: None,
			within: None,
			calls: None,
			demand: Rc::default(),
		};
		meta.carried(&owned.name())?;
		Ok(meta)
	}
	pub(super) fn with_view(
		&self,
		set: Rc<views::ViewSet>,
		codecs: common::Codecs,
		requirements: Requirements<'a, Rust>,
	) -> Result<Self> {
		let meta = Self {
			mode: Mode::View(set),
			codecs: Rc::new(codecs),
			requirements: Rc::new(requirements),
			inlining: Rc::default(),
			..self.clone()
		};
		meta.carried(&repr_name::<RustView>())?;
		Ok(meta)
	}
	fn carried(&self, repr: &str) -> Result<()> {
		let mut required: Vec<_> = self.requirements.required().collect();
		required.sort_by_key(|(_, _, direction)| *direction != Direction::Size);
		for (id, codec, direction) in required {
			let carries = self
				.reg
				.rust_codec_io(repr, codec)
				.is_some_and(|io| io.backing.is_some());
			if carries {
				continue;
			}
			let bounds = self
				.requirements
				.list(id, Some(codec), direction, self, &declared_bound);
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
	pub(super) fn within(&self, id: TypeId) -> Self {
		Self {
			within: Some(id),
			..self.at(self.home(id))
		}
	}
	fn hands_plain(&self, callee: TypeId, direction: Direction) -> bool {
		let requires = |id| {
			let codec = self.codecs.codec_for(id, self.codec.as_deref());
			self.requirements.has(id, codec, direction)
		};
		let borrowed = || {
			let io = self.reg.rust_codec_io(&self.repr(), self.codec.as_deref()?)?;
			Some(matches!(io.backing?, RustBacking::Borrowed { .. }))
		};
		self.within.is_some_and(requires) && !requires(callee) && borrowed() == Some(true)
	}
	pub(super) fn at(&self, here: Loc) -> Self {
		Self {
			here: Rc::new(here),
			inlining: Rc::default(),
			..self.clone()
		}
	}
	pub(super) fn located(&self, id: TypeId) -> (Option<usize>, &[naming::Module]) {
		let path = self.modules.path(id);
		match &self.layout {
			None => (None, path),
			Some(l) if l.strip.contains(&id) => (Some(l.of[&id]), &path[1..]),
			Some(l) => (Some(l.of[&id]), path),
		}
	}
	pub(super) fn owned_module(&self, id: TypeId) -> Loc {
		let (krate, path) = self.located(id);
		Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		}
	}
	pub(super) fn view_module(&self, id: TypeId) -> Loc {
		self.owned_module(id).view()
	}
	pub(super) fn home(&self, id: TypeId) -> Loc {
		match self.mode {
			Mode::Owned => self.owned_module(id),
			_ => self.view_module(id),
		}
	}
	pub(super) fn file(&self, id: TypeId, dir: &str) -> std::path::PathBuf {
		let (krate, path) = self.located(id);
		let stems: Vec<&str> = path.iter().map(|m| m.stem.as_str()).collect();
		self.dir_file(krate, &format!("{dir}{}.rs", stems.join("/")))
	}
	pub(super) fn dir_file(&self, krate: Option<usize>, file: &str) -> std::path::PathBuf {
		match (krate, &self.layout) {
			(Some(k), Some(l)) => l.crates[k].file(file),
			_ => file.into(),
		}
	}
	pub(super) fn rel(&self, to: &Loc) -> String {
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
	pub(super) fn path_to(&self, module: &Loc, item: &str) -> Tokens {
		quote!($(format!("{}::{item}", self.rel(module))))
	}
	fn members_of(&self, owner: TypeId) -> &MemberNames {
		let id = common::resolve_alias(self.types, owner);
		&self.members[&id]
	}
	pub(super) fn view(&self) -> Option<&views::ViewSet> {
		match &self.mode {
			Mode::View(v) => Some(v),
			_ => None,
		}
	}
	pub(super) fn owned_meta(&self) -> Self {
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
		self.inlining
			.try_inline(type_id, || codegen.inline_ty(type_id, native, self))
	}
	pub(super) fn wire(&self, type_id: TypeId) -> Wire {
		crate::mir::domain::wire(self.types, self.reg, type_id).unwrap_or(Wire::Bytes)
	}
	pub(super) fn requirements(&self, type_id: TypeId) -> Bounds<Rust> {
		self.requirements_in(type_id, self.codec.as_deref())
	}
	pub(super) fn requirements_in(&self, type_id: TypeId, codec: Option<&str>) -> Bounds<Rust> {
		let codec = self.codecs.codec_for(type_id, codec);
		self.requirements
			.of(type_id, codec, self, &declared_bound)
	}
	pub(super) fn io(&self, type_id: TypeId, borrows: bool) -> Result<RustSignature> {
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
			borrows,
		))
	}
	fn codec_item(&self, item: &str) -> Tokens {
		let Some(codec) = self.codec.as_deref() else {
			return quote!($(import("crate::pds", item)));
		};
		let root = Loc {
			krate: self.layout.as_ref().map(|_| crate::generator::split::ROOT),
			path: vec![],
		};
		quote!($(self.rel(&root))::$(codec_item_name(codec, item)))
	}
	pub(super) fn name_str(&self, type_id: TypeId) -> String {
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
	pub(super) fn imported(&self, type_id: TypeId, ty: impl AsRef<str>) -> Tokens {
		assert!(type_id.is_valid());
		let module = match &self.mode {
			Mode::View(v) if !v.same(type_id) || v.standalone.contains(&type_id) => {
				self.view_module(type_id)
			}
			_ => self.owned_module(type_id),
		};
		let view = match &self.mode {
			Mode::View(v) => !v.same(type_id) || v.standalone.contains(&type_id),
			_ => false,
		};
		self.referred(type_id, view, self.item_path(type_id, module, ty.as_ref()), ty.as_ref())
	}
	fn referred(&self, id: TypeId, view: bool, path: Tokens, item: &str) -> Tokens {
		if !self.demand.is_final() {
			self.demand.refer(Rust::text(&path), self.function(id, view, item));
		}
		path
	}
	/// A function of the type which `id` stands for.
	pub(super) fn function(&self, mut id: TypeId, view: bool, name: &str) -> Function {
		while let Some(target) = self.reexported(id) {
			id = target;
		}
		Function {
			view,
			id,
			name: name.to_owned(),
		}
	}
	/// The type whose module an alias is another name of.
	pub(super) fn reexported(&self, id: TypeId) -> Option<TypeId> {
		let ty = &self.types[id];
		match &ty.kind {
			TypeKind::Alias(target)
				if ty.params.is_empty()
					&& target.args.is_empty()
					&& !self.guarded.contains(&id)
					&& !ty.nominal =>
			{
				Some(target.target)
			}
			_ => None,
		}
	}
	/// If a function of the module being generated is.
	pub(super) fn wants(&self, id: TypeId, name: &str) -> bool {
		self.demand.wants(&self.function(id, self.view().is_some(), name))
	}
	pub(super) fn owned_path(&self, type_id: TypeId, item: &str) -> Tokens {
		self.referred(type_id, false, self.item_path(type_id, self.owned_module(type_id), item), item)
	}
	pub(super) fn nominal_name(&self, type_id: TypeId) -> Option<&str> {
		let ty = self.modules.path(type_id).last()?.ty.as_deref()?;
		naming::nominal(ty).then_some(ty)
	}
	pub(super) fn ty(&self, type_id: TypeId) -> Tokens {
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
	pub(super) fn virt(&self, type_id: TypeId, field: Ident) -> Tokens {
		self.imported(type_id, format!("virtual_{}", field.as_str()))
	}
	pub(super) fn args(&self, type_id: TypeId) -> Tokens {
		self.imported(type_id, "Args")
	}
	pub(super) fn repr(&self) -> String {
		match self.mode {
			Mode::View(_) => repr_name::<RustView>(),
			_ => self.owned.name(),
		}
	}
	pub(super) fn with_codec(&self, codec: Option<&str>) -> Self {
		Self {
			codec: codec.map(Rc::from),
			..self.clone()
		}
	}
	fn codec_name(&self, type_id: TypeId, name: &str, codec: Option<&str>) -> String {
		match self.codecs.codec_for(type_id, codec) {
			Some(c) => format!("{name}_{c}"),
			None => name.to_owned(),
		}
	}
	fn codec_fn(&self, type_id: TypeId, name: &str, codec: Option<&str>) -> Tokens {
		self.imported(type_id, self.codec_name(type_id, name, codec))
	}
	pub(super) fn serialize(&self, type_id: TypeId) -> Tokens {
		let function = self.codec_fn(
			type_id,
			&self.entry(type_id, "serialize"),
			self.codec.as_deref(),
		);
		if !self.hands_plain(type_id, Direction::Output) {
			return function;
		}
		quote!($(import("crate::pds", "plain_output"))($function))
	}
	pub(super) fn deserialize(&self, type_id: TypeId) -> Tokens {
		let function = self.codec_fn(
			type_id,
			&self.entry(type_id, "deserialize"),
			self.codec.as_deref(),
		);
		if !self.hands_plain(type_id, Direction::Input) {
			return function;
		}
		let plain = match self.types[type_id].params.is_empty() {
			true => import("crate::pds", "plain"),
			false => import("crate::pds", "plain_with"),
		};
		quote!($plain($function))
	}
	fn entry(&self, type_id: TypeId, name: &str) -> String {
		if self.guarded.contains(&type_id) {
			format!("{name}_guarded")
		} else {
			name.to_owned()
		}
	}
	pub(super) fn size_of(&self, type_id: TypeId) -> Tokens {
		self.codec_fn(type_id, "size_of", self.codec.as_deref())
	}
	pub(super) fn boxed_slot(&self, owner: TypeId, slot: &Ident) -> bool {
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
	pub(super) fn copy(&self, id: TypeId) -> bool {
		id.is_valid()
			&& scalar_of(self.types, id).is_some_and(|s| s.is_number() || s == Scalar::Bool)
	}
}

pub struct RustNames<'a>(pub(super) RustMeta<'a>);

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
	pub fn requirements(&self, id: TypeId, direction: Direction) -> Vec<Tokens> {
		let codec = self.0.codecs.codec_for(id, self.0.codec.as_deref());
		self.0
			.requirements
			.list(id, codec, direction, &self.0, &declared_bound)
	}
	pub fn with_calls<'b>(&'b self, calls: &'b RustCalls<'b>) -> RustNames<'b> {
		RustNames(RustMeta {
			calls: Some(calls),
			..self.0.clone()
		})
	}
	pub fn lower(&self, expr: &Expr) -> Result<Tokens> {
		lower(&self.0, expr, false)
	}
	pub fn lower_ref(&self, expr: &Expr) -> Result<Tokens> {
		lower_ref(&self.0, expr)
	}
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
	fn define(&self, name: &str, function: Tokens) -> Tokens {
		let Some(id) = self.within else {
			return function;
		};
		let key = self.function(id, self.view().is_some(), name);
		if self.demand.is_final() {
			return match self.demand.wants(&key) {
				true => function,
				false => Tokens::new(),
			};
		}
		self.demand.define(&key, &Rust::text(&function));
		Tokens::new()
	}
	fn from_ir(&self, id: TypeId, codec: &str) -> bool {
		let id = common::resolve_alias(self.types, id);
		let TypeKind::Native(native) = &self.types[id].kind else {
			return false;
		};
		(Represented::of(self.reg, native, self.view().is_some(), self.owned))
			.is_some_and(|codegen| codegen.from_ir(self.reg, native, codec))
	}
	fn requires(&self, id: TypeId, direction: Direction) -> bool {
		let codec = self.codecs.codec_for(id, self.codec.as_deref());
		self.requirements.has(id, codec, direction)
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
		common::resolved_scalar_of(self.types, self.reg, id)
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		self.imported(id, name)
	}
	fn owned(&self, id: TypeId) -> Tokens {
		self.owned_path(id, "Ty")
	}
	fn owned_item(&self, id: TypeId, name: &str) -> Tokens {
		self.owned_path(id, name)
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

pub(crate) enum Represented<'r> {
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
	pub(crate) fn of(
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
	pub(super) fn nominal(&self) -> bool {
		represented!(self, c => c.nominal())
	}
	pub(super) fn declare(&self, ctx: &RustCx) -> Result<Tokens> {
		represented!(self, c => c.declare(ctx))
	}
	pub(super) fn into_view(&self, ctx: &RustCx) -> Result<Option<Tokens>> {
		represented!(self, c => c.into_view(ctx))
	}
	pub(super) fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<Tokens> {
		represented!(self, c => c.inline_ty(id, native, names))
	}
	pub(super) fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		represented!(self, codegen => codegen.construct(cx, id, native, c))
	}
	pub(super) fn cast(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		value: Tokens,
		to: TypeId,
	) -> Result<Tokens> {
		represented!(self, c => c.cast(cx, id, native, value, to))
	}
	pub(super) fn value_traits(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.value_traits(native))
	}
	pub(crate) fn view_policy(&self) -> ViewPolicy {
		represented!(self, c => c.view_policy())
	}
	pub(crate) fn view_borrows(&self, types: &TypeMap, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_borrows(types, native))
	}
	pub(crate) fn view_take(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_take(native))
	}
	pub(crate) fn view_heap(&self, native: &mir::NativeType) -> bool {
		represented!(self, c => c.view_heap(native))
	}
	pub(crate) fn view_moves(&self) -> bool {
		represented!(self, c => c.view_moves())
	}
	fn from_ir(&self, reg: &Registry, native: &mir::NativeType, codec: &str) -> bool {
		fn of<R: RustRepr>(reg: &Registry, native: &mir::NativeType, codec: &str) -> bool {
			(reg.functions_as::<R>(native).iter()).any(|(name, f)| *name == codec && f.from_ir())
		}
		match self {
			Self::Default(_) => of::<RustDefault>(reg, native, codec),
			Self::Shared(_) => of::<RustShared>(reg, native, codec),
			Self::View(_) => of::<RustView>(reg, native, codec),
		}
	}
	pub(super) fn functions(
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
