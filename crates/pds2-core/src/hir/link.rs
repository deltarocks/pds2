use std::collections::{BTreeMap, HashMap, HashSet};

use anyhow::{Context as _, Result, bail};
use heck::ToUpperCamelCase;

use crate::ast::{Ident, Path};
use crate::definition::DefinitionUse;
use crate::hir::{
	Expr, Namespace, NamespaceItem, Reference, ReferenceKind, Type, TypeId, TypeKind,
};
use crate::module::{ImportName, ModuleSpec};
use crate::specializer::Registry;

pub struct Module {
	pub spec: ModuleSpec,
	pub user: bool,
	pub ns: Namespace,
	pub imports: Vec<(usize, Vec<ImportName>)>,
	pub definitions: Vec<DefinitionUse>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
	Type,
	Opaque,
	Overloads,
	Namespace,
	Function,
	Registered,
}

impl Kind {
	fn describe(self) -> &'static str {
		match self {
			Kind::Type | Kind::Opaque => "item",
			Kind::Overloads => "overloaded native",
			Kind::Namespace => "namespace",
			Kind::Function => "fn",
			Kind::Registered => "function",
		}
	}
	fn is_type(self) -> bool {
		matches!(self, Kind::Type | Kind::Opaque | Kind::Overloads)
	}
	fn is_callable(self) -> bool {
		self.is_type() || matches!(self, Kind::Function | Kind::Registered)
	}
}

type Decls = HashMap<Vec<Ident>, Kind>;

fn type_kind(t: &Type) -> Kind {
	match &t.kind {
		TypeKind::Native(n) if n.specializer.is_none() => Kind::Opaque,
		_ => Kind::Type,
	}
}

fn declare(ns: &Namespace, path: &mut Vec<Ident>, out: &mut Decls) {
	for name in ns.functions.keys() {
		path.push(name.clone());
		out.insert(path.clone(), Kind::Function);
		path.pop();
	}
	for (name, item) in &ns.items {
		path.push(name.clone());
		match item {
			NamespaceItem::Inner(inner) => {
				let kind = match inner.overload_set() {
					Some(_) => Kind::Overloads,
					None => Kind::Namespace,
				};
				out.insert(path.clone(), kind);
				declare(inner, path, out);
			}
			NamespaceItem::Type(t) => {
				out.insert(path.clone(), type_kind(t));
			}
		}
		path.pop();
	}
}

fn show(path: &[Ident]) -> String {
	path.iter()
		.map(Ident::as_str)
		.collect::<Vec<_>>()
		.join("::")
}

fn segments(path: &Path) -> Vec<Ident> {
	path.path
		.iter()
		.cloned()
		.chain([path.item.clone()])
		.collect()
}

fn library_call(merged: &[Ident]) -> Path {
	let [library, name] = merged else {
		unreachable!("library functions merge to `library::name`");
	};
	Path {
		absolute: false,
		path: vec![library.clone()],
		item: name.clone(),
	}
}

fn builtin(path: &Path) -> bool {
	!path.absolute && path.path.is_empty() && path.item.as_str() == crate::specializer::expr::CONCAT
}

fn absolute(segments: &[Ident]) -> Path {
	let (item, path) = segments.split_last().expect("paths have an item");
	Path {
		absolute: true,
		path: path.to_vec(),
		item: item.clone(),
	}
}

#[derive(Default)]
struct Claims {
	names: HashMap<Ident, (usize, Kind)>,
	inner: HashMap<Ident, Claims>,
}

struct Linker<'r> {
	specs: Vec<ModuleSpec>,
	user: Vec<bool>,
	library_items: HashSet<Vec<Ident>>,
	library_namespaces: HashSet<Vec<Ident>>,
	opaque: Vec<Collision>,
	decls: Vec<Decls>,
	bindings: Vec<HashMap<Ident, (usize, Vec<Ident>)>>,
	merged: HashMap<(usize, Vec<Ident>), Vec<Ident>>,
	renamed: Vec<Vec<(Vec<Ident>, Vec<Ident>)>>,
	reg: &'r Registry,
}

impl Linker<'_> {
	fn bind(&mut self, module: usize, imports: &[(usize, Vec<ImportName>)]) -> Result<()> {
		let mut bound = HashMap::new();
		for (target, names) in imports {
			for name in names {
				let path = segments(&name.path);
				if !self.decls[*target].contains_key(&path) {
					bail!("{} does not declare `{}`", self.specs[*target], show(&path));
				}
				let same = bound.get(&name.local) == Some(&(*target, path.clone()));
				if same {
					continue;
				}
				if self.decls[module].contains_key(std::slice::from_ref(&name.local))
					|| bound.contains_key(&name.local)
				{
					bail!(
						"`{}` is already defined in {}",
						name.local.as_str(),
						self.specs[module]
					);
				}
				bound.insert(name.local.clone(), (*target, path));
			}
		}
		self.bindings[module] = bound;
		Ok(())
	}

	fn claim(
		&mut self,
		module: usize,
		ns: &Namespace,
		path: &mut Vec<Ident>,
		merged: &mut Vec<Ident>,
		claims: &mut Claims,
	) -> Result<()> {
		for name in ns.functions.keys() {
			self.place(module, name, Kind::Function, path, merged, claims)?;
		}
		for (name, item) in &ns.items {
			match item {
				NamespaceItem::Inner(inner) if inner.overload_set().is_some() => {
					let at = self.place(module, name, Kind::Overloads, path, merged, claims)?;
					path.push(name.clone());
					for variant in inner.items.keys() {
						let mut own = path.clone();
						own.push(variant.clone());
						let mut to = at.clone();
						to.push(variant.clone());
						self.merged.insert((module, own), to);
					}
					path.pop();
				}
				NamespaceItem::Inner(inner) => {
					path.push(name.clone());
					match claims.names.get(name) {
						None => {
							claims.names.insert(name.clone(), (module, Kind::Namespace));
							if !self.user[module] {
								let mut at = merged.clone();
								at.push(name.clone());
								self.library_namespaces.insert(at);
							}
						}
						Some((_, Kind::Namespace)) => {}
						Some((other, kind)) => bail!(
							"namespace {} of {} collides with {} {} of {}",
							show(path),
							self.specs[module],
							kind.describe(),
							show(path),
							self.specs[*other]
						),
					}
					merged.push(name.clone());
					self.merged.insert((module, path.clone()), merged.clone());
					let inner_claims = claims.inner.entry(name.clone()).or_default();
					self.claim(module, inner, path, merged, inner_claims)?;
					merged.pop();
					path.pop();
				}
				NamespaceItem::Type(t) => {
					self.place(module, name, type_kind(t), path, merged, claims)?;
				}
			}
		}
		Ok(())
	}

	fn place(
		&mut self,
		module: usize,
		name: &Ident,
		kind: Kind,
		path: &[Ident],
		merged: &[Ident],
		claims: &mut Claims,
	) -> Result<Vec<Ident>> {
		let mut own = path.to_vec();
		own.push(name.clone());
		let mut collided_opaque = None;
		let chosen = match claims.names.get(name) {
			None => name.clone(),
			Some((other, other_kind)) => {
				if *other_kind == Kind::Namespace {
					bail!(
						"{} {} of {} collides with namespace {} of {}",
						kind.describe(),
						show(&own),
						self.specs[module],
						show(&own),
						self.specs[*other]
					);
				}
				let opaque = kind == Kind::Opaque || *other_kind == Kind::Opaque;
				let other = *other;
				let suffix = self.specs[module].stem().to_upper_camel_case();
				let base = format!("{}{suffix}", name.as_str());
				let mut candidate = Ident::new(&base);
				let mut n = 2;
				while claims.names.contains_key(&candidate) {
					candidate = Ident::new(&format!("{base}_{n}"));
					n += 1;
				}
				if opaque {
					collided_opaque = Some(other);
				}
				candidate
			}
		};
		claims.names.insert(chosen.clone(), (module, kind));
		let mut to = merged.to_vec();
		to.push(chosen.clone());
		if !self.user[module] {
			self.library_items.insert(to.clone());
		}
		if &chosen != name {
			if let Some(other) = collided_opaque {
				let mut first = merged.to_vec();
				first.push(name.clone());
				self.opaque.push(Collision {
					first,
					second: to.clone(),
					declared: show(&own),
					specs: (self.specs[other].clone(), self.specs[module].clone()),
				});
			}
			self.renamed[module].push((own.clone(), to.clone()));
		}
		self.merged.insert((module, own), to.clone());
		Ok(to)
	}

	fn lookup(
		&self,
		module: usize,
		current: &[Ident],
		path: &Path,
		accept: fn(Kind) -> bool,
	) -> Option<(Vec<Ident>, Kind)> {
		let tail = segments(path);
		let own = |candidate: &[Ident]| {
			self.decls[module]
				.get(candidate)
				.copied()
				.filter(|k| accept(*k))
		};
		let found = if path.absolute {
			own(&tail).map(|k| (tail.clone(), k))
		} else {
			(0..=current.len()).rev().find_map(|k| {
				let mut candidate = current[..k].to_vec();
				candidate.extend(tail.iter().cloned());
				own(&candidate).map(|kind| (candidate, kind))
			})
		};
		let (target, found, kind) = match found {
			Some((found, kind)) => (module, found, kind),
			None => {
				let (first, rest) = tail.split_first().expect("paths have an item");
				let (target, base) = self.bindings[module].get(first)?;
				let mut candidate = base.clone();
				candidate.extend(rest.iter().cloned());
				let kind = self.decls[*target]
					.get(&candidate)
					.copied()
					.filter(|k| accept(*k))?;
				(*target, candidate, kind)
			}
		};
		let merged = self.merged.get(&(target, found)).cloned()?;
		Some((merged, kind))
	}
}

struct Scope<'s> {
	module: usize,
	current: &'s [Ident],
	generics: HashSet<Ident>,
	hygienic: bool,
}

fn cast_path(ty: &mut TypeKind) -> Option<&mut Path> {
	match ty {
		TypeKind::Reference(Reference {
			ty: ReferenceKind::Path(path),
			variant: None,
			args,
			types,
			body,
		}) if args.is_empty() && types.is_empty() && body.is_empty() => Some(path),
		_ => None,
	}
}

impl Linker<'_> {
	fn generic(&self, path: &Path, scope: &Scope) -> bool {
		path.simple_name()
			.is_some_and(|n| scope.generics.contains(&n))
	}

	fn exporters(&self, path: &Path) -> Vec<String> {
		let Some(name) = path.simple_name() else {
			return Vec::new();
		};
		self.reg
			.libraries()
			.filter(|l| self.reg.function(Some(l), name.as_str()).is_some())
			.map(|l| format!("specializer:{l}"))
			.collect()
	}

	fn exported(&self, path: &Path) -> bool {
		!self.exporters(path).is_empty()
	}

	fn uncallable(&self, path: &Path, args: usize) -> String {
		let libraries = self.exporters(path);
		let hint = match libraries.as_slice() {
			[] => String::new(),
			l => format!(", import it from {}", l.join(" or ")),
		};
		format!("`{path:?}(...)` with {args} values is not a declared or imported function{hint}")
	}

	fn type_path(&self, path: &mut Path, scope: &Scope) -> Result<()> {
		if self.generic(path, scope) {
			return Ok(());
		}
		match self.lookup(scope.module, scope.current, path, Kind::is_type) {
			Some((merged, _)) => *path = absolute(&merged),
			None => bail!("path not found: {path:?}"),
		}
		Ok(())
	}

	fn type_kind(&self, t: &mut TypeKind, scope: &Scope) -> Result<()> {
		match t {
			TypeKind::Reference(r) => {
				if let ReferenceKind::Path(path) = &mut r.ty {
					self.type_path(path, scope)?;
				}
				for (_, a) in r.args.iter_mut() {
					self.expr(a, scope)?;
				}
				for t in r.types.values_mut() {
					self.type_kind(t, scope)?;
				}
				for f in r.body.iter_mut() {
					for a in f.args.values_mut() {
						self.expr(a, scope)?;
					}
					if let Some(t) = &mut f.ty {
						self.type_kind(t, scope)?;
					}
				}
			}
			TypeKind::Native(n) => {
				for (_, t) in n
					.virtual_fields
					.iter_mut()
					.chain(n.fields.iter_mut())
					.chain(n.specialization.iter_mut())
					.chain(n.arg_types.iter_mut())
				{
					self.type_kind(t, scope)?;
				}
				for (_, t) in n.throws.iter_mut() {
					self.type_kind(t, scope)?;
				}
				for t in n.nested.iter_mut() {
					self.type_kind(t, scope)?;
				}
				for (_, e) in n.ref_args.iter_mut() {
					self.expr(e, scope)?;
				}
				for f in n.body.iter_mut() {
					for a in f.args.values_mut() {
						self.expr(a, scope)?;
					}
					if let Some(t) = &mut f.ty {
						self.type_kind(t, scope)?;
					}
				}
				if let Some(decl) = &mut n.accepts_body {
					for t in decl.default_types_mut() {
						self.type_kind(t, scope)?;
					}
				}
			}
		}
		Ok(())
	}

	fn expr(&self, e: &mut Expr, scope: &Scope) -> Result<()> {
		match e {
			Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_) => {}
			Expr::Match(scrutinee, arms) => {
				self.expr(scrutinee, scope)?;
				for (_, rhs) in arms {
					self.expr(rhs, scope)?;
				}
			}
			Expr::Binary(_, a, b) => {
				self.expr(a, scope)?;
				self.expr(b, scope)?;
			}
			Expr::Record(fields) => {
				for (_, e) in fields {
					self.expr(e, scope)?;
				}
			}
			Expr::List(items) => {
				for e in items {
					self.expr(e, scope)?;
				}
			}
			Expr::Typed(e, t) => {
				self.expr(e, scope)?;
				self.type_kind(t, scope)?;
			}
			Expr::Call(path, args) => {
				for e in args.iter_mut() {
					self.expr(e, scope)?;
				}
				match self.lookup(scope.module, scope.current, path, Kind::is_callable) {
					Some((merged, Kind::Function)) => *path = absolute(&merged),
					Some((merged, Kind::Registered)) => *path = library_call(&merged),
					_ if builtin(path) => {}
					_ => bail!(self.uncallable(path, args.len())),
				}
			}
			Expr::Cast(operand, ty) => {
				self.expr(operand, scope)?;
				let Some(path) = cast_path(ty) else {
					return self.type_kind(ty, scope);
				};
				if self.generic(path, scope) {
					return Ok(());
				}
				match self.lookup(scope.module, scope.current, path, Kind::is_callable) {
					Some((merged, Kind::Function)) => *path = absolute(&merged),
					Some((merged, Kind::Registered)) => {
						let operand = std::mem::replace(operand.as_mut(), Expr::List(vec![]));
						*e = Expr::Call(library_call(&merged), vec![operand]);
					}
					Some((merged, _)) => *path = absolute(&merged),
					None if self.exported(path) => bail!(self.uncallable(path, 1)),
					None if scope.hygienic => bail!("{path:?} is not a type or function"),
					None => bail!("path not found: {path:?}"),
				}
			}
		}
		Ok(())
	}

	fn ty(&self, t: &mut Type, module: usize, current: &[Ident]) -> Result<()> {
		let scope = Scope {
			module,
			current,
			generics: t.types.keys().cloned().collect(),
			hygienic: false,
		};
		for t in t.types.values_mut().flatten() {
			self.type_kind(t, &scope)?;
		}
		for t in t.param_types.values_mut() {
			self.type_kind(t, &scope)?;
		}
		self.type_kind(&mut t.kind, &scope)
	}

	fn namespace(&self, ns: &mut Namespace, module: usize, path: &mut Vec<Ident>) -> Result<()> {
		for (name, f) in ns.functions.iter_mut() {
			let scope = Scope {
				module,
				current: path,
				generics: HashSet::new(),
				hygienic: true,
			};
			(|| -> Result<()> {
				for (_, t) in f.params.iter_mut() {
					if let Some(t) = t {
						self.type_kind(t, &scope)?;
					}
				}
				self.expr(&mut f.body, &scope)
			})()
			.with_context(|| format!("fn {name:?}"))?;
		}
		for (name, item) in ns.items.iter_mut() {
			match item {
				NamespaceItem::Inner(inner) => {
					path.push(name.clone());
					let done = self.namespace(inner, module, path);
					path.pop();
					done.with_context(|| format!("namespace({name:?})"))?;
				}
				NamespaceItem::Type(t) => self
					.ty(t, module, path)
					.with_context(|| format!("def({name:?})"))?,
			}
		}
		Ok(())
	}

	fn insert(&self, dst: &mut Namespace, src: Namespace, module: usize, path: &mut Vec<Ident>) {
		let merged_name = |path: &[Ident]| {
			self.merged[&(module, path.to_vec())]
				.last()
				.expect("merged paths have an item")
				.clone()
		};
		for (name, f) in src.functions {
			path.push(name);
			dst.functions.insert(merged_name(path), f);
			path.pop();
		}
		for (name, item) in src.items {
			path.push(name);
			let to = merged_name(path);
			match item {
				NamespaceItem::Inner(inner) if inner.overload_set().is_none() => {
					let entry = dst.items.entry(to).or_insert_with(|| {
						NamespaceItem::Inner(Namespace {
							items: BTreeMap::new(),
							functions: BTreeMap::new(),
							overloads: inner.overloads,
							outputs: Default::default(),
						})
					});
					let NamespaceItem::Inner(entry) = entry else {
						unreachable!("namespaces never collide with items after claiming");
					};
					self.insert(entry, inner, module, path);
				}
				item => {
					dst.items.insert(to, item);
				}
			}
			path.pop();
		}
	}
}

fn output_root(item: &mut NamespaceItem, root: &crate::hir::OutputRoot) {
	match item {
		NamespaceItem::Inner(ns) => {
			for item in ns.items.values_mut() {
				output_root(item, root);
			}
		}
		NamespaceItem::Type(t) => {
			if root.namespace
				&& (!t.types.is_empty() || matches!(t.kind, TypeKind::Native(_)))
			{
				return;
			}
			if let Some(native) = &root.models {
				t.models.push(native.clone());
				t.export = true;
				return;
			}
			let codecs = t.reprs.entry(root.repr.clone()).or_default();
			if !codecs.contains(&root.codec) {
				codecs.push(root.codec.clone());
			}
			t.export = true;
		}
	}
}

fn tag_library(ns: &mut Namespace, library: &Ident) {
	for item in ns.items.values_mut() {
		match item {
			NamespaceItem::Inner(inner) => tag_library(inner, library),
			NamespaceItem::Type(t) => {
				if let TypeKind::Native(n) = &mut t.kind
					&& n.library.is_none()
				{
					n.library = Some(library.clone());
				}
			}
		}
	}
}

fn check_libraries(ns: &Namespace, reg: &Registry, at: &str) -> Result<()> {
	for (name, item) in &ns.items {
		let path = match (ns.overloads, at) {
			(true, _) => at.to_owned(),
			(false, "") => name.as_str().to_owned(),
			(false, at) => format!("{at}::{}", name.as_str()),
		};
		let native = match item {
			NamespaceItem::Inner(inner) => {
				check_libraries(inner, reg, &path)?;
				continue;
			}
			NamespaceItem::Type(Type {
				kind: TypeKind::Native(n),
				..
			}) => n,
			NamespaceItem::Type(_) => continue,
		};
		for (repr, codec) in native.requirements.keys() {
			if native.specializer.is_some() {
				bail!("{path}: a native with a specializer gets its requirements from the library");
			}
			let known = reg.repr_codecs(repr.as_str());
			if !known.contains(&codec.as_str()) {
				bail!(
					"repr {:?} has no codec {:?}, it has {known:?}",
					repr,
					codec.as_str()
				);
			}
		}
		let encoding = native
			.attrs
			.get(&Ident::new("encoding"))
			.and_then(|v| v.first());
		for (attr, value) in [
			("specializer", native.specializer.as_ref()),
			("encoding", encoding),
		] {
			let Some(value) = value else {
				continue;
			};
			let value = value.as_str();
			let has = |library: &str| match attr {
				"encoding" => reg.has_encoder_in(Some(library), value),
				_ => reg.has_specializer_in(library, value),
			};
			let Some(library) = &native.library else {
				let having: Vec<&str> = reg.libraries().filter(|l| has(l)).collect();
				bail!(
					"{}: `@{attr} {value}` names no library, write `@{attr} <library>::{value}`{}",
					path,
					match having.as_slice() {
						[] => String::new(),
						having => format!(", libraries with it: {}", having.join(", ")),
					}
				);
			};
			let library = library.as_str();
			if !reg.libraries().any(|l| l == library) {
				bail!(
					"{}: no specializer library `{library}`, known: {}",
					path,
					reg.libraries().collect::<Vec<_>>().join(", ")
				);
			}
			if !has(library) {
				bail!(
					"{}: specializer library `{library}` has no {attr} `{value}`",
					path
				);
			}
		}
	}
	Ok(())
}

struct Collision {
	first: Vec<Ident>,
	second: Vec<Ident>,
	declared: String,
	specs: (ModuleSpec, ModuleSpec),
}

pub struct LinkInfo {
	library_items: HashSet<Vec<Ident>>,
	library_namespaces: HashSet<Vec<Ident>>,
	opaque: Vec<Collision>,
}

fn resolved_refs(t: &TypeKind, out: &mut Vec<TypeId>) {
	match t {
		TypeKind::Reference(r) => {
			if let ReferenceKind::Resolved(id) = r.ty {
				out.push(id);
			}
			for (_, a) in &r.args {
				expr_refs(a, out);
			}
			for t in r.types.values() {
				resolved_refs(t, out);
			}
			for f in &r.body {
				for a in f.args.values() {
					expr_refs(a, out);
				}
				if let Some(t) = &f.ty {
					resolved_refs(t, out);
				}
			}
		}
		TypeKind::Native(n) => {
			for (_, t) in n
				.virtual_fields
				.iter()
				.chain(&n.fields)
				.chain(&n.specialization)
				.chain(&n.arg_types)
			{
				resolved_refs(t, out);
			}
			for (_, t) in &n.throws {
				resolved_refs(t, out);
			}
			for t in &n.nested {
				resolved_refs(t, out);
			}
			for (_, e) in &n.ref_args {
				expr_refs(e, out);
			}
			for f in &n.body {
				for a in f.args.values() {
					expr_refs(a, out);
				}
				if let Some(t) = &f.ty {
					resolved_refs(t, out);
				}
			}
		}
	}
}

fn expr_refs(e: &Expr, out: &mut Vec<TypeId>) {
	match e {
		Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_) => {}
		Expr::Match(scrutinee, arms) => {
			expr_refs(scrutinee, out);
			for (_, rhs) in arms {
				expr_refs(rhs, out);
			}
		}
		Expr::Binary(_, a, b) => {
			expr_refs(a, out);
			expr_refs(b, out);
		}
		Expr::Record(fields) => fields.iter().for_each(|(_, e)| expr_refs(e, out)),
		Expr::List(items) | Expr::Call(_, items) => items.iter().for_each(|e| expr_refs(e, out)),
		Expr::Cast(e, t) | Expr::Typed(e, t) => {
			expr_refs(e, out);
			resolved_refs(t, out);
		}
	}
}

fn index<'n>(
	ns: &'n Namespace,
	path: &mut Vec<Ident>,
	out: &mut HashMap<TypeId, (Vec<Ident>, &'n Type)>,
) {
	for (name, item) in &ns.items {
		path.push(name.clone());
		match item {
			NamespaceItem::Inner(inner) => index(inner, path, out),
			NamespaceItem::Type(t) => {
				out.insert(t.id(), (path.clone(), t));
			}
		}
		path.pop();
	}
}

impl LinkInfo {
	fn library_owned(&self, path: &[Ident]) -> bool {
		(1..=path.len()).any(|k| self.library_items.contains(&path[..k]))
	}

	pub fn prune(&self, ns: &mut Namespace) -> Result<()> {
		let mut types = HashMap::new();
		index(ns, &mut Vec::new(), &mut types);
		let by_path: HashMap<&[Ident], TypeId> = types
			.iter()
			.map(|(id, (p, _))| (p.as_slice(), *id))
			.collect();
		let mut pending: Vec<TypeId> = types
			.iter()
			.filter(|(_, (p, _))| !self.library_owned(p))
			.map(|(id, _)| *id)
			.collect();
		let mut kept = HashSet::new();
		while let Some(id) = pending.pop() {
			if !kept.insert(id) {
				continue;
			}
			let Some((_, t)) = types.get(&id) else {
				continue;
			};
			for t in t.types.values().flatten().chain(t.param_types.values()) {
				resolved_refs(t, &mut pending);
			}
			resolved_refs(&t.kind, &mut pending);
		}
		let dropped: HashSet<Vec<Ident>> = types
			.iter()
			.filter(|(id, (p, _))| !kept.contains(id) && self.library_owned(p))
			.map(|(_, (p, _))| p.clone())
			.collect();
		let present: HashSet<Vec<Ident>> = types
			.values()
			.map(|(p, _)| p.clone())
			.filter(|p| !dropped.contains(p))
			.collect();
		drop(by_path);
		drop(types);
		self.retain(ns, &mut Vec::new(), &dropped);
		for c in &self.opaque {
			if present.contains(&c.first) && present.contains(&c.second) {
				bail!(
					"{} and {} both declare {}; a def_native without `@specializer` binds to runtime code by its name, declare it once and import it",
					c.specs.0,
					c.specs.1,
					c.declared
				);
			}
		}
		Ok(())
	}

	fn retain(&self, ns: &mut Namespace, path: &mut Vec<Ident>, dropped: &HashSet<Vec<Ident>>) {
		let names: Vec<Ident> = ns.items.keys().cloned().collect();
		for name in names {
			path.push(name.clone());
			let gone = match ns.items.get_mut(&name) {
				Some(NamespaceItem::Type(_)) => dropped.contains(path),
				Some(NamespaceItem::Inner(inner)) => {
					self.retain(inner, path, dropped);
					inner.items.is_empty()
						&& inner.functions.is_empty()
						&& (self.library_namespaces.contains(path) || self.library_owned(path))
				}
				None => false,
			};
			if gone {
				ns.items.remove(&name);
			}
			path.pop();
		}
	}
}

pub fn link(
	modules: Vec<Module>,
	reg: &Registry,
) -> Result<(Namespace, Vec<DefinitionUse>, LinkInfo)> {
	let count = modules.len();
	let mut linker = Linker {
		specs: modules.iter().map(|m| m.spec.clone()).collect(),
		user: modules.iter().map(|m| m.user).collect(),
		library_items: HashSet::new(),
		library_namespaces: HashSet::new(),
		opaque: Vec::new(),
		decls: modules
			.iter()
			.map(|m| {
				let mut out = Decls::new();
				declare(&m.ns, &mut Vec::new(), &mut out);
				out
			})
			.collect(),
		bindings: vec![HashMap::new(); count],
		merged: HashMap::new(),
		renamed: vec![Vec::new(); count],
		reg,
	};
	for (i, m) in modules.iter().enumerate() {
		let ModuleSpec::Library(library) = &m.spec else {
			continue;
		};
		for name in reg.functions_in(library) {
			let name = vec![Ident::new(name)];
			if linker.decls[i]
				.insert(name.clone(), Kind::Registered)
				.is_some()
			{
				bail!(
					"{} declares {} and registers it as a function",
					m.spec,
					show(&name)
				);
			}
			let merged = vec![Ident::new(library), name[0].clone()];
			linker.merged.insert((i, name), merged);
		}
	}
	for (i, m) in modules.iter().enumerate() {
		linker
			.bind(i, &m.imports)
			.with_context(|| m.spec.to_string())?;
	}
	let order: Vec<usize> = (0..count)
		.filter(|i| modules[*i].user)
		.chain((0..count).filter(|i| !modules[*i].user))
		.collect();
	let mut claims = Claims::default();
	for &i in &order {
		linker.claim(
			i,
			&modules[i].ns,
			&mut Vec::new(),
			&mut Vec::new(),
			&mut claims,
		)?;
	}
	let mut out = Namespace {
		items: BTreeMap::new(),
		functions: BTreeMap::new(),
		overloads: false,
		outputs: Default::default(),
	};
	let mut roots = Vec::new();
	for (i, m) in modules.iter().enumerate() {
		let written = m.ns.outputs.roots.iter().any(|root| !root.implied);
		if i != 0 && (!m.ns.outputs.dirs.is_empty() || written) {
			bail!("{} declares an output, only the root schema does", m.spec);
		}
		roots.extend(m.ns.outputs.roots.iter().cloned().map(|root| (i, root)));
	}
	let outputs = modules[0].ns.outputs.clone();
	let mut definitions = Vec::new();
	let mut modules: Vec<Option<Module>> = modules.into_iter().map(Some).collect();
	for &i in &order {
		let mut m = modules[i].take().expect("every module is linked once");
		for path in m.definitions.iter_mut().flat_map(|u| u.paths.iter_mut()) {
			let own: Vec<Ident> = path.path.iter().chain([&path.item]).cloned().collect();
			if let Some((_, to)) = linker.renamed[i].iter().find(|(from, _)| *from == own) {
				*path = Path::new(to.clone());
			}
		}
		let opaque = m.definitions.iter().find(|u| u.paths.is_empty());
		if let (Some(use_), Some((from, to))) = (opaque, linker.renamed[i].first()) {
			bail!(
				"{} uses `{}`, so its items keep their names, but {} would become {}",
				m.spec,
				use_.definition.as_str(),
				show(from),
				show(to)
			);
		}
		if let ModuleSpec::Library(name) = &m.spec {
			tag_library(&mut m.ns, &Ident::new(name));
		}
		check_libraries(&m.ns, reg, "").with_context(|| m.spec.to_string())?;
		linker
			.namespace(&mut m.ns, i, &mut Vec::new())
			.with_context(|| m.spec.to_string())?;
		linker.insert(&mut out, m.ns, i, &mut Vec::new());
		definitions.extend(m.definitions);
	}
	for (module, root) in &roots {
		let known = reg.repr_codecs(root.repr.as_str());
		if !known.contains(&root.codec.as_str()) {
			bail!(
				"repr {:?} has no codec {:?}, it has {known:?}",
				root.repr,
				root.codec.as_str()
			);
		}
		let accept: fn(Kind) -> bool = if root.namespace {
			|k| k == Kind::Namespace
		} else {
			Kind::is_type
		};
		let Some((merged, _)) = linker.lookup(*module, &root.scope, &root.path, accept) else {
			bail!("output root not found: {:?}", root.path);
		};
		let mut at = &mut out;
		let (last, parents) = merged.split_last().expect("paths have an item");
		for segment in parents {
			at = match at.items.get_mut(segment) {
				Some(NamespaceItem::Inner(inner)) => inner,
				_ => bail!("output root not found: {:?}", root.path),
			};
		}
		match at.items.get_mut(last) {
			Some(item) => output_root(item, root),
			None => bail!("output root not found: {:?}", root.path),
		}
	}
	for dir in outputs.dirs.values() {
		let Some(first) = dir.strip_prefix("./").and_then(|d| d.split('/').next()) else {
			continue;
		};
		if let Some(taken) = out
			.items
			.keys()
			.find(|name| heck::ToSnakeCase::to_snake_case(name.as_str()) == first)
		{
			bail!("output {first:?} is the directory of {taken:?}, name one of them differently");
		}
	}
	out.outputs = outputs;
	let info = LinkInfo {
		library_items: linker.library_items,
		library_namespaces: linker.library_namespaces,
		opaque: linker.opaque,
	};
	Ok((out, definitions, info))
}
