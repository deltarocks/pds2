use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail, ensure};

use super::resolve_paths_to_ids::VariantSig;
use crate::ast::{FieldRefSegment, Ident, Path};
use crate::hir::{
	Expr, Names, Namespace, NamespaceItem, Reference, ReferenceKind, Traverse, TraverseSkip,
	TypeId, TypeKind, Visitor,
};
use crate::specializer::Registry;

const MAX_DEPTH: usize = 32;

struct Alias {
	names_target: bool,
	export: bool,
	params: Vec<Ident>,
	types: BTreeMap<Ident, Option<TypeKind>>,
	target: Reference,
	overloaded: bool,
}

fn key(path: &Path) -> Vec<Ident> {
	path.segments()
}

fn collect(
	ns: &Namespace,
	path: &mut Vec<Ident>,
	aliases: &mut BTreeMap<Vec<Ident>, Alias>,
	overloads: &mut BTreeMap<Vec<Ident>, Vec<VariantSig>>,
	ids: &mut BTreeMap<Vec<Ident>, Vec<(Option<Ident>, TypeId)>>,
) {
	for (name, item) in &ns.items {
		path.push(name.clone());
		match item {
			NamespaceItem::Inner(inner) => {
				if let Some(variants) = inner.overload_set() {
					let sigs = variants
						.into_iter()
						.filter_map(|t| match &t.kind {
							TypeKind::Native(n) => Some(VariantSig::new(t, n)),
							TypeKind::Reference(_) => None,
						})
						.collect();
					overloads.insert(path.clone(), sigs);
				}
				if inner.overloads {
					let variants = inner.items.iter().filter_map(|(v, item)| match item {
						NamespaceItem::Type(t) => Some((Some(v.clone()), t.id())),
						NamespaceItem::Inner(_) => None,
					});
					ids.insert(path.clone(), variants.collect());
				}
				collect(inner, path, aliases, overloads, ids);
			}
			NamespaceItem::Type(t) => {
				ids.insert(path.clone(), vec![(None, t.id())]);
				if let TypeKind::Reference(target) = &t.kind
					&& target.ty.is_path()
				{
					aliases.insert(
						path.clone(),
						Alias {
							names_target: t.names_target,
							export: t.export,
							params: t.params.clone(),
							types: t.types.clone(),
							target: target.clone(),
							overloaded: false,
						},
					);
				}
			}
		}
		path.pop();
	}
}

struct Generics<'b>(&'b BTreeMap<Ident, TypeKind>);
impl Visitor for Generics<'_> {
	fn visit_type_kind(&mut self, ty: &mut TypeKind, _reg: &Registry) -> Result<()> {
		if let TypeKind::Reference(Reference {
			ty: ReferenceKind::Generic(name),
			..
		}) = ty && let Some(bound) = self.0.get(name)
		{
			*ty = bound.clone();
		}
		Ok(())
	}
}

fn arguments(e: &mut Expr, supplied: &[(Ident, Expr)], alias: &[Ident]) -> Result<()> {
	if let Expr::Field(r) = e
		&& r.up == 0
		&& let Some(FieldRefSegment::Arg(param)) = r.path.0.first()
	{
		let Some((_, value)) = supplied.iter().find(|(n, _)| n == param) else {
			bail!("{} needs argument {param:?}", show(alias));
		};
		let rest = r.path.0[1..].to_vec();
		*e = match (value, rest.is_empty()) {
			(value, true) => value.clone(),
			(Expr::Field(value), false) => {
				let mut value = value.clone();
				value.path.0.extend(rest);
				Expr::Field(value)
			}
			_ => bail!(
				"{} reads a field of argument {param:?}, pass a field reference",
				show(alias)
			),
		};
		return Ok(());
	}
	match e {
		Expr::Binary(_, a, b) => {
			arguments(a, supplied, alias)?;
			arguments(b, supplied, alias)
		}
		Expr::Cast(e, _) | Expr::Typed(e, _) => arguments(e, supplied, alias),
		Expr::Record(fields) => fields
			.iter_mut()
			.try_for_each(|(_, e)| arguments(e, supplied, alias)),
		Expr::List(items) | Expr::Call(_, items) => items
			.iter_mut()
			.try_for_each(|e| arguments(e, supplied, alias)),
		Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_) => Ok(()),
		Expr::Match(scrutinee, arms) => {
			arguments(scrutinee, supplied, alias)?;
			for (pat, rhs) in arms {
				let shadowed = pat.bindings();
				let filtered: Vec<_> = supplied
					.iter()
					.filter(|(n, _)| !shadowed.contains(n))
					.cloned()
					.collect();
				arguments(rhs, &filtered, alias)?;
			}
			Ok(())
		}
	}
}

fn show(path: &[Ident]) -> String {
	path.iter()
		.map(Ident::as_str)
		.collect::<Vec<_>>()
		.join("::")
}

fn expand(path: &[Ident], alias: &Alias, at: &Reference, reg: &Registry) -> Result<Reference> {
	let mut out = alias.target.clone();
	let mut bindings = BTreeMap::new();
	for (name, default) in &alias.types {
		match at.types.get(name).or(default.as_ref()) {
			Some(t) => bindings.insert(name.clone(), t.clone()),
			None => bail!("{} needs type {name:?}", show(path)),
		};
	}
	let mut kind = TypeKind::Reference(out);
	kind.traverse(&mut Generics(&bindings), TraverseSkip::empty(), reg)?;
	let TypeKind::Reference(expanded) = kind else {
		unreachable!("an alias target is a reference");
	};
	out = expanded;
	let supplied: Vec<(Ident, Expr)> = at
		.args
		.iter()
		.filter(|(n, _)| alias.params.contains(n))
		.cloned()
		.collect();
	for (_, e) in out.args.iter_mut() {
		arguments(e, &supplied, path)?;
	}
	for (n, e) in at.args.iter().filter(|(n, _)| !alias.params.contains(n)) {
		ensure!(
			out.args.iter().all(|(m, _)| m != n),
			"{} sets argument {n:?} already",
			show(path)
		);
		out.args.push((n.clone(), e.clone()));
	}
	for (n, t) in at
		.types
		.iter()
		.filter(|(n, _)| !alias.types.contains_key(*n))
	{
		ensure!(
			!out.types.contains_key(n),
			"{} binds {n:?} already",
			show(path)
		);
		out.types.insert(n.clone(), t.clone());
	}
	if !at.body.is_empty() {
		ensure!(out.body.is_empty(), "{} has a body already", show(path));
		out.body = at.body.clone();
	}
	Ok(out)
}

struct Used(BTreeSet<Vec<Ident>>);
impl Visitor for Used {
	fn visit_reference(&mut self, value: &mut Reference, _reg: &Registry) -> Result<()> {
		if let ReferenceKind::Path(path) = &value.ty {
			self.0.insert(key(path));
		}
		Ok(())
	}
}

struct Forward<'a> {
	aliases: &'a BTreeMap<Vec<Ident>, Alias>,
	forwarded: BTreeSet<Vec<Ident>>,
}

impl Forward<'_> {
	fn forwards(&self, alias: &Alias, at: &Reference) -> bool {
		alias.overloaded
			|| !at.body.is_empty()
			|| at.args.iter().any(|(n, _)| !alias.params.contains(n))
			|| at.types.keys().any(|n| !alias.types.contains_key(n))
	}
}

impl Visitor for Forward<'_> {
	fn visit_reference(&mut self, value: &mut Reference, reg: &Registry) -> Result<()> {
		for _ in 0..MAX_DEPTH {
			let ReferenceKind::Path(path) = &value.ty else {
				return Ok(());
			};
			let path = key(path);
			let Some(alias) = self.aliases.get(&path) else {
				return Ok(());
			};
			if !self.forwards(alias, value) {
				return Ok(());
			}
			*value = expand(&path, alias, value, reg)?;
			self.forwarded.insert(path);
		}
		bail!("aliases forward through each other more than {MAX_DEPTH} times")
	}
}

fn drop_overloaded(ns: &mut Namespace, path: &mut Vec<Ident>, gone: &BTreeSet<Vec<Ident>>) {
	ns.items.retain(|name, _| {
		path.push(name.clone());
		let keep = !gone.contains(path);
		path.pop();
		keep
	});
	for (name, item) in ns.items.iter_mut() {
		if let NamespaceItem::Inner(inner) = item {
			path.push(name.clone());
			drop_overloaded(inner, path, gone);
			path.pop();
		}
	}
}

fn ambiguous(
	aliases: &BTreeMap<Vec<Ident>, Alias>,
	overloads: &BTreeMap<Vec<Ident>, Vec<VariantSig>>,
	reference: &Reference,
	reg: &Registry,
) -> Result<bool> {
	let mut r = reference.clone();
	for _ in 0..MAX_DEPTH {
		let ReferenceKind::Path(p) = &r.ty else {
			return Ok(false);
		};
		let k = key(p);
		if let Some(sigs) = overloads.get(&k) {
			return Ok(super::resolve_paths_to_ids::select(&r, sigs).is_err());
		}
		match aliases.get(&k) {
			Some(alias) if alias.overloaded => r = expand(&k, alias, &r, reg)?,
			_ => return Ok(false),
		}
	}
	Ok(false)
}

pub fn forward_aliases(ns: &mut Namespace, names: &mut Names, reg: &Registry) -> Result<()> {
	let mut aliases = BTreeMap::new();
	let mut overloads = BTreeMap::new();
	let mut ids = BTreeMap::new();
	collect(ns, &mut Vec::new(), &mut aliases, &mut overloads, &mut ids);
	let mut used = Used(BTreeSet::new());
	ns.traverse(&mut used, TraverseSkip::empty(), reg)?;
	let mut renamed = BTreeSet::new();
	for (path, alias) in aliases
		.iter()
		.filter(|(p, a)| a.names_target && used.0.contains(*p))
	{
		let ReferenceKind::Path(target) = &alias.target.ty else {
			continue;
		};
		let target = key(target);
		ensure!(
			renamed.insert(target.clone()),
			"{} is named by two aliases used together",
			show(&target)
		);
		let omitted: BTreeSet<Ident> = alias
			.target
			.types
			.iter()
			.filter(|(_, t)| {
				!matches!(
					t,
					TypeKind::Reference(Reference {
						ty: ReferenceKind::Generic(_),
						..
					})
				)
			})
			.map(|(n, _)| n.clone())
			.collect();
		let (name, ns) = path.split_last().expect("paths have an item");
		for (variant, id) in ids.get(&target).into_iter().flatten() {
			names.rename(*id, ns, name, variant.as_ref(), omitted.clone());
		}
	}
	let mut changed = true;
	while changed {
		changed = false;
		let targets: Vec<(Vec<Ident>, Vec<Ident>)> = aliases
			.iter()
			.filter(|(_, a)| !a.overloaded)
			.filter_map(|(p, a)| match &a.target.ty {
				ReferenceKind::Path(t) => Some((p.clone(), key(t))),
				_ => None,
			})
			.collect();
		for (path, _) in targets {
			if ambiguous(&aliases, &overloads, &aliases[&path].target, reg)? {
				aliases.get_mut(&path).expect("collected above").overloaded = true;
				changed = true;
			}
		}
	}
	if aliases.is_empty() {
		return Ok(());
	}
	let mut forward = Forward {
		aliases: &aliases,
		forwarded: BTreeSet::new(),
	};
	ns.traverse(&mut forward, TraverseSkip::empty(), reg)?;
	let mut left = Used(BTreeSet::new());
	ns.traverse(&mut left, TraverseSkip::empty(), reg)?;
	let gone: BTreeSet<Vec<Ident>> = aliases
		.iter()
		.filter(|(p, a)| {
			let template = forward.forwarded.contains(*p) && !left.0.contains(*p) && !a.export;
			a.overloaded || template
		})
		.map(|(p, _)| p.clone())
		.collect();
	drop_overloaded(ns, &mut Vec::new(), &gone);
	Ok(())
}
