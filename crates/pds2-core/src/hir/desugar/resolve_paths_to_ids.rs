//! Resolve paths to ids desugaring pass
//!
//! This pass resolves all absolute path type references with resolved,
//! and throws error if named type can't be resolved
//!
//! Overloaded natives (a `def_native` with `variant(..)` blocks) are split by
//! `from_ast` into a namespace of per-variant types. A reference to the bare native
//! name selects the overload here,
//! by shape: the names of supplied value arguments (lowercase), generic bindings
//! (uppercase), and whether a body is present, are matched against each variant's
//! declared signature; the most specific match wins, ambiguity is an error.
//! `name::variant` paths select explicitly through the plain path map.
//!
//! After this every type reference is either generic, or resolved (by-id)

use anyhow::{Context, Result, anyhow, bail};
use std::collections::{BTreeSet, HashMap};

use crate::{
	ast::{Ident, Path},
	hir::{Namespace, NativeType, Reference, ReferenceKind, Type, TypeKind, id_generator::TypeId},
};

/// Declared shape of one native overload, used to match a use-site against it.
pub(crate) struct VariantSig {
	name: Ident,
	id: TypeId,
	is_default: bool,
	params: BTreeSet<Ident>,
	types: BTreeSet<Ident>,
	body_items: Option<BTreeSet<Ident>>,
}
impl VariantSig {
	pub(crate) fn new(t: &Type, n: &NativeType) -> Self {
		Self {
			name: n.variant.clone(),
			id: t.id(),
			is_default: n.is_default_variant,
			params: t.params.iter().cloned().collect(),
			types: t.types.keys().cloned().collect(),
			body_items: n
				.accepts_body
				.as_ref()
				.map(|d| d.0.iter().map(|(k, _)| k.clone()).collect()),
		}
	}
}

#[derive(Default)]
struct Paths {
	plain: HashMap<Path, TypeId>,
	/// bare native name -> its overload variants
	overloads: HashMap<Path, Vec<VariantSig>>,
}

/// Pick the overload a use-site reference matches. A variant is a candidate when every
/// name the reference supplies is declared by it and a body is only passed to a
/// body-accepting variant; the most specific candidate (most names matched) wins.
pub(crate) fn select<'s>(r: &Reference, variants: &'s [VariantSig]) -> Result<&'s VariantSig> {
	let provided_args: BTreeSet<&Ident> = r.args.iter().map(|(n, _)| n).collect();
	let provided_types: BTreeSet<&Ident> = r.types.keys().collect();
	let has_body = !r.body.is_empty();

	if let Some(wanted) = &r.variant {
		let sig = variants
			.iter()
			.find(|v| v.name == *wanted)
			.ok_or_else(|| {
				let valid: Vec<_> = variants.iter().map(|v| v.name.as_str()).collect();
				anyhow!("unknown variant {:?}; expected one of {:?}", wanted.as_str(), valid)
			})?;
		let args_ok = provided_args.iter().all(|n| sig.params.contains(*n));
		let types_ok = provided_types.iter().all(|n| sig.types.contains(*n));
		let body_ok = !has_body
			|| sig
				.body_items
				.as_ref()
				.is_some_and(|items| r.body.iter().all(|f| items.contains(&f.kind)));
		if !(args_ok && types_ok && body_ok) {
			bail!(
				"variant {:?} does not accept (args: {provided_args:?}, types: {provided_types:?}, body: {has_body})",
				wanted.as_str()
			);
		}
		return Ok(sig);
	}

	let mut candidates: Vec<(&VariantSig, usize)> = Vec::new();
	for v in variants {
		let args_ok = provided_args.iter().all(|n| v.params.contains(*n));
		let types_ok = provided_types.iter().all(|n| v.types.contains(*n));
		let body_ok = !has_body
			|| v.body_items
				.as_ref()
				.is_some_and(|items| r.body.iter().all(|f| items.contains(&f.kind)));
		if args_ok && types_ok && body_ok {
			// More declared names matched => more specific => preferred.
			candidates.push((v, provided_args.len() + provided_types.len()));
		}
	}
	let best = candidates.iter().map(|(_, s)| *s).max().ok_or_else(|| {
		anyhow!(
			"no native overload matches use-site (args: {provided_args:?}, types: {provided_types:?}, body: {has_body})"
		)
	})?;
	let top: Vec<&VariantSig> = candidates
		.iter()
		.filter(|(_, s)| *s == best)
		.map(|(v, _)| *v)
		.collect();
	if top.len() == 1 {
		return Ok(top[0]);
	}
	let defaults: Vec<&VariantSig> = top.iter().copied().filter(|v| v.is_default).collect();
	if defaults.len() == 1 {
		return Ok(defaults[0]);
	}
	bail!(
		"ambiguous native overload: variants {:?} and {:?} both match",
		top[0].name,
		top[1].name
	);
}

impl TypeKind {
	fn resolve_paths_to_ids(&mut self, paths: &Paths) -> Result<()> {
		match self {
			TypeKind::Reference(r) => {
				if let ReferenceKind::Path(path) = &r.ty {
					let id = if let Some(id) = paths.plain.get(path) {
						if let Some(v) = &r.variant {
							bail!("type {path:?} does not accept variant argument {:?}", v.as_str());
						}
						*id
					} else if let Some(variants) = paths.overloads.get(path) {
						select(r, variants)
							.with_context(|| format!("overload of {path:?}"))?
							.id
					} else {
						bail!("path not found: {path:?}")
					};
					r.ty = ReferenceKind::Resolved(id);
					r.variant = None;
				}
				for ty in r.nested_types_mut() {
					ty.resolve_paths_to_ids(paths)?;
				}
			}
			TypeKind::Native(NativeType {
				specializer: _,
				library: _,
				variant: _,
				is_default_variant: _,
				virtual_fields,
				fields,
				accepts_body,
				specialization,
				body: _,
				const_args: _,
				ref_args: _,
				arg_types: _,
				arg_virtuals: _,
				is_void: _,
				is_error: _,
				nested,
				error_generated: _,
				throws,
				scalar: _,
				attrs: _,
				requirements: _,
				layout: _,
				least: _,
				reads,
			}) => {
				if let Some(decl) = accepts_body {
					for t in decl.default_types_mut() {
						t.resolve_paths_to_ids(paths)?;
					}
				}
				for (_, v) in specialization.iter_mut() {
					v.resolve_paths_to_ids(paths)?;
				}
				for (_, v) in virtual_fields.iter_mut() {
					v.resolve_paths_to_ids(paths)?;
				}
				for (_, v) in fields.iter_mut() {
					v.resolve_paths_to_ids(paths)?;
				}
				for (_, v) in throws.iter_mut() {
					v.resolve_paths_to_ids(paths)?;
				}
				for v in nested.iter_mut().chain(reads) {
					v.resolve_paths_to_ids(paths)?;
				}
			}
		}
		Ok(())
	}
}

impl Type {
	fn resolve_paths_to_ids(&mut self, paths: &Paths) -> Result<()> {
		for t in self.types.values_mut().flatten() {
			t.resolve_paths_to_ids(paths)?;
		}
		for t in self.param_types.values_mut() {
			t.resolve_paths_to_ids(paths)?;
		}
		self.kind.resolve_paths_to_ids(paths)
	}
}

impl Namespace {
	fn collect_path_ids(&self, out: &mut Paths, current_path: &mut Vec<Ident>) {
		for (n, v) in self.items.iter() {
			match v {
				crate::hir::NamespaceItem::Inner(i) => {
					if let Some(variants) = i.overload_set() {
						let old = out.overloads.insert(
							Path {
								absolute: true,
								path: current_path.clone(),
								item: n.clone(),
							},
							variants
								.into_iter()
								.map(|t| {
									let TypeKind::Native(n) = &t.kind else {
										unreachable!("checked by overload_set");
									};
									VariantSig::new(t, n)
								})
								.collect(),
						);
						assert!(old.is_none(), "no duplicates possible");
					}
					current_path.push(n.clone());
					i.collect_path_ids(out, current_path);
					current_path.pop();
				}
				crate::hir::NamespaceItem::Type(t) => {
					let old = out.plain.insert(
						Path {
							absolute: true,
							path: current_path.clone(),
							item: n.clone(),
						},
						t.id(),
					);
					assert!(old.is_none(), "no duplicates possible");
				}
			}
		}
	}
	fn resolve_paths_to_ids(&mut self, paths: &Paths) -> Result<()> {
		for (n, v) in self.items.iter_mut() {
			match v {
				crate::hir::NamespaceItem::Inner(i) => i
					.resolve_paths_to_ids(paths)
					.with_context(|| format!("namespace {:?}", n))?,
				crate::hir::NamespaceItem::Type(t) => {
					t.resolve_paths_to_ids(paths)
						.with_context(|| format!("item {:?}", n))?;
				}
			}
		}
		Ok(())
	}
}

pub fn resolve_paths_to_ids(ns: &mut Namespace) -> Result<()> {
	let mut paths = Paths::default();
	ns.collect_path_ids(&mut paths, &mut Vec::new());

	ns.resolve_paths_to_ids(&paths)
}
