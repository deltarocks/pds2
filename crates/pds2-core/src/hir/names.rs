use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Result, anyhow, ensure};

use crate::ast::Ident;
use crate::hir::{
	Expr, Namespace, NamespaceItem, Reference, ReferenceKind, Traverse, TraverseSkip, TypeId,
	TypeKind, Visitor,
};
use crate::specializer::Registry;

type Shape = (
	Vec<Ident>,
	BTreeMap<Ident, TypeKind>,
	TypeKind,
	Vec<Ident>,
	bool,
	Option<Ident>,
	bool,
	BTreeMap<Ident, Vec<Ident>>,
	Vec<Ident>,
);

struct Redirect<'m>(&'m BTreeMap<TypeId, TypeId>);

impl Visitor for Redirect<'_> {
	fn visit_type_kind(&mut self, kind: &mut TypeKind, _reg: &Registry) -> Result<()> {
		if let TypeKind::Reference(Reference {
			ty: ReferenceKind::Resolved(id),
			..
		}) = kind && let Some(to) = self.0.get(id)
		{
			*id = *to;
		}
		Ok(())
	}
}

#[derive(Clone)]
pub enum Part {
	Text(Ident),
	Type(TypeId, Vec<(Ident, Expr)>),
}

impl Part {
	pub fn of(slot: &Ident, kind: &TypeKind) -> Self {
		match kind {
			TypeKind::Reference(Reference {
				ty: ReferenceKind::Resolved(id),
				args,
				..
			}) => Self::Type(*id, args.clone()),
			_ => Self::Text(slot.clone()),
		}
	}
}

#[derive(Clone)]
pub struct Recipe(pub Vec<Part>);

impl Recipe {
	fn types(&self) -> impl Iterator<Item = TypeId> + '_ {
		self.0.iter().filter_map(|p| match p {
			Part::Type(id, _) => Some(*id),
			Part::Text(_) => None,
		})
	}
}

struct Fixed {
	ns: Vec<Ident>,
	name: Ident,
	is_default_variant: bool,
	item: (Vec<Ident>, Ident),
	key: String,
}

pub struct Names {
	fixed: BTreeMap<TypeId, Fixed>,
	derived: BTreeMap<TypeId, Recipe>,
	aliases: BTreeMap<TypeId, TypeId>,
	omitted: BTreeMap<TypeId, BTreeSet<Ident>>,
}

fn collect_fixed(ns: &Namespace, path: &mut Vec<Ident>, out: &mut BTreeMap<TypeId, Fixed>) {
	for (name, item) in &ns.items {
		match item {
			NamespaceItem::Inner(inner) if inner.overloads => {
				for (variant, item) in &inner.items {
					let NamespaceItem::Type(t) = item else {
						continue;
					};
					let is_default = matches!(
						&t.kind,
						super::TypeKind::Native(n) if n.is_default_variant
					);
					let key = path.iter().chain([name, variant]).map(Ident::as_str);
					out.insert(
						t.id(),
						Fixed {
							ns: path.clone(),
							name: if is_default {
								name.clone()
							} else {
								Ident::new(&format!("{name}_{variant}"))
							},
							is_default_variant: is_default,
							item: (
								path.iter().chain([name]).cloned().collect(),
								variant.clone(),
							),
							key: key.collect::<Vec<_>>().join("::"),
						},
					);
				}
			}
			NamespaceItem::Inner(inner) => {
				path.push(name.clone());
				collect_fixed(inner, path, out);
				path.pop();
			}
			NamespaceItem::Type(t) => {
				let key = path.iter().chain([name]).map(Ident::as_str);
				out.insert(
					t.id(),
					Fixed {
						ns: path.clone(),
						name: name.clone(),
						is_default_variant: false,
						item: (path.clone(), name.clone()),
						key: key.collect::<Vec<_>>().join("::"),
					},
				);
			}
		}
	}
}

fn enclosing(spaces: Vec<Vec<Ident>>) -> Vec<Ident> {
	let deepest = spaces
		.iter()
		.max_by_key(|s| s.len())
		.cloned()
		.unwrap_or_default();
	if spaces.iter().all(|s| deepest.starts_with(s)) {
		return deepest;
	}
	let mut common = deepest;
	for s in &spaces {
		let n = common.iter().zip(s).take_while(|(a, b)| a == b).count();
		common.truncate(n);
	}
	common
}

fn namespace_at<'n>(ns: &'n Namespace, path: &[Ident]) -> Option<&'n Namespace> {
	let Some((first, rest)) = path.split_first() else {
		return Some(ns);
	};
	match ns.items.get(first)? {
		NamespaceItem::Inner(inner) => namespace_at(inner, rest),
		NamespaceItem::Type(_) => None,
	}
}

fn namespace_at_mut<'n>(ns: &'n mut Namespace, path: &[Ident]) -> Result<&'n mut Namespace> {
	let Some((first, rest)) = path.split_first() else {
		return Ok(ns);
	};
	let item = ns.items.entry(first.clone()).or_insert_with(|| {
		NamespaceItem::Inner(Namespace {
			items: BTreeMap::new(),
			functions: BTreeMap::new(),
			overloads: false,
			outputs: Default::default(),
		})
	});
	match item {
		NamespaceItem::Inner(inner) => namespace_at_mut(inner, rest),
		NamespaceItem::Type(_) => Err(anyhow!("{first:?} is a type, not a namespace")),
	}
}

impl Names {
	pub fn new(ns: &Namespace) -> Self {
		let mut fixed = BTreeMap::new();
		collect_fixed(ns, &mut Vec::new(), &mut fixed);
		Self {
			fixed,
			derived: BTreeMap::new(),
			omitted: BTreeMap::new(),
			aliases: BTreeMap::new(),
		}
	}

	pub fn derive(&mut self, id: TypeId, recipe: Recipe) {
		self.derived.insert(id, recipe);
	}

	pub fn alias(&mut self, id: TypeId, target: TypeId) {
		self.aliases.insert(id, target);
	}

	pub fn rename(
		&mut self,
		id: TypeId,
		ns: &[Ident],
		name: &Ident,
		variant: Option<&Ident>,
		omitted: BTreeSet<Ident>,
	) {
		let Some(f) = self.fixed.get_mut(&id) else {
			return;
		};
		(f.ns, f.name, f.item) = match variant {
			None => (ns.to_vec(), name.clone(), (ns.to_vec(), name.clone())),
			Some(v) => (
				ns.to_vec(),
				if f.is_default_variant {
					name.clone()
				} else {
					Ident::new(&format!("{name}_{v}"))
				},
				(ns.iter().chain([name]).cloned().collect(), v.clone()),
			),
		};
		self.omitted.insert(id, omitted);
	}

	pub fn omitted(&self, id: TypeId) -> Option<&BTreeSet<Ident>> {
		self.omitted.get(&id)
	}

	fn target(&self, mut id: TypeId) -> TypeId {
		while !self.fixed.contains_key(&id)
			&& let Some(t) = self.aliases.get(&id)
		{
			id = *t;
		}
		id
	}

	fn key(&self, id: TypeId, out: &mut String) {
		if let Some(f) = self.fixed.get(&id) {
			out.push_str(&f.key);
			return;
		}
		let Some(recipe) = self.derived.get(&id) else {
			let _ = write!(out, "{id:?}");
			return;
		};
		out.push('(');
		for part in &recipe.0 {
			match part {
				Part::Text(t) => out.push_str(t.as_str()),
				Part::Type(id, args) => {
					self.key(*id, out);
					for (n, e) in args {
						let _ = write!(out, " {n}=");
						self.expr_key(e, out);
					}
				}
			}
			out.push('/');
		}
		out.push(')');
	}

	fn expr_key(&self, e: &Expr, out: &mut String) {
		match e {
			Expr::Field(_) | Expr::Const(_) | Expr::Call(..) | Expr::Pattern(_) => {
				let _ = write!(out, "{e:?}");
			}
			Expr::Match(scrutinee, arms) => {
				let _ = write!(out, "match(");
				self.expr_key(scrutinee, out);
				let _ = write!(out, "){{");
				for (pat, rhs) in arms {
					let _ = write!(out, "{pat:?}=>");
					self.expr_key(rhs, out);
					let _ = write!(out, ";");
				}
				let _ = write!(out, "}}");
			}
			Expr::Binary(op, a, b) => {
				let _ = write!(out, "{op:?}");
				self.expr_key(a, out);
				self.expr_key(b, out);
			}
			Expr::Cast(e, t) | Expr::Typed(e, t) => {
				self.expr_key(e, out);
				match &**t {
					TypeKind::Reference(Reference {
						ty: ReferenceKind::Resolved(id),
						..
					}) => self.key(*id, out),
					t => {
						let _ = write!(out, "{t:?}");
					}
				}
			}
			Expr::Record(fields) => {
				for (n, e) in fields {
					let _ = write!(out, "{n}:");
					self.expr_key(e, out);
				}
			}
			Expr::List(items) => items.iter().for_each(|e| self.expr_key(e, out)),
		}
	}

	fn merge_identical(&self, ns: &mut Namespace, reg: &Registry) -> Result<()> {
		loop {
			let mut found = Vec::new();
			self.survivors(ns, &mut Vec::new(), &mut found);
			let mut resolver = Resolver::new(self);
			let mut order = Vec::new();
			for (loc, key, id) in found {
				resolver.depth(id)?;
				let mut structural = String::new();
				self.key(id, &mut structural);
				order.push((structural, id, loc, key));
			}
			order.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));

			let mut seen: BTreeMap<(Vec<Ident>, Ident, Shape), TypeId> = BTreeMap::new();
			let mut redirect = BTreeMap::new();
			for (_, id, loc, key) in order {
				let (path, name) = resolver.base(id)?;
				let Some(NamespaceItem::Type(t)) =
					namespace_at(ns, &loc).and_then(|n| n.items.get(&key))
				else {
					return Err(anyhow!("derived type {key:?} vanished"));
				};
				let shape = (
					t.params.clone(),
					t.param_types.clone(),
					t.kind.clone(),
					t.derives.clone(),
					t.mangle,
					t.ts_bool.clone(),
					t.nominal,
					t.reprs.clone(),
					t.models.clone(),
				);
				match seen.entry((path, name, shape)) {
					Entry::Occupied(keep) => {
						redirect.insert(id, *keep.get());
						namespace_at_mut(ns, &loc)?.items.remove(&key);
					}
					Entry::Vacant(slot) => {
						slot.insert(id);
					}
				}
			}
			if redirect.is_empty() {
				return Ok(());
			}
			ns.traverse(&mut Redirect(&redirect), TraverseSkip::empty(), reg)?;
		}
	}

	pub fn apply(&self, ns: &mut Namespace, reg: &Registry) -> Result<()> {
		self.merge_identical(ns, reg)?;
		let mut found = Vec::new();
		self.survivors(ns, &mut Vec::new(), &mut found);
		let mut resolver = Resolver::new(self);
		let mut order = Vec::new();
		for (loc, key, id) in found {
			let mut structural = String::new();
			self.key(id, &mut structural);
			order.push((resolver.depth(id)?, structural, id, loc, key));
		}
		order.sort_by(|a, b| (a.0, &a.1, a.2).cmp(&(b.0, &b.1, b.2)));

		let mut taken: BTreeMap<Vec<Ident>, BTreeSet<Ident>> = BTreeMap::new();
		let mut moves = Vec::new();
		for (_, _, id, loc, key) in order {
			let (path, base) = resolver.base(id)?;
			let used = taken.entry(path.clone()).or_insert_with(|| {
				namespace_at(ns, &path)
					.map(|at| {
						at.items
							.iter()
							.filter(|(_, item)| match item {
								NamespaceItem::Type(t) => !self.derived.contains_key(&t.id()),
								NamespaceItem::Inner(_) => true,
							})
							.map(|(n, _)| n.clone())
							.collect()
					})
					.unwrap_or_default()
			});
			let mut name = base.clone();
			for n in 2.. {
				if !used.contains(&name) {
					break;
				}
				name = Ident::new(&format!("{base}_{n}"));
			}
			used.insert(name.clone());
			resolver.assigned.insert(id, (path.clone(), name.clone()));
			moves.push((loc, key, path, name));
		}

		let mut moved = Vec::new();
		for (loc, key, path, name) in moves {
			let item = namespace_at_mut(ns, &loc)?
				.items
				.remove(&key)
				.ok_or_else(|| anyhow!("derived type {key:?} vanished"))?;
			moved.push((path, name, item));
		}
		for (path, name, item) in moved {
			namespace_at_mut(ns, &path)?.items.insert(name, item);
		}
		ns.retain_types(|_| true);
		Ok(())
	}

	fn survivors(
		&self,
		ns: &Namespace,
		path: &mut Vec<Ident>,
		out: &mut Vec<(Vec<Ident>, Ident, TypeId)>,
	) {
		for (name, item) in &ns.items {
			match item {
				NamespaceItem::Inner(inner) => {
					path.push(name.clone());
					self.survivors(inner, path, out);
					path.pop();
				}
				NamespaceItem::Type(t) if self.derived.contains_key(&t.id()) => {
					out.push((path.clone(), name.clone(), t.id()));
				}
				NamespaceItem::Type(_) => {}
			}
		}
	}
}

struct Resolver<'n> {
	names: &'n Names,
	depth: BTreeMap<TypeId, usize>,
	visiting: BTreeSet<TypeId>,
	assigned: BTreeMap<TypeId, (Vec<Ident>, Ident)>,
}

impl<'n> Resolver<'n> {
	fn new(names: &'n Names) -> Self {
		Self {
			names,
			depth: BTreeMap::new(),
			visiting: BTreeSet::new(),
			assigned: BTreeMap::new(),
		}
	}

	fn depth(&mut self, id: TypeId) -> Result<usize> {
		let id = self.names.target(id);
		if let Some(d) = self.depth.get(&id) {
			return Ok(*d);
		}
		let Some(recipe) = self.names.derived.get(&id) else {
			return Ok(0);
		};
		ensure!(
			self.visiting.insert(id),
			"name of derived type {id:?} depends on itself"
		);
		let mut depth = 1;
		for dep in recipe.types() {
			depth = depth.max(self.depth(dep)? + 1);
		}
		self.visiting.remove(&id);
		self.depth.insert(id, depth);
		Ok(depth)
	}

	fn resolve(&mut self, id: TypeId) -> Result<(Vec<Ident>, Ident)> {
		let id = self.names.target(id);
		if let Some(f) = self.names.fixed.get(&id) {
			return Ok((f.ns.clone(), f.name.clone()));
		}
		if let Some(a) = self.assigned.get(&id) {
			return Ok(a.clone());
		}
		self.base(id)
	}

	fn base(&mut self, id: TypeId) -> Result<(Vec<Ident>, Ident)> {
		let names = self.names;
		let recipe = names
			.derived
			.get(&id)
			.ok_or_else(|| anyhow!("type {id:?} has no name"))?;
		if let [Part::Type(t, _)] = recipe.0.as_slice()
			&& let Some(f) = names.fixed.get(&names.target(*t))
		{
			return Ok(f.item.clone());
		}
		let mut spaces = Vec::new();
		let mut parts = Vec::new();
		for part in &recipe.0 {
			match part {
				Part::Text(t) => parts.push(t.as_str().to_owned()),
				Part::Type(t, _) => {
					let (ns, name) = self.resolve(*t)?;
					spaces.push(ns);
					parts.push(name.as_str().to_owned());
				}
			}
		}
		Ok((enclosing(spaces), Ident::new(&parts.join("_"))))
	}
}

#[cfg(test)]
mod tests {
	use std::collections::BTreeSet;

	use anyhow::Result;

	use crate::ast::Ident;
	use crate::hir::{HirSpecializerCtx, Namespace, NamespaceItem, TypeKind, parse_ast};
	use crate::specializer::{AstHir, Registry};

	struct Fields;
	impl AstHir for Fields {
		fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, TypeKind)>> {
			ctx.body
				.iter()
				.map(|f| Ok((f.expect_name()?.clone(), f.ty.clone().expect("typed field"))))
				.collect()
		}
	}

	const BASE: &str = r#"
		def_native(u8);
		@specializer test::container
		def_native(container) { body { item(field) { type(Value); }; }; };
		@specializer test::array
		def_native(array) { type(Value); variant(sized) { argument(count); }; };
		namespace(ns) { def(Leaf) => container { field(x) => u8; }; };
		def(Tree) => container {
			field(n) => u8;
			field(children) => array(count: ../n) => Tree;
			field(leaves) => array(count: 2) => ns::Leaf;
			field(inner) => container { field(y) => u8; };
		};
	"#;

	fn paths(src: &str) -> BTreeSet<String> {
		fn walk(ns: &Namespace, prefix: &str, out: &mut BTreeSet<String>) {
			for (name, item) in &ns.items {
				let path = format!("{prefix}{name}");
				match item {
					NamespaceItem::Inner(inner) => walk(inner, &format!("{path}::"), out),
					NamespaceItem::Type(_) => {
						out.insert(path);
					}
				}
			}
		}
		let mut reg = Registry::default();
		reg.library("test").register_asthir("container", Fields);
		reg.library("test").register_asthir("array", Fields);
		let ast = crate::ast::parse(src).expect("schema parses");
		let ns = parse_ast(ast, &reg).expect("schema compiles");
		let mut out = BTreeSet::new();
		walk(&ns, "", &mut out);
		out
	}

	fn set(items: &[&str]) -> BTreeSet<String> {
		items.iter().map(|s| s.to_string()).collect()
	}

	#[test]
	fn derived_names_follow_structure() {
		assert_eq!(
			paths(BASE),
			set(&[
				"Tree",
				"Tree_array_sized",
				"Tree_inner",
				"container",
				"ns::Leaf",
				"ns::Leaf_array_sized",
				"u8",
			])
		);
	}

	#[test]
	fn adding_a_def_keeps_existing_names() {
		let extended = format!(
			"def(Aaa) => container {{ field(grid) => array(count: 2) => array(count: 3) => Tree; }};\n{BASE}"
		);
		let before = paths(BASE);
		let after = paths(&extended);
		assert!(before.is_subset(&after), "{before:?} vs {after:?}");
		assert_eq!(
			&after - &before,
			set(&["Aaa", "Tree_array_sized_array_sized"])
		);
	}

	#[test]
	fn identical_colliding_types_merge() {
		let pick = "def(Pick) { argument(k) => u8; } => container { field(x) => u8; };";
		let user = |name: &str| {
			format!(
				"def({name}) => container {{ field(k) => u8; field(ps) => array(count: 2) => Pick(k: ../../k); }};"
			)
		};
		let base = format!("{BASE}\n{pick}\n{}", user("Zzz"));
		let extended = format!("{}\n{base}", user("Aaa"));
		let before = paths(&base);
		let after = paths(&extended);
		assert!(before.contains("Pick_array_sized"), "{before:?}");
		assert_eq!(&after - &before, set(&["Aaa"]));
	}

	#[test]
	fn declared_names_win_collisions() {
		let clashing = format!("{BASE}\ndef(Tree_inner) => container {{ field(z) => u8; }};");
		let after = paths(&clashing);
		assert!(after.contains("Tree_inner"), "{after:?}");
		assert!(after.contains("Tree_inner_2"), "{after:?}");
	}

	#[test]
	fn sibling_namespaces_meet_at_common_parent() {
		let schema = format!(
			"{BASE}\nnamespace(a) {{ def(Box) {{ type(Value); }} => container {{ field(v) => Value; }}; }};\nnamespace(b) {{ def(User) => container {{ field(i) => a::Box(Value: ns::Leaf); }}; }};"
		);
		let after = paths(&schema);
		assert!(after.contains("Leaf_Box"), "{after:?}");
	}
}
