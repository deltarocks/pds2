use crate::{
	ast::{FieldRef, Ident, Path},
	hir::{self, Reference, ReferenceKind, TypeId},
	mir::{self, FieldItem},
	specializer::Registry,
};
use anyhow::{Result, anyhow, bail};
use std::collections::{BTreeMap, HashMap};

use super::{
	Callee, Definition, Expr, Field, NativeType, Pattern, Type, TypeKind, TypeMap, Value,
};

impl Type {
	fn from_hir(kind: &hir::TypeKind) -> Self {
		match kind {
			hir::TypeKind::Reference(Reference {
				ty: ReferenceKind::Resolved(target),
				args,
				types,
				..
			}) => {
				assert!(types.is_empty(), "monomorphization should be done");
				Self {
					target: *target,
					args: args
						.iter()
						.map(|(n, r)| (n.clone(), Expr::from_hir(r)))
						.collect(),
				}
			}
			t => unreachable!(
				"only resolved references should be left after HIR desugaring: {:?}",
				t
			),
		}
	}
}

impl Value {
	fn from_hir(hir: &hir::Value) -> Self {
		match hir {
			hir::Value::Number(n) => Self::Signed(*n),
			hir::Value::Float(f) => Self::Float(f.0),
			hir::Value::Bytes(b) => Self::Bytes(b.clone()),
			hir::Value::Bits(b) => Self::Bits(b.clone()),
			hir::Value::Nibbles(n) => Self::Nibbles(n.clone()),
			hir::Value::Bool(b) => Self::Bool(*b),
			hir::Value::String(s) => Self::String(s.clone()),
			hir::Value::UnionDescriminator(ident) => Self::UnionDescriminator(ident.clone()),
		}
	}
}

impl TypeKind {
	fn from_hir(hir: &hir::TypeKind) -> Result<Self> {
		Ok(match hir {
			// An exported alias def surviving replace_aliases: keep it as a named
			// forwarding type.
			hir::TypeKind::Reference(Reference {
				ty: ReferenceKind::Resolved(_),
				..
			}) => Self::Alias(Type::from_hir(hir)),
			hir::TypeKind::Reference(r) => unreachable!("unresolved reference in MIR: {r:?}"),
			hir::TypeKind::Native(native) => Self::Native(NativeType {
				virtual_fields: native
					.virtual_fields
					.iter()
					.map(|(name, ty)| (name.clone(), Type::from_hir(ty)))
					.collect(),
				fields: native
					.fields
					.iter()
					.map(|(name, ty)| (name.clone(), Type::from_hir(ty)))
					.collect(),
				specializer: native
					.specializer
					.clone()
					.map(|s| (s, native.variant.clone())),
				library: native.library.clone(),
				body: native
					.body
					.iter()
					.map(|b| mir::BodyItem {
						kind: b.kind.clone(),
						name: b.name.clone(),
						args: b
							.args
							.iter()
							.map(|(n, a)| (n.clone(), Expr::from_hir(a)))
							.collect(),
					})
					.collect(),
				const_args: native.const_args.clone(),
				ref_args: native
					.ref_args
					.iter()
					.map(|(n, r)| (n.clone(), Expr::from_hir(r)))
					.collect(),
				arg_types: native
					.arg_types
					.iter()
					.map(|(n, t)| (n.clone(), Type::from_hir(t).target))
					.collect(),
				arg_virtuals: native.arg_virtuals.clone(),
				is_void: native.is_void,
				is_error: native.is_error,
				nested: native
					.nested
					.iter()
					.map(|t| Type::from_hir(t).target)
					.collect(),
				error_generated: native.error_generated,
				throws: native
					.throws
					.iter()
					.map(|(scope, t)| (scope.clone(), Type::from_hir(t).target))
					.collect(),
				scalar: native.scalar.clone(),
				attrs: native.attrs.clone(),
				requirements: native.requirements.clone(),
				layout: native.layout,
				least: native.least.clone(),
				reads: (native.reads.iter())
					.map(|t| Type::from_hir(t).target)
					.collect(),
				specialization: native
					.specialization
					.iter()
					.map(|(n, v)| (n.clone(), Type::from_hir(v)))
					.collect(),
			}),
		})
	}
}

impl Definition {
	fn from_hir(name: Path, namespaced: usize, hir: &hir::Type) -> Result<Self> {
		assert!(hir.id().is_valid());

		let param_types: Vec<(Ident, TypeId)> = hir
			.param_types
			.iter()
			.map(|(n, t)| (n.clone(), Type::from_hir(t).target))
			.collect();
		Ok(Definition {
			name,
			namespaced,
			params: hir
				.params
				.iter()
				.map(|p| {
					let declared = param_types.iter().find(|(n, _)| n == p).map(|(_, t)| *t);
					(p.clone(), declared.unwrap_or_default())
				})
				.collect(),
			param_types,
			kind: TypeKind::from_hir(&hir.kind)?,
			derives: hir.derives.clone(),
			mangle: hir.mangle,
			ts_bool: hir.ts_bool.clone(),
			nominal: hir.nominal,
			error: hir.error,
			error_display: hir.error_display.clone(),
			reprs: hir.reprs.clone(),
			memory_factor: hir.memory_factor,
		})
	}
}

impl Field {
	fn from_hir(hir: &FieldRef) -> Self {
		assert!(hir.up == 0, "fields should be absolute, got {hir:?}");

		Self(
			hir.path
				.0
				.iter()
				.cloned()
				.map(|segment| FieldItem {
					from: Default::default(),
					segment,
					to: Default::default(),
					local: Default::default(),
				})
				.collect(),
		)
	}
}

impl Pattern {
	pub fn from_hir(hir: &hir::Pattern) -> Self {
		match hir {
			hir::Pattern::Wildcard => Pattern::Wildcard,
			hir::Pattern::Bind(name) => Pattern::Bind(name.clone(), TypeId::default()),
			hir::Pattern::At(name, inner) => {
				Pattern::At(name.clone(), TypeId::default(), Box::new(Self::from_hir(inner)))
			}
			hir::Pattern::Const(v) => Pattern::Const(Value::from_hir(v)),
			hir::Pattern::Record { fields, rest } => Pattern::RawRecord {
				fields: fields
					.iter()
					.map(|(n, p)| (n.clone(), Self::from_hir(p)))
					.collect(),
				rest: *rest,
			},
		}
	}
}

impl Expr {
	pub(crate) fn from_hir(hir: &hir::Expr) -> Self {
		match hir {
			hir::Expr::Field(field_ref) => Expr::Field(Field::from_hir(field_ref)),
			hir::Expr::Const(value) => Expr::Const(Value::from_hir(value)),
			hir::Expr::Binary(op, a, b) if op.is_comparison() => Expr::Compare(
				*op,
				Box::new(Expr::from_hir(a)),
				Box::new(Expr::from_hir(b)),
				TypeId::default(),
			),
			hir::Expr::Binary(op, a, b) => Expr::Binary(
				*op,
				Box::new(Expr::from_hir(a)),
				Box::new(Expr::from_hir(b)),
			),
			hir::Expr::Record(fields) => Expr::Record(
				fields
					.iter()
					.map(|(n, e)| (n.clone(), Expr::from_hir(e)))
					.collect(),
			),
			hir::Expr::List(items) => Expr::List(items.iter().map(Expr::from_hir).collect()),
			hir::Expr::Call(f, args) => Expr::Call(
				Callee {
					library: f.path.first().cloned(),
					name: f.item.clone(),
				},
				args.iter().map(Expr::from_hir).collect(),
				TypeId::default(),
			),
			hir::Expr::Cast(e, t) => {
				Expr::Cast(Box::new(Expr::from_hir(e)), Type::from_hir(t).target)
			}
			hir::Expr::Typed(e, t) => {
				Expr::Typed(Box::new(Expr::from_hir(e)), Type::from_hir(t).target)
			}
			hir::Expr::Match(scrutinee, arms) => Expr::Match {
				scrutinee: Box::new(Expr::from_hir(scrutinee)),
				arms: arms
					.iter()
					.map(|(p, e)| (Pattern::from_hir(p), Expr::from_hir(e)))
					.collect(),
				ty: TypeId::default(),
			},
			hir::Expr::Pattern(p) => Expr::Pattern(Pattern::from_hir(p)),
		}
	}
}

pub fn from_hir_internal(
	hir: &hir::Namespace,
	path: &mut Vec<Ident>,
	namespaced: usize,
	out: &mut HashMap<TypeId, Definition>,
	deferred: &mut BTreeMap<Path, Expr>,
) -> Result<()> {
	for (name, item) in hir.items.iter() {
		path.push(name.clone());
		match item {
			hir::NamespaceItem::Inner(ns) => {
				let declared = !ns.overloads && namespaced + 1 == path.len();
				from_hir_internal(ns, path, namespaced + usize::from(declared), out, deferred)?
			}
			hir::NamespaceItem::Type(d) => {
				// Template `def_native`s are compile-time only: their use-sites are
				// inlined/monomorphized away, so they are not emitted to MIR.
				if matches!(&d.kind, hir::TypeKind::Native(n) if n.is_template()) {
					path.pop().expect("stack underflow");
					continue;
				}
				if d.deferred {
					let def = Definition::from_hir(Path::new(path.clone()), namespaced, d)?;
					let TypeKind::Native(native) = def.kind else {
						bail!("deferred {:?} should use a native taking `value`", def.name);
					};
					let value = native
						.ref_args
						.into_iter()
						.find(|(n, _)| n.as_str() == "value")
						.map(|(_, e)| e)
						.or_else(|| {
							native
								.const_args
								.iter()
								.find(|(n, _)| n.as_str() == "value")
								.map(|(_, v)| Expr::Const(Value::from_hir(v)))
						})
						.ok_or_else(|| anyhow!("deferred {:?} has no `value`", def.name))?;
					deferred.insert(def.name, value);
					path.pop().expect("stack underflow");
					continue;
				}
				let old = out.insert(
					d.id(),
					Definition::from_hir(Path::new(path.clone()), namespaced, d)?,
				);
				assert!(old.is_none());
			}
		}
		path.pop().expect("stack underflow");
	}
	Ok(())
}

pub fn from_hir(hir: &hir::Namespace, reg: &Registry) -> Result<TypeMap> {
	let mut out = HashMap::new();
	let mut deferred = BTreeMap::new();
	from_hir_internal(hir, &mut Vec::new(), 0, &mut out, &mut deferred)?;
	let mut out = TypeMap(
		out.into_iter().collect(),
		deferred,
		hir.outputs.dirs.clone(),
		BTreeMap::new(),
	);
	super::pass::specialize_arrays(&mut out, reg);
	super::pass::resolve_types(&mut out, reg)?;
	super::pass::elaborate(&mut out, reg)?;
	super::domain::check(&out, reg)?;
	out.hide_error_fields();
	out.hide_models();
	Ok(out)
}
