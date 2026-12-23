use std::collections::{BTreeMap, HashMap, HashSet};

use anyhow::{Context, Result, anyhow, bail, ensure};

use crate::{
	ast::{FieldRefSegment, Ident},
	hir::TypeId,
	mir::{self, Definition, Expr, Field, NativeType, Pattern, TypeMap},
	specializer::{Registry, expr::Elaborator},
};

#[derive(Default, Debug)]
struct TypeUsageCollector {
	data: HashMap<TypeId, HashMap<Ident, HashSet<TypeId>>>,
	has_invalid: bool,
	has_valid: bool,
}
impl TypeUsageCollector {
	fn used(&mut self, id: TypeId, name: &Ident, ty: TypeId) {
		if !ty.is_valid() {
			self.has_invalid = true;
			return;
		}
		let args = self.data.entry(id).or_default();
		let possible = args.entry(name.clone()).or_default();
		if !possible.contains(&ty) {
			self.has_valid = true;
			possible.insert(ty);
		}
	}
	fn reset_validity(&mut self) {
		self.has_invalid = false;
		self.has_valid = false;
	}
	fn find_type(&self, id: TypeId, name: &Ident) -> Result<TypeId> {
		let possible = self.data.get(&id).and_then(|args| args.get(name));
		if possible.is_none() {
			return Ok(TypeId::default());
		}
		let possible = possible.unwrap();
		if possible.is_empty() {
			return Ok(TypeId::default());
		} else if possible.len() != 1 {
			// TODO: conflict resolution/casting
			bail!("type conflict {:?}", possible);
		}
		Ok(possible.iter().next().cloned().unwrap())
	}
}

fn bind_pattern(
	pat: &Pattern,
	ty: TypeId,
	types: &TypeMap,
	reg: &Registry,
	locals: &mut BTreeMap<Ident, TypeId>,
) -> Result<()> {
	if !ty.is_valid() {
		// Record every binder as unresolved for now so fixpoint loop waits for `ty`.
		collect_unresolved_binders(pat, locals);
		return Ok(());
	}
	let elab = Elaborator::new(types, reg);
	let unwrapped = elab.unwrap_transparent(ty);
	match pat {
		Pattern::Wildcard | Pattern::Const(_) | Pattern::Lit(_) => Ok(()),
		Pattern::Bind(name, _) => {
			locals.insert(name.clone(), unwrapped);
			Ok(())
		}
		Pattern::At(name, _, inner) => {
			locals.insert(name.clone(), unwrapped);
			bind_pattern(inner, unwrapped, types, reg, locals)
		}
		Pattern::Variant {
			variant, payload, ..
		} => {
			if let Some(sub) = payload {
				let (_, v_ty) = elab.lookup_variant(unwrapped, variant)?;
				bind_pattern(sub, v_ty, types, reg, locals)?;
			}
			Ok(())
		}
		Pattern::Record { fields, .. } | Pattern::RawRecord { fields, .. } => {
			if elab.is_variant_type(unwrapped) {
				if let [(name, sub)] = fields.as_slice() {
					let (_, v_ty) = elab.lookup_variant(unwrapped, name)?;
					bind_pattern(sub, v_ty, types, reg, locals)?;
				}
				return Ok(());
			}
			if let mir::TypeKind::Native(n) = &types[unwrapped].kind {
				for (name, sub) in fields {
					if let Some((_, fty)) = n.fields.iter().find(|(f, _)| f == name) {
						bind_pattern(sub, fty.target, types, reg, locals)?;
					} else {
						collect_unresolved_binders(sub, locals);
					}
				}
			}
			Ok(())
		}
	}
}

fn collect_unresolved_binders(pat: &Pattern, locals: &mut BTreeMap<Ident, TypeId>) {
	match pat {
		Pattern::Wildcard | Pattern::Const(_) | Pattern::Lit(_) => {}
		Pattern::Bind(name, _) => {
			locals.entry(name.clone()).or_default();
		}
		Pattern::At(name, _, inner) => {
			locals.entry(name.clone()).or_default();
			collect_unresolved_binders(inner, locals);
		}
		Pattern::Variant { payload, .. } => {
			if let Some(sub) = payload {
				collect_unresolved_binders(sub, locals);
			}
		}
		Pattern::Record { fields, .. } | Pattern::RawRecord { fields, .. } => {
			for (_, sub) in fields {
				collect_unresolved_binders(sub, locals);
			}
		}
	}
}

impl Definition {
	fn resolve_types(
		&self,
		self_id: TypeId,
		types: &TypeMap,
		reg: &Registry,
		out: &mut TypeUsageCollector,
	) -> Result<()> {
		let empty = BTreeMap::new();
		match &self.kind {
			mir::TypeKind::Native(native) => {
				let assert_value_ty = if native
					.specializer
					.as_ref()
					.is_some_and(|(s, _)| s.as_str() == "assert")
				{
					native
						.specialization
						.iter()
						.find(|(n, _)| n.as_str() == "Value")
						.map(|(_, t)| t.target)
				} else {
					None
				};
				for (n, r) in &native.ref_args {
					let mut arg_locals = BTreeMap::new();
					if n.as_str() == "assertion"
						&& let Some(vty) = assert_value_ty
					{
						arg_locals.insert(Ident::new("value"), vty);
					}
					Self::resolve_expr(self_id, types, reg, &arg_locals, r)
						.with_context(|| format!("argument {n:?}"))?;
				}
				for (_, sub) in native
					.specialization
					.iter()
					.chain(native.virtual_fields.iter())
				{
					Self::resolve_type_use(self_id, sub, types, reg, &empty, out)?;
				}
				// Determine union tag type if this native is an external/inline union so
				// `variant(name, match: <Pattern>) => ty` can bind pattern variables for `ty.args`.
				let union_tag_ty = if native
					.specializer
					.as_ref()
					.is_some_and(|(s, _)| s.as_str() == "union")
				{
					native
						.ref_args
						.iter()
						.find(|(n, _)| n.as_str() == "tag")
						.and_then(|(_, e)| e.ty())
						.or_else(|| {
							native
								.specialization
								.iter()
								.find(|(n, _)| n.as_str() == "Tag")
								.map(|(_, t)| t.target)
						})
				} else {
					None
				};
				for (idx, (_, sub)) in native.fields.iter().enumerate() {
					let mut arm_locals = BTreeMap::new();
					if let Some(tag_ty) = union_tag_ty {
						arm_locals.insert(Ident::new("tag"), tag_ty);
					}
					if let Some(tag_ty) = union_tag_ty
						&& let Some(item) = native.body.get(idx)
						&& let Some(Expr::Pattern(pat)) = item.arg("match")
					{
						bind_pattern(pat, tag_ty, types, reg, &mut arm_locals)?;
					}
					Self::resolve_type_use(self_id, sub, types, reg, &arm_locals, out)?;
				}
				for (idx, item) in native.body.iter().enumerate() {
					for (n, a) in &item.args {
						let scope = match native.fields.get(idx) {
							Some((_, held))
								if union_tag_ty.is_some()
									&& item.kind.as_str() == "default"
									&& n.as_str() == "value" =>
							{
								held.target
							}
							_ => self_id,
						};
						Self::resolve_expr(scope, types, reg, &empty, a)
							.with_context(|| format!("body item {:?} argument {n:?}", item.kind))?;
					}
				}
			}
			mir::TypeKind::Alias(ty) => {
				Self::resolve_type_use(self_id, ty, types, reg, &empty, out)?;
			}
		};
		Ok(())
	}

	/// Resolve the argument references of a single type-use (`target` plus the
	/// `args` bound to its params) in `scope`.
	fn resolve_type_use(
		scope: TypeId,
		ty: &mir::Type,
		types: &TypeMap,
		reg: &Registry,
		locals: &BTreeMap<Ident, TypeId>,
		out: &mut TypeUsageCollector,
	) -> Result<()> {
		for (name, arg) in &ty.args {
			if let Some(t) = Self::resolve_expr(scope, types, reg, locals, arg)? {
				out.used(ty.target, name, t);
			}
		}
		Ok(())
	}

	fn resolve_expr(
		scope: TypeId,
		types: &TypeMap,
		reg: &Registry,
		locals: &BTreeMap<Ident, TypeId>,
		e: &Expr,
	) -> Result<Option<TypeId>> {
		Ok(match e {
			Expr::Field(f) => Some(Self::resolve_ref(scope, types, reg, locals, f)?),
			Expr::Const(_) | Expr::Pattern(_) => None,
			Expr::Var(_, t) | Expr::Construct(t, _) => Some(*t),
			Expr::Rust(r) => Some(r.ty),
			Expr::Cast(e, t) | Expr::Typed(e, t) => {
				Self::resolve_expr(scope, types, reg, locals, e)?;
				Some(*t)
			}
			Expr::Binary(_, a, b) => {
				let a = Self::resolve_expr(scope, types, reg, locals, a)?;
				let b = Self::resolve_expr(scope, types, reg, locals, b)?;
				a.or(b)
			}
			Expr::Compare(_, a, b, ty) => {
				Self::resolve_expr(scope, types, reg, locals, a)?;
				Self::resolve_expr(scope, types, reg, locals, b)?;
				ty.is_valid().then_some(*ty)
			}
			Expr::Eq(a, b) => {
				Self::resolve_expr(scope, types, reg, locals, a)?;
				Self::resolve_expr(scope, types, reg, locals, b)?;
				None
			}
			Expr::Record(fields) => {
				for (_, e) in fields {
					Self::resolve_expr(scope, types, reg, locals, e)?;
				}
				None
			}
			Expr::List(items) | Expr::Call(_, items) => {
				for e in items {
					Self::resolve_expr(scope, types, reg, locals, e)?;
				}
				None
			}
			Expr::Match {
				scrutinee,
				arms,
				ty,
			} => {
				let scr_ty = Self::resolve_expr(scope, types, reg, locals, scrutinee)?
					.unwrap_or_default();
				let mut out_ty = ty.is_valid().then_some(*ty);
				for (pat, rhs) in arms {
					let mut arm_locals = locals.clone();
					bind_pattern(pat, scr_ty, types, reg, &mut arm_locals)?;
					let rhs_ty = Self::resolve_expr(scope, types, reg, &arm_locals, rhs)?;
					if out_ty.is_none() {
						out_ty = rhs_ty;
					}
				}
				out_ty
			}
		})
	}

	fn resolve_ref(
		from: TypeId,
		types: &TypeMap,
		reg: &Registry,
		locals: &BTreeMap<Ident, TypeId>,
		r: &Field,
	) -> Result<TypeId> {
		let mut cur = from;
		for (i, item) in r.0.iter().enumerate() {
			if item.from.get().is_valid() {
				assert_eq!(item.from.get(), cur);
			} else {
				item.from.set(cur);
			}
			match &item.segment {
				FieldRefSegment::Arg(name) => {
					assert_eq!(i, 0);
					let id = if let Some(&local_ty) = locals.get(name) {
						item.local.set(true);
						local_ty
					} else {
						types[from]
							.params
							.iter()
							.find(|f| &f.0 == name)
							.ok_or_else(|| {
								anyhow!(
									"unknown argument: {:?}, defined arguments: {:?}",
									name,
									types[from].params
								)
							})?
							.1
					};
					if !id.is_valid() {
						return Ok(id);
					}
					cur = id;
					if item.to.get().is_valid() {
						assert!(item.to.get() == cur);
					} else {
						item.to.set(cur);
					}
				}
				FieldRefSegment::Down { .. } | FieldRefSegment::Virtual(_) => {
					cur = types[cur].resolve_ref_single(cur, item.segment.clone(), types, reg)?;
					if !cur.is_valid() {
						return Ok(cur);
					}
					if item.to.get().is_valid() {
						assert!(item.to.get() == cur);
					} else {
						item.to.set(cur);
					}
				}
			}
		}
		Ok(cur)
	}

	fn resolve_ref_single(
		&self,
		self_id: TypeId,
		segment: FieldRefSegment,
		types: &TypeMap,
		reg: &Registry,
	) -> Result<TypeId> {
		let empty = BTreeMap::new();
		Ok(match (segment, &self.kind) {
			(FieldRefSegment::Virtual(name), mir::TypeKind::Native(native))
				if native.arg_virtuals.contains(&name) =>
			{
				let (_, r) = native
					.ref_args
					.iter()
					.find(|(n, _)| n == &name)
					.ok_or_else(|| {
						anyhow!("virtual {name:?} has no argument to take its type from")
					})?;
				Self::resolve_expr(self_id, types, reg, &empty, r)?
					.ok_or_else(|| anyhow!("argument {name:?} has no type for virtual {name:?}"))?
			}
			(
				FieldRefSegment::Virtual(name),
				mir::TypeKind::Native(NativeType { virtual_fields, .. }),
			) => {
				let (_, ty) = virtual_fields
					.iter()
					.find(|(cname, _)| cname == &name)
					.ok_or_else(|| {
						anyhow!("field not found: {name:?}, existing fields: {virtual_fields:?}")
					})?;
				ty.target
			}
			(
				FieldRefSegment::Down { to, .. },
				mir::TypeKind::Native(NativeType { fields, .. }),
			) => {
				let (_, ty) = fields
					.iter()
					.find(|(cname, _)| cname == &to)
					.ok_or_else(|| {
						anyhow!("field not found: {to:?}, existing fields: {fields:?}")
					})?;
				ty.target
			}
			(s, t) => bail!("type {:?} has no fields, but referenced {:?}", t, s),
		})
	}

	fn propogate_types(&mut self, i: TypeId, collector: &TypeUsageCollector) -> Result<()> {
		for (name, param) in self.params.iter_mut() {
			*param = match self.param_types.iter().find(|(n, _)| n == name) {
				Some((_, declared)) => *declared,
				None => collector.find_type(i, name).with_context(|| {
					format!("argument {name:?} of {}", self.name.readable_name())
				})?,
			};
		}
		Ok(())
	}

	fn assert_no_unresolved(&self) -> Result<()> {
		// A native's params may legitimately stay uninferred when every use passes a
		// constant (`buffer(count: 256)`): there is no referenced field to take the
		// type from. The generator falls back to a plain integer for them.
		if matches!(self.kind, mir::TypeKind::Native(_)) {
			return Ok(());
		}
		for (n, par) in self.params.iter() {
			ensure!(
				par.is_valid(),
				"parameter type was not resolved after all: {n:?}, all params: {:?}",
				self.params
			);
		}
		Ok(())
	}
}

pub fn resolve_types(types: &mut TypeMap, reg: &Registry) -> Result<()> {
	let mut collector = TypeUsageCollector::default();

	loop {
		collector.reset_validity();
		for (i, d) in types.0.iter() {
			d.resolve_types(*i, types, reg, &mut collector)
				.with_context(|| format!("in {:?}", d.name))?;
		}
		if collector.has_invalid && !collector.has_valid {
			let mut unresolved = Vec::new();
			for (i, d) in types.0.iter() {
				for (name, _) in d.params.iter() {
					if !collector.find_type(*i, name)?.is_valid() {
						unresolved.push(format!("{:?} argument {name:?}", d.name));
					}
				}
			}
			bail!(
				"type resolution stuck; could not infer a type for the following \
				 (most likely generic definitions that are never instantiated): {}",
				unresolved.join(", ")
			);
		} else if !collector.has_invalid && !collector.has_valid {
			break;
		}
		let names: BTreeMap<TypeId, String> = types
			.0
			.iter()
			.map(|(i, d)| (*i, d.name.readable_name()))
			.collect();
		for (i, d) in types.0.iter_mut() {
			d.propogate_types(*i, &collector).map_err(|e| {
				let mut msg = format!("{e:#}");
				for (id, name) in &names {
					msg = msg.replace(&format!("{id:?}"), name);
				}
				anyhow!("{msg}")
			})?;
		}
	}

	for d in types.0.values() {
		d.assert_no_unresolved()
			.with_context(|| format!("in {:?}", d.name))?;
	}

	Ok(())
}
