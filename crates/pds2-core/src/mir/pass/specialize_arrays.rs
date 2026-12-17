use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Ident;
use crate::hir::TypeId;
use crate::mir::{Definition, Expr, Type, TypeKind, TypeMap, Value};
use crate::specializer::Registry;
use crate::specializer::expr::Elaborator;

fn is_sized_array(def: &Definition) -> bool {
	matches!(
		&def.kind,
		TypeKind::Native(n)
			if matches!(
				n.specializer.as_ref().map(|(s, v)| (s.as_str(), v.as_str())),
				Some(("array", "sized"))
			)
	)
}

fn is_pure_const(e: &Expr) -> bool {
	let mut ok = true;
	e.walk(&mut |x| {
		if matches!(x, Expr::Field(_) | Expr::Var(..) | Expr::Pattern(_)) {
			ok = false;
		}
	});
	ok
}

fn eval_const_count(types: &TypeMap, reg: &Registry, e: &Expr) -> Option<usize> {
	if !is_pure_const(e) {
		return None;
	}
	let elab = Elaborator::new(types, reg);
	let val = match e {
		Expr::Const(_) => e.clone(),
		_ => elab.elaborate(e.clone()).ok()?,
	};
	elab.count(&val).ok()
}

fn for_each_use_mut(def: &mut Definition, f: &mut impl FnMut(&mut Type)) {
	match &mut def.kind {
		TypeKind::Alias(t) => f(t),
		TypeKind::Native(n) => {
			for (_, t) in &mut n.specialization {
				f(t);
			}
			for (_, t) in &mut n.fields {
				f(t);
			}
			for (_, t) in &mut n.virtual_fields {
				f(t);
			}
		}
	}
}

fn collect_refs(def: &Definition, out: &mut BTreeSet<TypeId>) {
	for (_, t) in def.params.iter().chain(&def.param_types) {
		out.insert(*t);
	}
	match &def.kind {
		TypeKind::Alias(t) => {
			out.insert(t.target);
		}
		TypeKind::Native(n) => {
			for (_, t) in n
				.specialization
				.iter()
				.chain(&n.fields)
				.chain(&n.virtual_fields)
			{
				out.insert(t.target);
			}
			for (_, t) in &n.arg_types {
				out.insert(*t);
			}
		}
	}
	for e in def.exprs() {
		e.walk(&mut |x| {
			if let Some(t) = x.ty() {
				out.insert(t);
			}
		});
	}
}

/// Monomorphizes `array::sized` uses whose `count` is a compile-time constant into
/// dedicated fixed-size array definitions (with `count` baked into `ref_args` and
/// removed from `params`/use-site `args`), so backends can emit `[T; N]` / `Box<[T; N]>`.
pub fn specialize_arrays(types: &mut TypeMap, reg: &Registry) {
	let mut next_id = types
		.0
		.keys()
		.copied()
		.max()
		.unwrap_or_default()
		.next();
	let mut existing_names: BTreeSet<(Vec<Ident>, Ident)> = types
		.0
		.values()
		.map(|d| (d.name.path.clone(), d.name.item.clone()))
		.collect();
	let mut cache: BTreeMap<(TypeId, usize), TypeId> = BTreeMap::new();
	let mut origins: BTreeSet<TypeId> = BTreeSet::new();

	loop {
		let ids: Vec<TypeId> = types.0.keys().copied().collect();
		let mut plans: Vec<(TypeId, Vec<(usize, TypeId, usize)>)> = Vec::new();
		for id in &ids {
			let mut hits = Vec::new();
			let def = &types.0[id];
			let mut idx = 0usize;
			let mut check = |u: &Type| {
				let i = idx;
				idx += 1;
				if !types.0.get(&u.target).is_some_and(is_sized_array) {
					return;
				}
				let Some((_, count_expr)) = u.args.iter().find(|(n, _)| n.as_str() == "count")
				else {
					return;
				};
				if let Some(n) = eval_const_count(types, reg, count_expr) {
					hits.push((i, u.target, n));
				}
			};
			match &def.kind {
				TypeKind::Alias(t) => check(t),
				TypeKind::Native(n) => {
					for (_, t) in n
						.specialization
						.iter()
						.chain(&n.fields)
						.chain(&n.virtual_fields)
					{
						check(t);
					}
				}
			}
			if !hits.is_empty() {
				plans.push((*id, hits));
			}
		}

		if plans.is_empty() {
			break;
		}

		for (_, hits) in &plans {
			for &(_, target, count) in hits {
				if cache.contains_key(&(target, count)) {
					continue;
				}
				let mut def = types.0[&target].clone();
				let base = format!("{}_{count}", def.name.item.as_str());
				let mut candidate = base.clone();
				let mut suffix = 2usize;
				while existing_names.contains(&(def.name.path.clone(), Ident::new(&candidate))) {
					candidate = format!("{base}_{suffix}");
					suffix += 1;
				}
				def.name.item = Ident::new(&candidate);
				existing_names.insert((def.name.path.clone(), def.name.item.clone()));
				def.params.retain(|(n, _)| n.as_str() != "count");
				def.param_types.retain(|(n, _)| n.as_str() != "count");
				if let TypeKind::Native(native) = &mut def.kind {
					native.ref_args.retain(|(n, _)| n.as_str() != "count");
					native
						.ref_args
						.push((Ident::new("count"), Expr::Const(Value::Signed(count as i128))));
				}
				let new_id = next_id;
				next_id = next_id.next();
				types.0.insert(new_id, def);
				cache.insert((target, count), new_id);
				origins.insert(target);
			}
		}

		for (id, hits) in plans {
			let mut hits = hits.into_iter().peekable();
			let mut idx = 0usize;
			let mut spec_rewrites: Vec<(TypeId, TypeId)> = Vec::new();
			let def = types.0.get_mut(&id).expect("def exists");
			let spec_len = match &def.kind {
				TypeKind::Native(n) => n.specialization.len(),
				TypeKind::Alias(_) => 0,
			};
			for_each_use_mut(def, &mut |u| {
				let i = idx;
				idx += 1;
				if let Some(&(hit_idx, target, count)) = hits.peek()
					&& hit_idx == i
				{
					hits.next();
					let new_id = cache[&(target, count)];
					if i < spec_len {
						spec_rewrites.push((target, new_id));
					}
					u.target = new_id;
					u.args.retain(|(n, _)| n.as_str() != "count");
				}
			});
			if !spec_rewrites.is_empty()
				&& let TypeKind::Native(n) = &mut def.kind
			{
				for (_, ty) in &mut n.arg_types {
					if let Some(&(_, new_id)) = spec_rewrites.iter().find(|(old, _)| old == ty) {
						*ty = new_id;
					}
				}
			}
		}
	}

	if !origins.is_empty() {
		let mut referenced = BTreeSet::new();
		for (id, def) in &types.0 {
			if !origins.contains(id) {
				collect_refs(def, &mut referenced);
			}
		}
		for origin in origins {
			if !referenced.contains(&origin) {
				types.0.remove(&origin);
			}
		}
	}
}
