use anyhow::{Context, Result, bail, ensure};

use crate::{
	ast::{FieldRef, FieldRefSegment, Ident},
	hir::{BodyField, Expr, Namespace, NamespaceItem, TypeKind},
};

fn check_ref(
	r: &FieldRef,
	depth: usize,
	use_site: bool,
	bindings: &[(usize, Vec<Ident>)],
) -> Result<()> {
	let Some(target) = depth.checked_sub(r.up) else {
		bail!(
			"{r:?} goes up {} levels, its item is only {depth} deep in the def",
			r.up
		);
	};
	match r.path.0.first() {
		Some(FieldRefSegment::Arg(name)) => {
			let bound_here = bindings
				.iter()
				.any(|(d, bs)| *d == target && bs.contains(name));
			ensure!(
				target == 0 || bound_here,
				"{r:?} names an argument of an item {target} deep in the def, only the def itself has arguments"
			);
		}
		_ => ensure!(
			!use_site || r.up > 0,
			"{r:?} is an argument of its item and points at that item itself"
		),
	}
	Ok(())
}

fn check_expr(
	e: &Expr,
	depth: usize,
	use_site: bool,
	bindings: &mut Vec<(usize, Vec<Ident>)>,
) -> Result<()> {
	match e {
		Expr::Field(r) => check_ref(r, depth, use_site, bindings),
		Expr::Const(_) | Expr::Pattern(_) => Ok(()),
		Expr::Binary(_, a, b) => {
			check_expr(a, depth, use_site, bindings)?;
			check_expr(b, depth, use_site, bindings)
		}
		Expr::Cast(e, _) | Expr::Typed(e, _) => check_expr(e, depth, use_site, bindings),
		Expr::Record(fields) => fields
			.iter()
			.try_for_each(|(_, e)| check_expr(e, depth, use_site, bindings)),
		Expr::List(items) | Expr::Call(_, items) => items
			.iter()
			.try_for_each(|e| check_expr(e, depth, use_site, bindings)),
		Expr::Match(scrutinee, arms) => {
			check_expr(scrutinee, depth, use_site, bindings)?;
			for (pat, rhs) in arms {
				let bs = pat.bindings();
				let pushed = !bs.is_empty();
				if pushed {
					bindings.push((depth, bs));
				}
				let res = check_expr(rhs, depth, use_site, bindings);
				if pushed {
					bindings.pop();
				}
				res?;
			}
			Ok(())
		}
	}
}

fn arm_tag(f: &BodyField) -> Option<Ident> {
	matches!(f.kind.as_str(), "variant" | "default").then(|| Ident::new("tag"))
}

fn check_body(
	body: &[BodyField],
	depth: usize,
	bindings: &mut Vec<(usize, Vec<Ident>)>,
) -> Result<()> {
	for f in body {
		for (n, a) in &f.args {
			check_expr(a, depth, false, bindings)
				.with_context(|| format!("body item argument {n:?}"))?;
		}
		if let Some(t) = &f.ty {
			let mut bs = match f.args.get(&Ident::new("match")) {
				Some(Expr::Pattern(p)) => p.bindings(),
				_ => Vec::new(),
			};
			bs.extend(arm_tag(f));
			let pushed = !bs.is_empty();
			if pushed {
				bindings.push((depth, bs));
			}
			let res = check_kind(t, depth + 1, bindings)
				.with_context(|| format!("{:?}", f.name.as_ref().unwrap_or(&f.kind)));
			if pushed {
				bindings.pop();
			}
			res?;
		}
	}
	Ok(())
}

fn check_nested(
	items: &[(Ident, TypeKind)],
	body: Option<&[BodyField]>,
	depth: usize,
	bindings: &mut Vec<(usize, Vec<Ident>)>,
) -> Result<()> {
	for (idx, (n, t)) in items.iter().enumerate() {
		let mut bs = body
			.and_then(|b| b.get(idx))
			.and_then(|bf| bf.args.get(&Ident::new("match")))
			.and_then(|e| match e {
				Expr::Pattern(p) => Some(p.bindings()),
				_ => None,
			})
			.unwrap_or_default();
		bs.extend(body.and_then(|b| b.get(idx)).and_then(arm_tag));
		let pushed = !bs.is_empty();
		if pushed {
			bindings.push((depth, bs));
		}
		let res = check_kind(t, depth + 1, bindings).with_context(|| format!("{n:?}"));
		if pushed {
			bindings.pop();
		}
		res?;
	}
	Ok(())
}

fn check_kind(
	kind: &TypeKind,
	depth: usize,
	bindings: &mut Vec<(usize, Vec<Ident>)>,
) -> Result<()> {
	match kind {
		TypeKind::Reference(r) => {
			for (n, a) in &r.args {
				let pushed = n.as_str() == "assertion";
				if pushed {
					bindings.push((depth, vec![Ident::new("value")]));
				}
				let res =
					check_expr(a, depth, true, bindings).with_context(|| format!("argument {n:?}"));
				if pushed {
					bindings.pop();
				}
				res?;
			}
			for (n, t) in &r.types {
				check_kind(t, depth + 1, bindings).with_context(|| format!("type {n:?}"))?;
			}
			check_body(&r.body, depth, bindings)
		}
		TypeKind::Native(n) => {
			for (name, a) in &n.ref_args {
				let pushed = name.as_str() == "assertion";
				if pushed {
					bindings.push((depth, vec![Ident::new("value")]));
				}
				let res = check_expr(a, depth, true, bindings)
					.with_context(|| format!("argument {name:?}"));
				if pushed {
					bindings.pop();
				}
				res?;
			}
			check_body(&n.body, depth, bindings)?;
			check_nested(&n.fields, Some(&n.body), depth, bindings)?;
			check_nested(&n.virtual_fields, None, depth, bindings)?;
			check_nested(&n.specialization, None, depth, bindings)
		}
	}
}

fn check_ns(ns: &Namespace, path: &mut Vec<Ident>) -> Result<()> {
	for (name, item) in &ns.items {
		path.push(name.clone());
		match item {
			NamespaceItem::Inner(inner) => check_ns(inner, path)?,
			NamespaceItem::Type(t) => {
				if !matches!(&t.kind, TypeKind::Native(n) if n.is_template()) {
					let mut bindings = Vec::new();
					check_kind(&t.kind, 0, &mut bindings).with_context(|| {
						format!(
							"in {}",
							path.iter()
								.map(Ident::as_str)
								.collect::<Vec<_>>()
								.join("::")
						)
					})?;
				}
			}
		}
		path.pop();
	}
	Ok(())
}

pub fn check_levels(ns: &Namespace) -> Result<()> {
	check_ns(ns, &mut Vec::new())
}
