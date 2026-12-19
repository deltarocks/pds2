use std::collections::{BTreeMap, BTreeSet, HashSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::ast::{FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::mir::{self, Expr, TypeKind, TypeMap};
use crate::specializer::{Scalar, expr::Elaborator};

/// Sanitize an arbitrary string (`minecraft:foo`) into an identifier, mirroring the
/// upgrade-side variant naming.
pub fn sanitize(key: &str) -> String {
	let mut out: String = key
		.chars()
		.map(|c| {
			if c.is_ascii_alphanumeric() || c == '_' {
				c
			} else {
				'_'
			}
		})
		.collect();
	if out.is_empty() {
		out.push('_');
	}
	if out
		.chars()
		.next()
		.map(|c| c.is_ascii_digit())
		.unwrap_or(false)
	{
		out.insert(0, 'v');
	}
	out
}

pub fn local(name: &Ident) -> String {
	format!("f_{}", name.as_str())
}

pub fn bind_local(name: &Ident) -> String {
	format!("b_{}", sanitize(name.as_str()))
}

pub fn arg_local(name: &Ident) -> String {
	format!("a_{}", sanitize(name.as_str()))
}

#[derive(Default)]
pub struct Elaborated {
	exprs: BTreeMap<TypeId, Vec<Expr>>,
	cast_to: BTreeMap<TypeId, Vec<TypeId>>,
}
impl Elaborated {
	pub fn exprs(&self, id: TypeId) -> &[Expr] {
		self.exprs.get(&id).map_or(&[], Vec::as_slice)
	}
	pub fn cast_to(&self, id: TypeId) -> &[TypeId] {
		self.cast_to.get(&id).map_or(&[], Vec::as_slice)
	}
}

pub fn elaborate(elab: &Elaborator) -> Result<Elaborated> {
	let mut out = Elaborated::default();
	let mut casts: BTreeMap<TypeId, BTreeSet<TypeId>> = BTreeMap::new();
	for (id, def) in &elab.types.0 {
		let exprs = elab
			.exprs(*id)
			.with_context(|| format!("in {:?}", def.name))?;
		for e in &exprs {
			e.walk(&mut |x| {
				if let Expr::Cast(inner, to) = x
					&& let Some(from) = inner.ty()
				{
					casts.entry(elab.resolve(from)).or_default().insert(*to);
				}
			});
		}
		if !exprs.is_empty() {
			out.exprs.insert(*id, exprs);
		}
	}
	out.cast_to = casts
		.into_iter()
		.map(|(k, v)| (k, v.into_iter().collect()))
		.collect();
	Ok(out)
}

pub fn virtuals_used(input: &TypeMap) -> HashSet<(TypeId, Ident)> {
	let mut out = HashSet::new();
	let mut scan = |e: &Expr| {
		e.walk(&mut |e| {
			let Expr::Field(f) = e else {
				return;
			};
			for item in &f.0 {
				if let FieldRefSegment::Virtual(n) = &item.segment {
					out.insert((item.from.get(), n.clone()));
				}
			}
		})
	};
	for def in input.0.values() {
		let mut uses: Vec<&mir::Type> = Vec::new();
		match &def.kind {
			TypeKind::Native(n) => {
				uses.extend(n.specialization.iter().map(|(_, t)| t));
				uses.extend(n.fields.iter().map(|(_, t)| t));
				uses.extend(n.virtual_fields.iter().map(|(_, t)| t));
				for (_, e) in &n.ref_args {
					scan(e);
				}
				for item in &n.body {
					for (_, a) in &item.args {
						scan(a);
					}
				}
			}
			TypeKind::Alias(t) => uses.push(t),
		}
		for u in uses {
			for (_, arg) in &u.args {
				scan(arg);
			}
		}
	}
	out
}

pub type Codecs = BTreeMap<TypeId, Vec<Ident>>;

pub fn supported_codecs<R: crate::specializer::Repr>(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
	mut id: TypeId,
) -> Vec<&'static str> {
	loop {
		match &input[id].kind {
			TypeKind::Alias(t) => id = t.target,
			TypeKind::Native(n) if n.is_void => {
				return reg.all_wire_codecs::<R>();
			}
			TypeKind::Native(n) if n.specializer.is_none() => {
				let wire = crate::mir::domain::wire(input, reg, id)
					.unwrap_or(crate::specializer::Wire::Bytes);
				return reg.wire_codecs::<R>(wire);
			}
			TypeKind::Native(n) => {
				return reg.functions_as::<R>(n).iter().map(|(c, _)| *c).collect();
			}
		}
	}
}

fn unsupported<R: crate::specializer::Repr>(input: &TypeMap, reg: &crate::specializer::Registry, mut id: TypeId) -> bool {
	loop {
		match &input[id].kind {
			TypeKind::Alias(t) => id = t.target,
			TypeKind::Native(n) => {
				return !n.is_void
					&& n.specializer.is_some()
					&& reg.codegen_as::<R>(n).is_some()
					&& reg.any_functions(n);
			}
		}
	}
}

pub fn codecs<R: crate::specializer::Repr>(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
) -> Result<Codecs> {
	let repr = Ident::new(&crate::specializer::repr_name::<R>());
	let declared = |def: &'_ mir::Definition| -> Vec<Ident> {
		def.reprs.get(&repr).cloned().unwrap_or_default()
	};
	let mut roots: Vec<(TypeId, Ident)> = Vec::new();
	for (root, def) in &input.0 {
		roots.extend(declared(def).into_iter().map(|codec| (*root, codec)));
	}
	if R::TEST_ROOTS {
		for (id, codec) in checked_types(input) {
			let codec = match codec {
				Some(codec) => Ident::new(&codec),
				None => match input[id].reprs.get(&repr).and_then(|c| c.first()) {
					Some(codec) => codec.clone(),
					None => match supported_codecs::<R>(input, reg, id).first() {
						Some(codec) => Ident::new(codec),
						None => continue,
					},
				},
			};
			roots.push((id, codec));
		}
	}
	let mut out = Codecs::new();
	let mut seen = BTreeSet::new();
	for (root, codec) in &roots {
		let mut queue = vec![(*root, codec.clone())];
		while let Some((id, codec)) = queue.pop() {
			if !seen.insert((id, codec.clone())) {
				continue;
			}
			let supported = supported_codecs::<R>(input, reg, id);
			let codec = if supported.contains(&codec.as_str()) {
				let set = out.entry(id).or_default();
				if !set.contains(&codec) {
					set.push(codec.clone());
				}
				codec
			} else if id == *root {
				ensure!(
					reg.knows_codec(codec.as_str()),
					"{:?} asks for an unknown codec {codec:?}",
					input[id].name
				);
				ensure!(
					supported.is_empty() && !unsupported::<R>(input, reg, id),
					"{:?} has no {codec:?} codec in {}",
					input[id].name,
					crate::specializer::repr_name::<R>()
				);
				codec
			} else {
				ensure!(
					supported.is_empty() && !unsupported::<R>(input, reg, id),
					"{:?} has no {codec:?} codec, reached from {:?}",
					input[id].name,
					input[*root].name
				);
				codec
			};
			let codec = match &input[id].kind {
				TypeKind::Native(n) => n
					.specializer
					.as_ref()
					.and_then(|(s, _)| reg.crossing_codec_of(n, s.as_str()))
					.map_or(codec, Ident::new),
				TypeKind::Alias(_) => codec,
			};
			queue.extend(
				super::views::children(input, reg, id)?
					.into_iter()
					.map(|child| (child, codec.clone())),
			);
		}
	}
	let rooted = !out.is_empty();
	for (id, def) in &input.0 {
		let supported = supported_codecs::<R>(input, reg, *id);
		if matches!(&def.kind, TypeKind::Native(n) if n.is_error) {
			continue;
		}
		if matches!(&def.kind, TypeKind::Native(n) if n.specializer.is_none()) {
			if !rooted {
				continue;
			}
			out.insert(*id, supported.iter().map(|c| Ident::new(c)).collect());
		} else if let Some(set) = out.get_mut(id)
			&& declared(def).is_empty()
		{
			set.sort_by_key(|c| supported.iter().position(|s| *s == c.as_str()));
		}
	}
	Ok(out)
}

fn checked_types(input: &TypeMap) -> Vec<(TypeId, Option<String>)> {
	let named = |args: &[Expr]| match args {
		[_, codec] => crate::specializer::check::codec_name(codec).ok(),
		_ => None,
	};
	let mut out = Vec::new();
	for e in input.1.values() {
		e.walk(&mut |e| match e {
			Expr::Call(_, args) => {
				if let (Some(codec), Some(ty)) = (named(args), args[0].ty()) {
					out.push((ty, Some(codec)));
				}
			}
			Expr::Typed(inner, ty) | Expr::Cast(inner, ty) => match &**inner {
				Expr::Call(_, args) => out.push((*ty, named(args))),
				_ => out.push((*ty, None)),
			},
			e => out.extend(e.ty().map(|ty| (ty, None))),
		});
	}
	out.retain(|(ty, _)| ty.is_valid());
	out
}

pub fn check_nominals(input: &TypeMap) -> Result<()> {
	for def in input.0.values() {
		if def.nominal {
			let TypeKind::Alias(target) = &def.kind else {
				bail!("nominal on {:?}, which is not an alias", def.name);
			};
			let mut leaf = target.target;
			while let TypeKind::Alias(t) = &input[leaf].kind {
				leaf = t.target;
			}
			let plain = match &input[leaf].kind {
				TypeKind::Native(n) => {
					n.specializer.is_none()
						&& n.scalar.as_ref().is_none_or(|s| {
							Scalar::parse(s.as_str())
								.is_some_and(|s| s.is_number() || s == Scalar::Bool)
						})
				}
				TypeKind::Alias(_) => false,
			};
			ensure!(
				def.params.is_empty() && target.args.is_empty() && plain,
				"nominal {:?} should name a number, bool or opaque native without arguments",
				def.name
			);
		}
		for e in def.exprs() {
			let mut wrapped = None;
			e.walk(&mut |e| {
				if !matches!(e, Expr::Construct(..))
					&& let Some(t) = e.ty().filter(|t| t.is_valid() && input[*t].nominal)
				{
					wrapped = Some(t);
				}
			});
			if let Some(t) = wrapped {
				bail!(
					"nominal {:?} is used in an expression of {:?}",
					input[t].name,
					def.name
				);
			}
		}
	}
	Ok(())
}

pub fn scalar_of(input: &TypeMap, id: TypeId) -> Option<Scalar> {
	match &input[id].kind {
		TypeKind::Native(n) => n.scalar.as_ref().and_then(|s| Scalar::parse(s.as_str())),
		TypeKind::Alias(t) => scalar_of(input, t.target),
	}
}
