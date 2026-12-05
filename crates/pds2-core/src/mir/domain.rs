use anyhow::{Result, bail};

use crate::ast::Ident;
use crate::generator::boxing::visit_type;
use crate::hir::TypeId;
use crate::mir::{NativeType, TypeKind, TypeMap};
use crate::specializer::{Domain, Embed, Registry, SlotVisitor, VALUE, Wire, specialization_use};

fn show(w: Wire) -> &'static str {
	match w {
		Wire::Bytes => "bytes",
		Wire::Bits => "bits",
	}
}

fn native_domain(reg: &Registry, n: &NativeType) -> Domain {
	let name = n
		.attr("encoding")
		.and_then(|a| a.first())
		.or(n.specializer.as_ref().map(|(s, _)| s));
	name.and_then(|name| reg.domain_of(n, name.as_str()))
		.unwrap_or(Domain::On(Wire::Bytes))
}

pub fn wire(types: &TypeMap, reg: &Registry, mut id: TypeId) -> Option<Wire> {
	for _ in 0..64 {
		match &types[id].kind {
			TypeKind::Alias(t) => id = t.target,
			TypeKind::Native(n) if n.is_void => return None,
			TypeKind::Native(n) => match native_domain(reg, n) {
				Domain::On(w) | Domain::Cross { outer: w, .. } => return Some(w),
				Domain::Inherit => id = specialization_use(n, VALUE)?.target,
			},
		}
	}
	None
}

fn inner(types: &TypeMap, reg: &Registry, id: TypeId) -> Option<Option<Wire>> {
	match &types[id].kind {
		TypeKind::Native(n) => match native_domain(reg, n) {
			Domain::Cross { inner, .. } => Some(Some(inner)),
			Domain::Inherit => Some(None),
			Domain::On(_) => None,
		},
		TypeKind::Alias(_) => Some(None),
	}
}

struct Slots(Vec<TypeId>);

impl SlotVisitor for Slots {
	fn slot(&mut self, _name: &Ident, target: TypeId, _embed: Embed) {
		self.0.push(target);
	}
}

pub fn check(types: &TypeMap, reg: &Registry) -> Result<()> {
	for (id, def) in &types.0 {
		let Some(outer) = wire(types, reg, *id) else {
			continue;
		};
		let expected = match inner(types, reg, *id) {
			Some(Some(inner)) => inner,
			Some(None) => continue,
			None => outer,
		};
		let mut slots = Slots(Vec::new());
		visit_type(types, reg, *id, &mut slots)?;
		if let TypeKind::Native(n) = &def.kind {
			slots
				.0
				.extend(n.specialization.iter().map(|(_, t)| t.target));
		}
		for child in slots.0 {
			let Some(got) = wire(types, reg, child) else {
				continue;
			};
			if got != expected {
				let crossing = match expected {
					Wire::Bytes => "bits",
					Wire::Bits => "octets",
				};
				bail!(
					"{} is a {} type, but {} holds {} types: put `{crossing} =>` before it",
					types[child].name.readable_name(),
					show(got),
					def.name.readable_name(),
					show(expected)
				);
			}
		}
	}
	Ok(())
}
