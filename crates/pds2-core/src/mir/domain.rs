use anyhow::{Result, bail};

use crate::ast::Ident;
use crate::generator::boxing::visit_type;
use crate::hir::TypeId;
use crate::mir::{NativeType, TypeKind, TypeMap};
use crate::specializer::{Embed, Registry, SlotVisitor, VALUE, Wire, specialization_use};

fn encoding<'n>(n: &'n NativeType) -> Option<&'n Ident> {
	n.attr("encoding")
		.and_then(|a| a.first())
		.or(n.specializer.as_ref().map(|(s, _)| s))
}

fn own(reg: &Registry, n: &NativeType) -> Wire {
	encoding(n)
		.and_then(|name| reg.encoder_codecs_of(n, name.as_str()).first().copied())
		.map_or(Wire::Bytes, |codec| reg.codec_wire(codec))
}

pub fn wire(types: &TypeMap, reg: &Registry, mut id: TypeId) -> Option<Wire> {
	for _ in 0..64 {
		match &types[id].kind {
			TypeKind::Alias(t) => id = t.target,
			TypeKind::Native(n) if n.is_void => return None,
			TypeKind::Native(n) => {
				if encoding(n).is_some_and(|name| reg.is_transparent_of(n, name.as_str())) {
					id = specialization_use(n, VALUE)?.target;
				} else {
					return Some(own(reg, n));
				}
			}
		}
	}
	None
}

fn inner(types: &TypeMap, reg: &Registry, id: TypeId) -> Option<Option<Wire>> {
	match &types[id].kind {
		TypeKind::Native(n) => {
			let name = encoding(n)?;
			if let Some(inner) = reg.crossing_of(n, name.as_str()) {
				Some(Some(inner))
			} else if reg.is_transparent_of(n, name.as_str()) {
				Some(None)
			} else {
				None
			}
		}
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
				let hint = match reg.crossing_between(expected, got) {
					Some(crossing) => format!(": put `{crossing} =>` before it"),
					None => String::new(),
				};
				bail!(
					"{} is a {} type, but {} holds {} types{hint}",
					types[child].name.readable_name(),
					got.name(),
					def.name.readable_name(),
					expected.name()
				);
			}
		}
	}
	Ok(())
}
