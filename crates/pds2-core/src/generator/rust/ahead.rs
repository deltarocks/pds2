use std::collections::BTreeSet;

use genco::lang::rust;
use genco::prelude::*;

use crate::codec::CodecRuntime;
use crate::generator::common::resolve_alias;
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::{CodecCx as _, RustCodecCx, Scalar};
use crate::struct_ir::{SeqLen, SumRepr, Type, resolve_struct_ir};

pub const ESTIMATE: &str = "estimate";

fn least(ctx: &RustCodecCx, id: TypeId) -> usize {
	CodecRuntime::new(ctx.core.elab).min_size("bytes", id)
}

fn structure(ctx: &RustCodecCx, id: TypeId) -> Type {
	resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, id).ty
}

fn composite(ctx: &RustCodecCx, id: TypeId) -> bool {
	let id = resolve_alias(ctx.core.types, id);
	match &ctx.core.types[id].kind {
		TypeKind::Native(n) => (n.specializer.as_ref())
			.is_some_and(|(name, _)| matches!(name.as_str(), "container" | "union")),
		_ => false,
	}
}

fn inline(ctx: &RustCodecCx, id: TypeId) -> (BTreeSet<TypeId>, bool) {
	fn visit(ctx: &RustCodecCx, ty: &Type, seen: &mut BTreeSet<TypeId>, varies: &mut bool) {
		match ty {
			Type::Prim(_) => *varies |= ty.as_scalar() == Some(Scalar::String),
			Type::Seq { .. } | Type::Map { .. } => *varies = true,
			Type::Ref { id, .. } => {
				let id = resolve_alias(ctx.core.types, *id);
				if seen.insert(id) {
					visit(ctx, &structure(ctx, id), seen, varies);
				}
			}
			Type::Product(fields) => {
				for f in fields {
					visit(ctx, &f.ty, seen, varies);
				}
			}
			Type::Sum {
				repr: SumRepr::Bool,
				..
			} => {}
			Type::Sum { variants, .. } => {
				*varies = true;
				for v in variants {
					visit(ctx, &v.payload, seen, varies);
				}
			}
		}
	}
	let (mut seen, mut varies) = (BTreeSet::new(), false);
	visit(ctx, &structure(ctx, id), &mut seen, &mut varies);
	(seen, varies)
}

pub fn estimated(ctx: &RustCodecCx, id: TypeId) -> bool {
	if ctx.wire.bit_sized() || !composite(ctx, id) {
		return false;
	}
	let id = resolve_alias(ctx.core.types, id);
	let (inside, varies) = inline(ctx, id);
	varies && !inside.contains(&id)
}

pub struct Estimate {
	pub least: usize,
	pub more: Vec<rust::Tokens>,
}

impl Estimate {
	pub fn tokens(self) -> rust::Tokens {
		let mut parts = self.more;
		if self.least > 0 || parts.is_empty() {
			parts.insert(0, quote!($(self.least.to_string())));
		}
		quote!($(for p in parts join( + ) => $p))
	}
}

fn times(count: rust::Tokens, item: usize) -> Vec<rust::Tokens> {
	match item {
		0 => vec![],
		1 => vec![count],
		n => vec![quote!($count * $(n.to_string()))],
	}
}

pub fn estimate(
	ctx: &RustCodecCx,
	id: TypeId,
	value: rust::Tokens,
	place: rust::Tokens,
) -> Estimate {
	if estimated(ctx, id) {
		let name = ctx.func(ESTIMATE);
		return Estimate {
			least: 0,
			more: vec![quote!($(ctx.core.names.item(id, &name))($value))],
		};
	}
	let least_of = |ty: &Type| match ty {
		Type::Ref { id, .. } => least(ctx, *id),
		_ => 0,
	};
	let more = match structure(ctx, id) {
		ty if ty.as_scalar() == Some(Scalar::String) => vec![quote!($place.len())],
		Type::Seq {
			elem,
			len: SeqLen::Dynamic,
		} => {
			let item = match elem.as_scalar() {
				Some(Scalar::U8) => 1,
				_ => least_of(&elem),
			};
			times(quote!($place.len()), item)
		}
		Type::Map { key, value: item } => {
			times(quote!($place.len()), least_of(&key) + least_of(&item))
		}
		Type::Sum {
			repr: SumRepr::Option,
			variants,
			..
		} => {
			let inner = variants.iter().find_map(|v| match &v.payload {
				Type::Ref { id, .. } => Some(*id),
				_ => None,
			});
			match inner {
				Some(id) => {
					let inner = estimate(ctx, id, quote!(v), quote!(v)).tokens();
					vec![quote!($place.iter().map(|v| $inner).sum::<usize>())]
				}
				None => vec![],
			}
		}
		_ => vec![],
	};
	Estimate {
		least: least(ctx, id),
		more,
	}
}

pub fn sum(parts: impl IntoIterator<Item = Estimate>) -> Estimate {
	parts.into_iter().fold(
		Estimate {
			least: 0,
			more: vec![],
		},
		|mut all, part| {
			all.least += part.least;
			all.more.extend(part.more);
			all
		},
	)
}

pub fn reserve(ctx: &RustCodecCx) -> rust::Tokens {
	if ctx.wire.bit_sized() {
		return quote!();
	}
	let id = ctx.core.id;
	match (least(ctx, id), estimated(ctx, id)) {
		(0, _) | (1, false) => quote!(),
		(n, false) => quote!(output.reserve($(n.to_string()));),
		(n, true) => {
			quote!(output.reserve_for($(n.to_string()), || $(ctx.func(ESTIMATE))(_0));)
		}
	}
}

pub fn reserve_items(ctx: &RustCodecCx, prefix: Option<TypeId>, item: usize) -> rust::Tokens {
	if ctx.wire.bit_sized() || item == 0 {
		return quote!();
	}
	let size = Estimate {
		least: prefix.map_or(0, |id| least(ctx, id)),
		more: times(quote!(_0.len()), item),
	};
	quote!(output.reserve($(size.tokens()));)
}

pub fn least_of(ctx: &RustCodecCx, id: TypeId) -> usize {
	match ctx.wire.bit_sized() {
		true => 0,
		false => least(ctx, id),
	}
}
