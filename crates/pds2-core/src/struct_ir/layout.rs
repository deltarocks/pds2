use crate::hir::TypeId;
use crate::mir;
use crate::specializer::{Members, SlotVisitor};

use super::ir::{StructEnv, StructIr, StructLowering, SumRepr, Type};

pub const MAX_STACK_ARRAY: usize = 128;

pub fn visit_with(
	lowering: &(impl StructLowering + ?Sized),
	native: &mir::NativeType,
	v: &mut dyn SlotVisitor,
) {
	if let Ok(ir) = lowering.lower_struct(&StructEnv::native_only(TypeId::default(), native)) {
		visit_struct_ir(&ir, v);
	}
}

pub fn members_with(lowering: &(impl StructLowering + ?Sized), native: &mir::NativeType) -> Members {
	lowering
		.lower_struct(&StructEnv::native_only(TypeId::default(), native))
		.map(|ir| members_of_struct_ir(&ir))
		.unwrap_or_default()
}

/// Recursively visit all `Type::Ref` slots in `ir` for recursion/boxing analysis.
pub fn visit_struct_ir(ir: &StructIr, v: &mut dyn SlotVisitor) {
	visit_type(&ir.ty, v);
}

pub fn visit_type(ty: &Type, v: &mut dyn SlotVisitor) {
	match ty {
		Type::Prim(_) => {}
		Type::Ref { id, slot, embed } => {
			if let Some(slot) = slot {
				v.slot(slot, *id, *embed);
			}
		}
		Type::Product(fields) => {
			for f in fields {
				if f.is_stored() {
					visit_type(&f.ty, v);
				}
			}
		}
		Type::Sum { variants, .. } => {
			for var in variants {
				visit_type(&var.payload, v);
			}
		}
		Type::Seq { elem, .. } => {
			visit_type(elem, v);
		}
		Type::Map { key, value } => {
			visit_type(key, v);
			visit_type(value, v);
		}
	}
}

/// Collect member identifiers (fields, variants, nested enum types) of `ir` for name sanitization.
pub fn members_of_struct_ir(ir: &StructIr) -> Members {
	let mut out = Members::default();
	if ir.nominal {
		collect_members(&ir.ty, &mut out);
	}
	out
}

fn collect_members(ty: &Type, out: &mut Members) {
	match ty {
		Type::Product(fields) => {
			for f in fields {
				if !f.is_stored() {
					continue;
				}
				if let Some(name) = &f.name
					&& !out.fields.contains(name)
				{
					out.fields.push(name.clone());
				}
				collect_nested_sums(&f.ty, out);
			}
		}
		Type::Sum {
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
			..
		} => {
			for var in variants {
				if !out.variants.contains(&var.name) {
					out.variants.push(var.name.clone());
				}
			}
		}
		_ => {}
	}
}

fn collect_nested_sums(ty: &Type, out: &mut Members) {
	match ty {
		Type::Sum {
			name: Some(group),
			variants,
			repr: SumRepr::Tagged | SumRepr::UntaggedTs,
		} => {
			if !out.types.contains(group) {
				out.types.push(group.clone());
			}
			for var in variants {
				if !out.variants.contains(&var.name) {
					out.variants.push(var.name.clone());
				}
			}
		}
		Type::Sum {
			variants,
			repr: SumRepr::Option,
			..
		} => {
			for v in variants {
				collect_nested_sums(&v.payload, out);
			}
		}
		Type::Seq { elem, .. } => collect_nested_sums(elem, out),
		_ => {}
	}
}
