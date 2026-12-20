use crate::ast::Ident;
use crate::hir::TypeId;
use crate::mir;
use crate::specializer::{
	DataShape, Embed, EncodeCheck, EnumVariantShape, Members, Registry, Scalar, SlotVisitor,
};

use super::ir::{
	FloatWidth, Prim, SeqLen, StructEnv, StructIr, StructLowering, SumRepr, Type,
};

pub const MAX_STACK_ARRAY: usize = 128;

pub fn visit_with(
	lowering: &impl StructLowering,
	native: &mir::NativeType,
	v: &mut dyn SlotVisitor,
) {
	if let Ok(ir) = lowering.lower_struct(&StructEnv::native_only(TypeId::default(), native)) {
		visit_struct_ir(&ir, v);
	}
}

pub fn members_with(lowering: &impl StructLowering, native: &mir::NativeType) -> Members {
	lowering
		.lower_struct(&StructEnv::native_only(TypeId::default(), native))
		.map(|ir| members_of_struct_ir(&ir))
		.unwrap_or_default()
}

pub fn data_shape_with(
	lowering: &impl StructLowering,
	types: &mir::TypeMap,
	reg: &Registry,
	id: TypeId,
	native: &mir::NativeType,
) -> DataShape {
	data_shape_with_check(lowering, types, reg, id, native, |_, _, _, _| None)
}

pub fn data_shape_with_check(
	lowering: &impl StructLowering,
	types: &mir::TypeMap,
	reg: &Registry,
	id: TypeId,
	native: &mir::NativeType,
	check: impl FnOnce(&mir::TypeMap, &Registry, TypeId, &mir::NativeType) -> Option<EncodeCheck>,
) -> DataShape {
	lowering
		.lower_struct(&StructEnv::full(types, reg, id, native))
		.map(|ir| struct_ir_to_data_shape(&ir, check(types, reg, id, native)))
		.unwrap_or(DataShape::Auto)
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

/// Project `StructIr` to the `DataShape` consumed by `rust_codec` / `ts_codec`.
pub fn struct_ir_to_data_shape(ir: &StructIr, check: Option<EncodeCheck>) -> DataShape {
	match &ir.ty {
		Type::Prim(Prim::Int { scalar, .. }) => DataShape::Scalar(*scalar),
		Type::Prim(Prim::Float(FloatWidth::F32)) => DataShape::Scalar(Scalar::F32),
		Type::Prim(Prim::Float(FloatWidth::F64)) => DataShape::Scalar(Scalar::F64),
		Type::Prim(Prim::String) => DataShape::String,
		Type::Ref { id, .. } => DataShape::Transparent(*id),
		Type::Seq { elem, len } => {
			if ir.ty.is_bytes() {
				return DataShape::Bytes { check };
			}
			let Type::Ref { id, .. } = elem.as_ref() else {
				return DataShape::Auto;
			};
			match len {
				SeqLen::Dynamic => DataShape::List { elem: *id, check },
				SeqLen::Fixed(n) => DataShape::FixedArray {
					elem: *id,
					len: *n,
					boxed: *n > MAX_STACK_ARRAY,
				},
			}
		}
		Type::Map { key, value } => match (key.as_ref(), value.as_ref()) {
			(Type::Ref { id: k, .. }, Type::Ref { id: v, .. }) => DataShape::Map {
				key: *k,
				value: *v,
			},
			_ => DataShape::Auto,
		},
		Type::Product(fields) => {
			if !ir.nominal && fields.is_empty() {
				return DataShape::Unit;
			}
			let mut out = Vec::new();
			for f in fields {
				if !f.is_stored() {
					continue;
				}
				let Some(name) = &f.name else {
					return DataShape::Auto;
				};
				let Type::Ref { id, .. } = &f.ty else {
					return DataShape::Auto;
				};
				out.push((name.clone(), *id));
			}
			DataShape::Record { fields: out }
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => DataShape::Scalar(Scalar::Bool),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => match ir.ty.as_option() {
			Some(Type::Ref { id, slot, .. }) => DataShape::Option {
				value: *id,
				slot: if slot.as_ref().is_some_and(|s| s.as_str() == "Value") {
					"Value"
				} else {
					"value"
				},
			},
			_ => DataShape::Auto,
		},
		Type::Sum {
			variants,
			repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
			..
		} => {
			if variants.is_empty() {
				return DataShape::Never;
			}
			let mut shapes = Vec::with_capacity(variants.len());
			for v in variants {
				let (slot, payload_tys, ts_fields, ts_list_elem) = match &v.payload {
					Type::Product(fs) if fs.is_empty() => (None, vec![], vec![], None),
					Type::Ref { id, slot, embed } => (
						(*embed != Embed::Fixed).then(|| slot.clone()).flatten(),
						vec![*id],
						vec!["value"],
						None,
					),
					Type::Seq { elem, .. } => match elem.as_ref() {
						Type::Ref { id, .. } => (None, vec![], vec!["value"], Some(*id)),
						_ => return DataShape::Auto,
					},
					Type::Product(fs) => {
						let mut ptys = Vec::with_capacity(fs.len());
						let mut tfields = Vec::with_capacity(fs.len());
						let mut last_slot = None;
						for f in fs {
							let Type::Ref { id, slot, embed } = &f.ty else {
								return DataShape::Auto;
							};
							ptys.push(*id);
							let label: &'static str = match f.name.as_ref().map(Ident::as_str) {
								Some("tag") => "tag",
								_ => "value",
							};
							tfields.push(label);
							if *embed != Embed::Fixed && slot.is_some() {
								last_slot = slot.clone();
							}
						}
						(last_slot, ptys, tfields, None)
					}
					_ => return DataShape::Auto,
				};
				shapes.push(EnumVariantShape {
					name: v.name.clone(),
					rust_name: None,
					ts_kind: None,
					slot,
					payload_tys,
					ts_fields,
					ts_list_elem,
				});
			}
			DataShape::Enum {
				variants: shapes,
				check,
				allow_ts_bool: *repr == SumRepr::Tagged,
				ts_untagged: *repr == SumRepr::UntaggedTs,
			}
		}
	}
}
