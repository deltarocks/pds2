use anyhow::Result;
use genco::prelude::*;

use crate::lang::Lean;
use crate::specializer::model::{Tokens, ident};
use crate::specializer::{NativeCx, Scalar};

use super::ir::{FloatWidth, Prim, StructEnv, StructIr, StructLowering, SumRepr, Type};

/// Emit a Lean type declaration for any `StructLowering` implementor (used by `delegate_lean_struct_ir!`).
pub fn emit_lean_struct(
	lowering: &(impl StructLowering + ?Sized),
	ctx: &NativeCx<Lean>,
) -> Result<Tokens> {
	let ir = lowering.lower_struct(&StructEnv::full(
		ctx.types,
		ctx.elab.reg,
		ctx.id,
		ctx.native,
	))?;
	let (toks, _) = emit_lean_decl(ctx, &ir)?;
	Ok(toks)
}

/// Emit a Lean type expression for `ty`.
pub fn emit_lean_type(ctx: &NativeCx<Lean>, ty: &Type) -> Tokens {
	match ty {
		Type::Prim(Prim::Int { scalar, range }) => {
			if let Some(r) = range {
				let span = r.max.abs_diff(r.min);
				if let Some(card) = span.checked_add(1)
					&& card.is_power_of_two()
					&& card.trailing_zeros() <= 64
				{
					return quote!(Fin $(card.to_string()));
				}
				return quote!(Nat);
			}
			match scalar {
				Scalar::Bool => quote!(Bool),
				Scalar::U8 => quote!(UInt8),
				Scalar::U16 => quote!(UInt16),
				Scalar::U32 => quote!(UInt32),
				Scalar::U64 => quote!(UInt64),
				Scalar::I8 => quote!(Int8),
				Scalar::I16 => quote!(Int16),
				Scalar::I32 => quote!(Int32),
				Scalar::I64 => quote!(Int64),
				Scalar::F32 => quote!(Float32),
				Scalar::F64 => quote!(Float),
				Scalar::Bytes => quote!(List UInt8),
				Scalar::String => quote!(String),
			}
		}
		Type::Prim(Prim::Float(FloatWidth::F32)) => quote!(Float32),
		Type::Prim(Prim::Float(FloatWidth::F64)) => quote!(Float),
		Type::Prim(Prim::String) => quote!(String),
		Type::Ref { id, .. } => ctx.names.ty(*id),
		Type::Product(fields) if fields.is_empty() => quote!(Unit),
		Type::Product(fields) => {
			let parts: Vec<Tokens> = fields
				.iter()
				.filter(|f| f.is_stored())
				.map(|f| emit_lean_type(ctx, &f.ty))
				.collect();
			quote!(($(for p in parts join( $("×") ) => $p)))
		}
		Type::Sum {
			repr: SumRepr::Bool,
			..
		} => quote!(Bool),
		Type::Sum {
			repr: SumRepr::Option,
			..
		} => match ty.as_option() {
			Some(inner) => quote!(Option $(emit_lean_type(ctx, inner))),
			None => quote!(Option Unit),
		},
		Type::Sum { variants, .. } if variants.is_empty() => quote!(Empty),
		Type::Sum { name: Some(n), .. } => quote!($(ident(n.as_str()))),
		Type::Sum { .. } => quote!(Empty),
		Type::Seq { elem, .. } => quote!(List $(emit_lean_type(ctx, elem))),
		Type::Map { key, value } => {
			quote!(List ($(emit_lean_type(ctx, key)) $("×") $(emit_lean_type(ctx, value))))
		}
	}
}

/// Emit a Lean type declaration (`structure`, `inductive`, or `abbrev`) from `StructIr`.
/// Returns `(tokens, is_nominal_adt)`.
pub fn emit_lean_decl(ctx: &NativeCx<Lean>, ir: &StructIr) -> Result<(Tokens, bool)> {
	let name = ctx.names.ty(ctx.id);
	if ir.nominal {
		match &ir.ty {
			Type::Product(fields) => {
				let stored: Vec<_> = fields.iter().filter(|f| f.is_stored()).collect();
				return Ok((
					quote! {
						structure $name where
							$(for f in stored join ($['\r']) =>
								$(ident(f.name.as_ref().map_or("_", |n| n.as_str()))) : $(emit_lean_type(ctx, &f.ty))
							)
					},
					true,
				));
			}
			Type::Sum {
				variants,
				repr: SumRepr::Tagged | SumRepr::UntaggedTs,
				..
			} => {
				let ctors: Vec<Tokens> = variants
					.iter()
					.map(|v| {
						let vname = ident(v.name.as_str());
						match &v.payload {
							Type::Product(fs) if fs.is_empty() => quote!(| $vname),
							Type::Product(fs) => {
								let params: Vec<Tokens> = fs
									.iter()
									.filter(|f| f.is_stored())
									.map(|f| {
										let fname = f.name.as_ref().map_or("value", |n| n.as_str());
										quote!(($fname : $(emit_lean_type(ctx, &f.ty))))
									})
									.collect();
								quote!(| $vname $(for p in params join( ) => $p))
							}
							other => quote!(| $vname (value : $(emit_lean_type(ctx, other)))),
						}
					})
					.collect();
				return Ok((
					quote! {
						inductive $name where
							$(for c in ctors join ($['\r']) => $c)
					},
					true,
				));
			}
			_ => {}
		}
	}
	Ok((quote!(abbrev $name := $(emit_lean_type(ctx, &ir.ty))), false))
}
