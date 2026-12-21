use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{Block, IntRange, IrConst, IrExpr, IrPattern, IrType, block_diverges};
use crate::generator::common::resolve_alias;
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::struct_ir::{SumRepr, Type as StructType};

use super::{RustEmitter, RustInt, Val, VarInfo};

impl<'c, 'a> RustEmitter<'c, 'a> {
	pub(super) fn emit_match_stmt(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
	) -> Result<rust::Tokens> {
		let sv = self.emit_expr(scrutinee)?;
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let (scr_tok, scr_is_ref) = if !sv.is_ref && !self.is_copy_ir(&scr_ty) {
			(self.as_ref(sv), true)
		} else {
			(sv.tokens, sv.is_ref)
		};

		let mut arm_toks = Vec::new();
		for (pat, blk) in arms {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut guards = Vec::new();
			let mut post_binds = Vec::new();
			let pat_tok =
				self.emit_pattern(pat, &scr_ty, scr_is_ref, &mut guards, &mut post_binds)?;
			let body_tok = self.emit_block_stmts(blk)?;
			self.vars = prev_vars;
			self.range_env = saved_env;
			let guard_tok = if guards.is_empty() {
				quote!()
			} else {
				quote!( if $(for g in guards join( && ) => ($g)))
			};
			arm_toks.push(quote! {
				$pat_tok$guard_tok => {
					$(for b in post_binds join($['\r']) => $b)
					$body_tok
				}
			});
		}
		// Ensure exhaustiveness for non-exhaustive int/enum matches (e.g. if a default/wildcard is missing)
		let has_wild = arms
			.iter()
			.any(|(p, _)| matches!(p, IrPattern::Wildcard | IrPattern::Bind(..)));
		if !has_wild && !self.is_exhaustive_enum_match(&scr_ty, arms.iter().map(|(p, _)| p)) {
			arm_toks.push(quote!(_ => {}));
		}
		Ok(quote! {
			match $scr_tok {
				$(for a in arm_toks join($['\r']) => $a)
			}
		})
	}

	pub(super) fn emit_match_expr(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		expected_ty: Option<&IrType>,
	) -> Result<Val> {
		let sv = self.emit_expr(scrutinee)?;
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let (scr_tok, scr_is_ref) = if !sv.is_ref && !self.is_copy_ir(&scr_ty) {
			(self.as_ref(sv), true)
		} else {
			(sv.tokens, sv.is_ref)
		};

		struct PendingArm {
			pat_tok: rust::Tokens,
			guards: Vec<rust::Tokens>,
			post_binds: Vec<rust::Tokens>,
			stmts: rust::Tokens,
			ret: Option<Val>,
		}
		let mut pending = Vec::with_capacity(arms.len());
		let mut common_int: Option<RustInt> = None;
		let mut any_non_int = false;
		let mut first_non_int_ty: Option<IrType> = None;

		for (pat, blk) in arms {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut guards = Vec::new();
			let mut post_binds = Vec::new();
			let pat_tok =
				self.emit_pattern(pat, &scr_ty, scr_is_ref, &mut guards, &mut post_binds)?;
			let (stmts, ret) = if block_diverges(blk) {
				(self.emit_block_stmts(blk)?, None)
			} else {
				let (s, r) = self.emit_block_parts(blk)?;
				if let Some(ri) = Self::val_rust_int(&r) {
					common_int = Some(match common_int {
						Some(prev) => RustInt::common(prev, ri),
						None => ri,
					});
				} else {
					any_non_int = true;
					if first_non_int_ty.is_none() {
						first_non_int_ty = Some(r.ty.clone());
					}
				}
				(s, Some(r))
			};
			self.vars = prev_vars;
			self.range_env = saved_env;
			pending.push(PendingArm {
				pat_tok,
				guards,
				post_binds,
				stmts,
				ret,
			});
		}

		let unified_int = if !any_non_int { common_int } else { None };
		let out_ty = if let Some(ri) = unified_int {
			IrType::Int(ri.range())
		} else {
			first_non_int_ty
				.or_else(|| expected_ty.cloned())
				.unwrap_or(IrType::Unit)
		};

		let mut arm_toks = Vec::with_capacity(pending.len() + 1);
		for arm in pending {
			let body_tok = match arm.ret {
				None => arm.stmts,
				Some(ret) => {
					let ret_owned = if let Some(ri) = unified_int {
						self.cast_val_to_int(ret, ri)?
					} else {
						self.as_owned(ret)?
					};
					let stmts = arm.stmts;
					quote! {
						$stmts
						$ret_owned
					}
				}
			};
			let pat_tok = arm.pat_tok;
			let post_binds = arm.post_binds;
			let guard_tok = if arm.guards.is_empty() {
				quote!()
			} else {
				let guards = arm.guards;
				quote!( if $(for g in guards join( && ) => ($g)))
			};
			arm_toks.push(quote! {
				$pat_tok$guard_tok => {
					$(for b in post_binds join($['\r']) => $b)
					$body_tok
				}
			});
		}
		let has_wild = arms
			.iter()
			.any(|(p, _)| matches!(p, IrPattern::Wildcard | IrPattern::Bind(..)));
		if !has_wild && !self.is_exhaustive_enum_match(&scr_ty, arms.iter().map(|(p, _)| p)) {
			arm_toks.push(quote!(_ => unreachable!()));
		}
		Ok(Val {
			tokens: quote! {
				match $scr_tok {
					$(for a in arm_toks join($['\r']) => $a)
				}
			},
			ty: out_ty,
			is_ref: false,
		})
	}

	fn is_exhaustive_enum_match<'p>(
		&self,
		scr_ty: &IrType,
		pats: impl Iterator<Item = &'p IrPattern>,
	) -> bool {
		let pats: Vec<_> = pats.collect();
		match scr_ty {
			IrType::Option(_) => {
				pats.iter().any(|p| matches!(p, IrPattern::Some(_)))
					&& pats.iter().any(|p| matches!(p, IrPattern::None))
			}
			IrType::Pds(id) if id.is_valid() => match &self.struct_ir(*id).ty {
				StructType::Sum {
					variants,
					repr: SumRepr::Tagged | SumRepr::UntaggedTs,
					..
				} if !variants.is_empty() => {
					let matched: BTreeSet<&str> = pats
						.iter()
						.filter_map(|p| match p {
							IrPattern::Variant { name, .. } => Some(name.as_str()),
							_ => None,
						})
						.collect();
					variants.iter().all(|v| matched.contains(v.name.as_str()))
				}
				StructType::Sum {
					repr: SumRepr::Option,
					..
				} => {
					pats.iter().any(|p| matches!(p, IrPattern::Wrap(_)))
						&& pats
							.iter()
							.any(|p| matches!(p, IrPattern::Variant { .. } | IrPattern::None))
				}
				_ => false,
			},
			_ => false,
		}
	}

	fn emit_pattern(
		&mut self,
		pat: &IrPattern,
		scr_ty: &IrType,
		scr_is_ref: bool,
		guards: &mut Vec<rust::Tokens>,
		post_binds: &mut Vec<rust::Tokens>,
	) -> Result<rust::Tokens> {
		match pat {
			IrPattern::Wildcard => Ok(quote!(_)),
			IrPattern::Bind(var, ty) => {
				let ident = Self::var_ident(*var, "p");
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
					|| matches!(scr_ty, IrType::Int(_) | IrType::Float(_))
				{
					scr_ty.clone()
				} else {
					ty.clone()
				};
				if let IrType::Int(r) = actual_ty {
					self.range_env.set_var(*var, r);
				} else if let IrType::Pds(id) = actual_ty {
					self.range_env.set_pds_var(*var, id);
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref: scr_is_ref,
					},
				);
				Ok(quote!($ident))
			}
			IrPattern::At(var, ty, inner) => {
				let ident = Self::var_ident(*var, "at");
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
					|| matches!(scr_ty, IrType::Int(_) | IrType::Float(_))
				{
					scr_ty.clone()
				} else {
					ty.clone()
				};
				let inner_tok = self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds)?;
				if let IrType::Int(r) = actual_ty {
					self.range_env.set_var(*var, r);
				} else if let IrType::Pds(id) = actual_ty {
					self.range_env.set_pds_var(*var, id);
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref: scr_is_ref,
					},
				);
				Ok(quote!($ident @ $inner_tok))
			}
			IrPattern::Const(c) => match c {
				IrConst::Int(n) => {
					if let IrType::Int(r) = scr_ty {
						if !RustInt::from_range(*r).range().contains(*n) {
							let bind = &self.fresh("m");
							guards.push(quote!(false));
							return Ok(quote!($bind));
						}
					}
					Ok(quote!($(n.to_string())))
				}
				IrConst::Bool(b) => Ok(quote!($(b.to_string()))),
				IrConst::Unit => Ok(quote!(())),
				IrConst::Pds(cv) => {
					let lit = (self.ctx.core.lower)(&cv.clone().into_expr(), false)?;
					let bind = &self.fresh("m");
					if scr_is_ref {
						guards.push(quote!(*$bind == $lit));
					} else {
						guards.push(quote!($bind == $lit));
					}
					Ok(quote!($bind))
				}
				other => {
					let bind = &self.fresh("m");
					let cv = self.emit_const(other)?;
					let c_ref = self.as_ref(cv);
					let b_ref = if scr_is_ref {
						quote!($bind)
					} else {
						quote!(&$bind)
					};
					guards.push(quote!($b_ref == $c_ref));
					Ok(quote!($bind))
				}
			},
			IrPattern::Lit(e) => {
				let bind = &self.fresh("lit");
				let ev = self.emit_expr(e)?;
				let e_ref = self.as_ref(ev);
				let b_ref = if scr_is_ref {
					quote!($bind)
				} else {
					quote!(&$bind)
				};
				guards.push(quote!($b_ref == $e_ref));
				Ok(quote!($bind))
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				let inner_tok =
					self.emit_pattern(inner, &inner_ty, scr_is_ref, guards, post_binds)?;
				Ok(quote!(Some($inner_tok)))
			}
			IrPattern::None => Ok(quote!(None)),
			IrPattern::Wrap(inner) => {
				let IrType::Pds(id) = scr_ty else {
					return self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds);
				};
				let resolved = resolve_alias(self.ctx.core.types, *id);
				let sir = self.struct_ir(resolved);
				if let Some((value, slot)) = sir.ty.as_option_ref() {
					let slot_ident = Ident::new(slot);
					let boxed = self.ctx.core.names.boxed(resolved, &slot_ident);
					if boxed {
						let raw = &self.fresh("box");
						let deref_expr = if scr_is_ref {
							quote!(&**$raw)
						} else {
							quote!(*$raw)
						};
						self.bind_unboxed_pattern(
							inner,
							&IrType::Pds(value),
							scr_is_ref,
							deref_expr,
							guards,
							post_binds,
						)?;
						Ok(quote!(Some($raw)))
					} else {
						let inner_tok = self.emit_pattern(
							inner,
							&IrType::Pds(value),
							scr_is_ref,
							guards,
							post_binds,
						)?;
						Ok(quote!(Some($inner_tok)))
					}
				} else if let Some(inner_id) = sir.ty.as_transparent() {
					self.emit_pattern(inner, &IrType::Pds(inner_id), scr_is_ref, guards, post_binds)
				} else {
					self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds)
				}
			}
			IrPattern::Variant { name, payloads } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("variant pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let sir = self.struct_ir(resolved);
				match &sir.ty {
					StructType::Sum {
						repr: SumRepr::Option,
						..
					} if name.as_str() == "none" => Ok(quote!(None)),
					StructType::Sum {
						variants,
						repr: SumRepr::Tagged | SumRepr::UntaggedTs,
						..
					} if !variants.is_empty() => {
						let variant = variants
							.iter()
							.find(|v| v.name == *name)
							.ok_or_else(|| {
								anyhow!(
									"variant {name:?} not found in {:?}",
									self.ctx.core.types[resolved].name
								)
							})?;
						let vinfo = variant.payload_info().ok_or_else(|| {
							anyhow!("unsupported variant payload in {:?}", variant.name)
						})?;
						let vname = self.ctx.core.names.variant(resolved, variant.name.as_str());
						let ty_path = self.ctx.core.names.item(resolved, "Ty");
						if payloads.is_empty() {
							Ok(quote!($ty_path::$vname))
						} else {
							let last_idx = payloads.len() - 1;
							let boxed_last = vinfo
								.slot
								.is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
							let mut p_toks = Vec::with_capacity(payloads.len());
							for (i, p) in payloads.iter().enumerate() {
								let pty = IrType::Pds(
									vinfo.payload_tys.get(i).copied().unwrap_or_default(),
								);
								if i == last_idx && boxed_last {
									if matches!(p, IrPattern::Wildcard) {
										p_toks.push(quote!(_));
									} else {
										let raw = &self.fresh("box");
										let deref_expr = if scr_is_ref {
											quote!(&**$raw)
										} else {
											quote!(*$raw)
										};
										self.bind_unboxed_pattern(
											p,
											&pty,
											scr_is_ref,
											deref_expr,
											guards,
											post_binds,
										)?;
										p_toks.push(quote!($raw));
									}
								} else {
									p_toks.push(self.emit_pattern(
										p,
										&pty,
										scr_is_ref,
										guards,
										post_binds,
									)?);
								}
							}
							Ok(quote!($ty_path::$vname($(for p in p_toks join(, ) => $p))))
						}
					}
					other => bail!("variant pattern on {other:?}"),
				}
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let ty_path = self.ctx.core.names.item(resolved, "Ty");
				let rec_fields: Vec<(Ident, TypeId)> = self
					.struct_ir(resolved)
					.ty
					.record_fields()
					.unwrap_or_else(|| match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => {
							n.fields.iter().map(|(n, t)| (n.clone(), t.target)).collect()
						}
						_ => vec![],
					});
				let mut f_toks = Vec::with_capacity(fields.len());
				for (fname, fpat) in fields {
					let fty = IrType::Pds(
						rec_fields
							.iter()
							.find(|(n, _)| n == fname)
							.map(|(_, t)| *t)
							.unwrap_or_default(),
					);
					let rf = self.ctx.core.names.field(resolved, fname.as_str());
					let boxed = self.ctx.core.names.boxed(resolved, fname);
					if boxed && !matches!(fpat, IrPattern::Wildcard) {
						let raw = &self.fresh("box");
						let deref_expr = if scr_is_ref {
							quote!(&**$raw)
						} else {
							quote!(*$raw)
						};
						self.bind_unboxed_pattern(
							fpat,
							&fty,
							scr_is_ref,
							deref_expr,
							guards,
							post_binds,
						)?;
						f_toks.push(quote!($rf: $raw));
					} else {
						let pt = self.emit_pattern(
							fpat,
							&fty,
							scr_is_ref,
							guards,
							post_binds,
						)?;
						f_toks.push(quote!($rf: $pt));
					}
				}
				Ok(quote!($ty_path { $(for f in f_toks join(, ) => $f), .. }))
			}
		}
	}

	fn bind_unboxed_pattern(
		&mut self,
		pat: &IrPattern,
		ty: &IrType,
		is_ref: bool,
		deref_expr: rust::Tokens,
		guards: &mut Vec<rust::Tokens>,
		post_binds: &mut Vec<rust::Tokens>,
	) -> Result<()> {
		match pat {
			IrPattern::Wildcard => Ok(()),
			IrPattern::Bind(var, bty) => {
				let ident = Self::var_ident(*var, "p");
				let actual_ty = if matches!(bty, IrType::Pds(id) if !id.is_valid()) {
					ty.clone()
				} else {
					bty.clone()
				};
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref,
					},
				);
				post_binds.push(quote!(let $ident = $deref_expr;));
				Ok(())
			}
			_ => {
				let mut sub_post = Vec::new();
				let pat_tok = self.emit_pattern(pat, ty, is_ref, guards, &mut sub_post)?;
				post_binds.push(quote!(let $pat_tok = $deref_expr else { unreachable!() };));
				post_binds.extend(sub_post);
				Ok(())
			}
		}
	}
}
