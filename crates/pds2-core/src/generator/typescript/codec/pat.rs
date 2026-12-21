use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{Block, IntRange, IrConst, IrExpr, IrPattern, IrType, block_diverges};
use crate::generator::common::{resolve_alias, scalar_of};
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::TypeKind;
use crate::specializer::Scalar;
use crate::struct_ir::{SumRepr, Type as StructType};

use super::{TsEmitter, TsInt, VarInfo};

impl<'c, 'a> TsEmitter<'c, 'a> {
	pub(super) fn emit_match_stmt(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		assign_to: Option<&str>,
	) -> Result<js::Tokens> {
		let sv = self.emit_expr(scrutinee)?;
		let sv_str = sv.tokens.to_string().unwrap_or_default();
		let sv_trimmed = sv_str.trim();
		let reuse_scr = self.immut_idents.contains(sv_trimmed);
		let scr_ident_owned;
		let scr_ident: &str = if reuse_scr {
			sv_trimmed
		} else {
			scr_ident_owned = self.fresh("scr");
			self.immut_idents.insert(scr_ident_owned.clone());
			&scr_ident_owned
		};
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let mut branches = Vec::new();
		for (i, (pat, blk)) in arms.iter().enumerate() {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut conds = Vec::new();
			let mut binds = Vec::new();
			self.emit_pattern(
				pat,
				quote!($scr_ident),
				&scr_ty,
				&mut conds,
				&mut binds,
			)?;
			let body_tok = if let Some(target) = assign_to {
				if block_diverges(blk) {
					self.emit_block_stmts(blk)?
				} else {
					let (stmts, ret) = self.emit_block_parts(blk)?;
					quote! {
						$stmts
						$target = $(ret.tokens);
					}
				}
			} else {
				self.emit_block_stmts(blk)?
			};
			self.vars = prev_vars;
			self.range_env = saved_env;

			let is_irrefutable = conds.is_empty();
			let cond_tok = if conds.len() == 1 {
				conds.into_iter().next().unwrap()
			} else {
				quote!($(for c in conds join( && ) => ($c)))
			};
			if i == 0 {
				if is_irrefutable {
					branches.push(quote! {
						{
							$(for b in binds join($['\r']) => $b)
							$body_tok
						}
					});
					break;
				}
				branches.push(quote! {
					if ($cond_tok) {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
			} else if is_irrefutable {
				branches.push(quote! {
					else {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
				break;
			} else {
				branches.push(quote! {
					else if ($cond_tok) {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
			}
		}
		if reuse_scr {
			Ok(quote!($(for b in branches join($['\r']) => $b)))
		} else {
			Ok(quote! {
				{
					const $scr_ident = $(sv.tokens);
					$(for b in branches join($['\r']) => $b)
				}
			})
		}
	}

	pub(super) fn emit_pattern(
		&mut self,
		pat: &IrPattern,
		subject: js::Tokens,
		scr_ty: &IrType,
		conds: &mut Vec<js::Tokens>,
		binds: &mut Vec<js::Tokens>,
	) -> Result<()> {
		match pat {
			IrPattern::Wildcard => Ok(()),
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
				let subj_str = subject.to_string().unwrap_or_default();
				let subj_trimmed = subj_str.trim();
				if self.immut_idents.contains(subj_trimmed) {
					self.vars.insert(
						*var,
						VarInfo {
							ident: subj_trimmed.to_owned(),
							ty: actual_ty,
						},
					);
				} else {
					self.immut_idents.insert(ident.clone());
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: actual_ty,
						},
					);
					binds.push(quote!(const $ident = $subject;));
				}
				Ok(())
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
				self.emit_pattern(inner, subject.clone(), scr_ty, conds, binds)?;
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
					},
				);
				binds.push(quote!(const $ident = $subject;));
				Ok(())
			}
			IrPattern::Const(c) => {
				if let IrConst::Int(n) = c {
					let scr_ti = match scr_ty {
						IrType::Int(r) => TsInt::from_range(*r),
						IrType::Pds(id) if id.is_valid() => {
							if matches!(
								scalar_of(self.ctx.core.types, self.unwrap_transparent(*id)),
								Some(Scalar::U64 | Scalar::I64)
							) {
								TsInt::BigInt
							} else {
								TsInt::Number
							}
						}
						_ => TsInt::from_range(IntRange::exact(*n)),
					};
					if scr_ti == TsInt::Number && !IntRange::JS_SAFE.contains(*n) {
						conds.push(quote!(false));
					} else {
						let lit = Self::emit_int_lit(*n, scr_ti);
						conds.push(quote!($subject === $lit));
					}
					return Ok(());
				}
				let cv = self.emit_const(c)?;
				let eq = self.ctx.core.runtime("equal");
				match c {
					IrConst::Bool(_) | IrConst::Float(_) | IrConst::String(_) => {
						conds.push(quote!($subject === $(cv.tokens)));
					}
					_ => {
						conds.push(quote!($eq($subject, $(cv.tokens))));
					}
				}
				Ok(())
			}
			IrPattern::Lit(e) => {
				let ev = self.emit_expr(e)?;
				let eq = self.ctx.core.runtime("equal");
				conds.push(quote!($eq($subject, $(ev.tokens))));
				Ok(())
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				conds.push(quote!($(&subject) !== null));
				self.emit_pattern(inner, subject, &inner_ty, conds, binds)
			}
			IrPattern::None => {
				conds.push(quote!($subject === null));
				Ok(())
			}
			IrPattern::Wrap(inner) => {
				let IrType::Pds(id) = scr_ty else {
					return self.emit_pattern(inner, subject, scr_ty, conds, binds);
				};
				let resolved = resolve_alias(self.ctx.core.types, *id);
				let sir = self.struct_ir(resolved);
				if let Some((value, slot)) = sir.ty.as_option_ref() {
					conds.push(quote!($(&subject) !== null));
					let slot_ident = Ident::new(slot);
					let unwrapped = if self.ctx.core.names.boxed(resolved, &slot_ident) {
						quote!(($subject).value)
					} else {
						subject
					};
					self.emit_pattern(inner, unwrapped, &IrType::Pds(value), conds, binds)
				} else if let Some(inner_id) = sir.ty.as_transparent() {
					self.emit_pattern(inner, subject, &IrType::Pds(inner_id), conds, binds)
				} else {
					self.emit_pattern(inner, subject, scr_ty, conds, binds)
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
					} if name.as_str() == "none" => {
						conds.push(quote!($subject === null));
						Ok(())
					}
					StructType::Sum {
						variants,
						repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
						..
					} if !variants.is_empty() => {
						let allow_ts_bool = *repr == SumRepr::Tagged;
						let ts_untagged = *repr == SumRepr::UntaggedTs;
						if allow_ts_bool
							&& let Some(truthy) = &self.ctx.core.types[resolved].ts_bool
						{
							let expected = (*truthy == *name).to_string();
							conds.push(quote!($subject === $expected));
							return Ok(());
						}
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
						let kind = self.ctx.core.names.variant(resolved, variant.name.as_str());
						if ts_untagged {
							if payloads.is_empty() {
								conds.push(quote!($subject === $(quoted(kind))));
								return Ok(());
							}
							conds.push(quote!(typeof $(&subject) !== "string"));
							if let Some(p) = payloads.first() {
								let pty = IrType::Pds(
									vinfo.payload_tys.first().copied().unwrap_or_default(),
								);
								self.emit_pattern(p, subject, &pty, conds, binds)?;
							}
							return Ok(());
						}
						conds.push(quote!(($(&subject)).kind === $(quoted(kind))));
						let last_idx = payloads.len().saturating_sub(1);
						let boxed_last = vinfo
							.slot
							.is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
						for (i, p) in payloads.iter().enumerate() {
							let pty = IrType::Pds(
								vinfo.payload_tys.get(i).copied().unwrap_or_default(),
							);
							let fname = vinfo.ts_fields.get(i).copied().unwrap_or("value");
							let mut field_expr = quote!(($(&subject)).$fname);
							if i == last_idx && boxed_last {
								field_expr = quote!(($field_expr).value);
							}
							self.emit_pattern(p, field_expr, &pty, conds, binds)?;
						}
						Ok(())
					}
					other => bail!("variant pattern on {other:?}"),
				}
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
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
				for (fname, fpat) in fields {
					let fty = IrType::Pds(
						rec_fields
							.iter()
							.find(|(n, _)| n == fname)
							.map(|(_, t)| *t)
							.unwrap_or_default(),
					);
					let rf = self.ctx.core.names.field(resolved, fname.as_str());
					let mut field_expr = quote!(($(&subject)).$rf);
					if self.ctx.core.names.boxed(resolved, fname) {
						field_expr = quote!(($field_expr).value);
					}
					self.emit_pattern(fpat, field_expr, &fty, conds, binds)?;
				}
				Ok(())
			}
		}
	}
}
