use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{Block, IntRange, IrConst, IrExpr, IrPattern, IrType, Op, Stmt, VarId};
use crate::generator::common::resolve_alias;
use crate::generator::layout;
use crate::hir::TypeId;
use crate::mir::{TypeKind, Value};
use crate::struct_ir::{SumRepr, Type as StructType};

use super::op::braced;
use super::{Mode, RustEmitter, RustInt, Val, inline_arm, rust_recv, tokens_mention_ident};

/// What an arm needs besides its pattern.
#[derive(Default)]
struct Rest {
	guards: Vec<rust::Tokens>,
	binds: Vec<rust::Tokens>,
}

struct Scrutinee {
	tokens: rust::Tokens,
	ty: IrType,
	is_ref: bool,
	var: Option<VarId>,
	alternatives: Option<Vec<rust::Tokens>>,
}

impl<'c, 'a> RustEmitter<'c, 'a> {
	fn scrutinee(&mut self, e: &IrExpr, arms: &[(IrPattern, Block)]) -> Result<Scrutinee> {
		let v = self.emit_expr(e)?;
		let ty = v.ty.clone();
		let is_text = |p: &IrPattern| {
			matches!(p, IrPattern::Const(IrConst::Pds(cv))
				if matches!(cv.unwrap_transparent().as_value(), Some(Value::String(_))))
		};
		let scalar_arms = arms.iter().all(|(p, _)| {
			matches!(p, IrPattern::Const(_) | IrPattern::Wildcard)
		});
		let (tokens, is_ref) = if arms.iter().any(|(p, _)| is_text(p)) {
			(quote!($(rust_recv(v.tokens)).as_str()), false)
		} else if v.is_ref && scalar_arms && self.is_copy_ir(&ty) {
			(self.as_owned(v)?, false)
		} else if !v.is_ref && !self.is_copy_ir(&ty) {
			(self.as_ref(v), true)
		} else {
			(v.tokens, v.is_ref)
		};
		let alternatives = match e {
			IrExpr::TupleGet { tuple, index: 0 } => match tuple.as_ref() {
				IrExpr::Var(v) => self.alternatives.get(v).cloned(),
				_ => None,
			},
			_ => None,
		};
		Ok(Scrutinee {
			alternatives,
			tokens,
			ty,
			is_ref,
			var: match e {
				IrExpr::Var(v) => Some(*v),
				_ => None,
			},
		})
	}

	fn in_arm<T>(
		&mut self,
		on: &Scrutinee,
		pat: &IrPattern,
		f: impl FnOnce(&mut Self, rust::Tokens, Rest) -> Result<T>,
	) -> Result<T> {
		let vars = self.vars.clone();
		let env = self.range_env.clone();
		if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (on.var, pat) {
			self.range_env.set_var(v, IntRange::exact(*n));
		}
		let out = self.scoped(|em| {
			let mut rest = Rest::default();
			let mut head = match (&on.alternatives, pat) {
				(Some(patterns), IrPattern::Const(IrConst::Int(n))) => {
					patterns[usize::try_from(*n)?].clone()
				}
				_ => em.emit_pattern(pat, &on.ty, on.is_ref, &mut rest)?,
			};
			if !rest.guards.is_empty() {
				let guards = std::mem::take(&mut rest.guards);
				head = quote!($head if $(for g in guards join( && ) => $g));
			}
			f(em, head, rest)
		});
		self.vars = vars;
		self.range_env = env;
		out
	}

	/// The head of an arm without the names its body does not read.
	fn pruned(
		&mut self,
		on: &Scrutinee,
		pat: &IrPattern,
		head: rust::Tokens,
		body: &rust::Tokens,
	) -> Result<rust::Tokens> {
		fn unread(pat: &IrPattern, read: &dyn Fn(&VarId) -> bool) -> (IrPattern, bool) {
			match pat {
				IrPattern::Bind(var, _) if !read(var) => (IrPattern::Wildcard, true),
				IrPattern::Wrap(p) => {
					let (p, any) = unread(p, read);
					(IrPattern::Wrap(Box::new(p)), any)
				}
				IrPattern::Some(p) => {
					let (p, any) = unread(p, read);
					(IrPattern::Some(Box::new(p)), any)
				}
				IrPattern::Variant { name, payloads } => {
					let (payloads, any): (Vec<_>, Vec<_>) =
						payloads.iter().map(|p| unread(p, read)).unzip();
					let name = name.clone();
					(IrPattern::Variant { name, payloads }, any.contains(&true))
				}
				pat => (pat.clone(), false),
			}
		}
		let vars = &self.vars;
		let read = |v: &VarId| vars.get(v).is_none_or(|v| tokens_mention_ident(body, &v.ident));
		let (pat, any) = unread(pat, &read);
		if !any || matches!(pat, IrPattern::Wildcard) {
			return Ok(match any {
				true => quote!(_),
				false => head,
			});
		}
		self.rebinding = true;
		let head = self.emit_pattern(&pat, &on.ty, on.is_ref, &mut Rest::default());
		self.rebinding = false;
		head
	}

	/// The pattern of an arm which nothing but the pattern is needed for.
	pub(super) fn arm_head(&mut self, pat: &IrPattern, on: &IrExpr) -> Result<rust::Tokens> {
		let v = self.emit_expr(on)?;
		let mut rest = Rest::default();
		self.emit_pattern(pat, &v.ty, v.is_ref, &mut rest)
	}

	/// A match the arms of which are the statements and the value `f` gives.
	pub(super) fn match_arms(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		f: impl Fn(&mut Self, &Block) -> Result<(Vec<rust::Tokens>, rust::Tokens)>,
	) -> Result<rust::Tokens> {
		let arms = reachable(arms);
		let on = self.scrutinee(scrutinee, arms)?;
		let mut out = Vec::new();
		for (pat, blk) in arms {
			out.push(self.in_arm(&on, pat, |em, head, rest| {
				let (stmts, value) = f(em, blk)?;
				let stmts = [rest.binds, stmts].concat();
				let body = layout::block([stmts.clone(), vec![value.clone()]].concat());
				let head = em.pruned(&on, pat, head, &body)?;
				Ok(match stmts.is_empty() {
					true => quote!($head => $(inline_arm(value))),
					false => quote!($head => $(layout::block([stmts, vec![value]].concat()))),
				})
			})?);
		}
		if self.needs_rest(&on.ty, arms) {
			out.push(quote!(_ => unreachable!(),));
		}
		Ok(quote!(match $(on.tokens) $(layout::block(out))))
	}

	fn needs_rest(&self, ty: &IrType, arms: &[(IrPattern, Block)]) -> bool {
		let has_wild = (arms.iter())
			.any(|(p, _)| matches!(p, IrPattern::Wildcard | IrPattern::Bind(..)));
		!has_wild && !self.is_exhaustive_enum_match(ty, arms.iter().map(|(p, _)| p))
	}

	pub(super) fn emit_match_stmt(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
	) -> Result<rust::Tokens> {
		let arms = reachable(arms);
		let on = self.scrutinee(scrutinee, arms)?;
		if let [(pat @ (IrPattern::Wrap(_) | IrPattern::Some(_)), some), (IrPattern::Wildcard | IrPattern::None, none)] = arms
			&& none.stmts.is_empty()
		{
			return self.in_arm(&on, pat, |em, head, rest| {
				let body = em.emit_block_stmts(some)?;
				let body = layout::block([rest.binds, vec![body]].concat());
				Ok(quote!(if let $head = $(on.tokens.clone()) $body))
			});
		}
		let reserving = std::mem::take(&mut self.reserving);
		let mut out = Vec::new();
		for (pat, blk) in arms {
			let reserve = match reserving {
				true => self.reserve_arm(blk),
				false => quote!(),
			};
			out.push(self.in_arm(&on, pat, |em, head, rest| {
				if rest.binds.is_empty()
					&& reserve.is_empty()
					&& let Some(value) = em.arm_value(blk)?
				{
					let head = em.pruned(&on, pat, head, &value)?;
					return Ok(quote!($head => $value));
				}
				let body = em.emit_block_stmts(blk)?;
				let reserve = (!reserve.is_empty()).then_some(reserve);
				let body = layout::block(
					[rest.binds, reserve.into_iter().collect(), vec![body]].concat(),
				);
				let head = em.pruned(&on, pat, head, &body)?;
				Ok(quote!($head => $body))
			})?);
		}
		if self.needs_rest(&on.ty, arms) {
			out.push(quote!(_ => {}));
		}
		Ok(quote!(match $(on.tokens) $(layout::block(out))))
	}

	/// An arm which does one thing, without braces.
	fn arm_value(&mut self, blk: &Block) -> Result<Option<rust::Tokens>> {
		let stmts: Vec<Stmt> = (blk.stmts.iter().filter(|s| !self.is_silent(s)).cloned()).collect();
		Ok(match stmts.as_slice() {
			[] => Some(quote!({})),
			[
				Stmt::Do(Op::CallEncode {
					ty,
					codec,
					val,
					args,
				}),
			] if self.mode == Mode::Encode => {
				match self.emit_call_encode(*ty, codec, val, args)? {
					(checks, Some(call)) if checks.is_empty() => Some(inline_arm(call)),
					(checks, None) if checks.is_empty() => Some(quote!({})),
					_ => None,
				}
			}
			[Stmt::Do(Op::Fail(err))] => {
				let err = self.emit_error(err)?;
				Some(quote!(return Err($err),))
			}
			_ => None,
		})
	}

	pub(super) fn emit_match_expr(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		expected_ty: Option<&IrType>,
	) -> Result<Val> {
		let arms = reachable(arms);
		struct Arm {
			head: rust::Tokens,
			stmts: Vec<rust::Tokens>,
			value: Option<Val>,
		}
		let on = self.scrutinee(scrutinee, arms)?;
		let mut found = Vec::with_capacity(arms.len());
		for (pat, blk) in arms {
			found.push(self.in_arm(&on, pat, |em, head, rest| {
				if let [Stmt::Do(Op::Fail(err))] = blk.stmts.as_slice() {
					let err = em.emit_error(err)?;
					return Ok(Arm {
						head,
						stmts: [rest.binds, vec![quote!(return Err($err))]].concat(),
						value: None,
					});
				}
				if em.block_diverges(blk) {
					let stmts = em.emit_block_stmts(blk)?;
					return Ok(Arm {
						head,
						stmts: [rest.binds, vec![stmts]].concat(),
						value: None,
					});
				}
				let (stmts, value) = em.emit_block_parts(blk)?;
				let stmts = [rest.binds, vec![stmts]].concat();
				Ok(Arm {
					head,
					stmts: stmts.into_iter().filter(|s| !s.is_empty()).collect(),
					value: Some(value),
				})
			})?);
		}
		let ints: Option<Vec<RustInt>> = (found.iter().filter_map(|a| a.value.as_ref()))
			.map(Self::val_rust_int)
			.collect();
		let int = ints.and_then(|ints| ints.into_iter().reduce(RustInt::common));
		let ty = match int {
			Some(int) => IrType::Int(int.range()),
			None => (found.iter().find_map(|a| a.value.as_ref().map(|v| v.ty.clone())))
				.or_else(|| expected_ty.cloned())
				.unwrap_or(IrType::Unit),
		};
		let mut out = Vec::new();
		for arm in found {
			let head = arm.head;
			let Some(value) = arm.value else {
				let mut stmts = arm.stmts;
				let body = match (stmts.len(), stmts.pop()) {
					(1, Some(only)) if !layout::text(&only).contains(';') => inline_arm(only),
					(_, last) => layout::block(stmts.into_iter().chain(last).collect()),
				};
				out.push(quote!($head => $body));
				continue;
			};
			let value = match int {
				Some(int) => self.cast_val_to_int(value, int)?,
				None => self.as_owned(value)?,
			};
			out.push(match arm.stmts.is_empty() {
				true => {
					let text = layout::text(&value);
					match text.starts_with('{') {
						true => quote!($head => $(braced(value))),
						false => quote!($head => $(inline_arm(value))),
					}
				}
				false => {
					let body = layout::block([arm.stmts, vec![value]].concat());
					quote!($head => $body)
				}
			});
		}
		if self.needs_rest(&on.ty, arms) {
			out.push(quote!(_ => unreachable!(),));
		}
		Ok(Val {
			tokens: quote!(match $(on.tokens) $(layout::block(out))),
			ty,
			is_ref: false,
		})
	}

	fn is_exhaustive_enum_match<'p>(
		&self,
		scr_ty: &IrType,
		pats: impl Iterator<Item = &'p IrPattern>,
	) -> bool {
		let pats: Vec<_> = pats.collect();
		let bools: BTreeSet<bool> = pats
			.iter()
			.filter_map(|p| match p {
				IrPattern::Const(IrConst::Bool(b)) => Some(*b),
				IrPattern::Const(IrConst::Pds(cv)) => match cv.unwrap_transparent().as_value() {
					Some(Value::Bool(b)) => Some(*b),
					_ => None,
				},
				_ => None,
			})
			.collect();
		if bools.len() == 2 {
			return true;
		}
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

	fn bind_pattern(&mut self, var: VarId, hint: &str, ty: &IrType, on: &IrType, is_ref: bool) -> String {
		let ty = match (ty, on) {
			(IrType::Pds(id), _) if !id.is_valid() => on.clone(),
			(_, IrType::Int(_) | IrType::Float(_)) => on.clone(),
			_ => ty.clone(),
		};
		if self.rebinding
			&& let Some(bound) = self.vars.get(&var)
		{
			return bound.ident.clone();
		}
		let ident = self.declare(hint);
		let range = match ty {
			IrType::Int(r) => Some(r),
			_ => None,
		};
		self.bind(var, ident.clone(), ty, is_ref);
		if let Some(range) = range {
			self.range_env.set_var(var, range);
		}
		ident
	}

	fn emit_pattern(
		&mut self,
		pat: &IrPattern,
		scr_ty: &IrType,
		scr_is_ref: bool,
		rest: &mut Rest,
	) -> Result<rust::Tokens> {
		match pat {
			IrPattern::Wildcard => Ok(quote!(_)),
			IrPattern::Bind(var, ty) => {
				Ok(quote!($(self.bind_pattern(*var, "v", ty, scr_ty, scr_is_ref))))
			}
			IrPattern::At(var, ty, inner) => {
				let inner = self.emit_pattern(inner, scr_ty, scr_is_ref, rest)?;
				let ident = self.bind_pattern(*var, "v", ty, scr_ty, scr_is_ref);
				Ok(quote!($ident @ $inner))
			}
			IrPattern::Const(c) => {
				if let IrConst::Pds(cv) = c
					&& let Some(v) = cv.unwrap_transparent().as_value()
				{
					match v {
						Value::Signed(n) => return Ok(quote!($(n.to_string()))),
						Value::Unsigned(n) => return Ok(quote!($(n.to_string()))),
						Value::Bool(b) => return Ok(quote!($(b.to_string()))),
						Value::String(s) => return Ok(quote!($(quoted(s.as_str())))),
						_ => {}
					}
				}
				match c {
					IrConst::Int(n) => {
						if let IrType::Int(r) = scr_ty
							&& !RustInt::from_range(*r).range().contains(*n)
						{
							rest.guards.push(quote!(false));
							return Ok(quote!(_));
						}
						Ok(quote!($(n.to_string())))
					}
					IrConst::Bool(b) => Ok(quote!($(b.to_string()))),
					IrConst::Unit => Ok(quote!(())),
					other => {
						let bind = self.declare("v");
						let value = self.emit_const(other)?;
						let value = self.as_ref(value);
						rest.guards.push(match scr_is_ref {
							true => quote!($(&bind) == $value),
							false => quote!(&$(&bind) == $value),
						});
						Ok(quote!($bind))
					}
				}
			}
			IrPattern::Lit(e) => {
				let bind = self.declare("v");
				let value = self.emit_expr(e)?;
				let value = self.as_ref(value);
				rest.guards.push(match scr_is_ref {
					true => quote!($(&bind) == $value),
					false => quote!(&$(&bind) == $value),
				});
				Ok(quote!($bind))
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				let inner = self.emit_pattern(inner, &inner_ty, scr_is_ref, rest)?;
				Ok(quote!(Some($inner)))
			}
			IrPattern::None => Ok(quote!(None)),
			IrPattern::Wrap(inner) => {
				let IrType::Pds(id) = scr_ty else {
					return self.emit_pattern(inner, scr_ty, scr_is_ref, rest);
				};
				let resolved = resolve_alias(self.ctx.core.types, *id);
				let sir = self.struct_ir(resolved);
				if let Some((value, slot)) = sir.ty.as_option_ref() {
					let boxed = self.ctx.core.names.boxed(resolved, &Ident::new(slot));
					let inner = self.emit_slot(inner, &IrType::Pds(value), scr_is_ref, boxed, rest)?;
					Ok(quote!(Some($inner)))
				} else if let Some(inner_id) = sir.ty.as_transparent() {
					self.emit_pattern(inner, &IrType::Pds(inner_id), scr_is_ref, rest)
				} else {
					self.emit_pattern(inner, scr_ty, scr_is_ref, rest)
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
						let info = variant.payload_info().ok_or_else(|| {
							anyhow!("unsupported variant payload in {:?}", variant.name)
						})?;
						let vname = self.ctx.core.names.variant(resolved, variant.name.as_str());
						let ty_path = self.target_ty(resolved);
						if payloads.is_empty() {
							return Ok(quote!($ty_path::$vname));
						}
						let boxed_last = (info.slot)
							.is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
						let mut parts = Vec::with_capacity(payloads.len());
						for (i, p) in payloads.iter().enumerate() {
							let ty =
								IrType::Pds(info.payload_tys.get(i).copied().unwrap_or_default());
							let boxed = boxed_last && i + 1 == payloads.len();
							parts.push(self.emit_slot(p, &ty, scr_is_ref, boxed, rest)?);
						}
						Ok(quote!($ty_path::$vname($(for p in parts join(, ) => $p))))
					}
					other => bail!("variant pattern on {other:?}"),
				}
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let ty_path = self.target_ty(resolved);
				let known: Vec<(Ident, TypeId)> = self
					.struct_ir(resolved)
					.ty
					.record_fields()
					.unwrap_or_else(|| match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => {
							n.fields.iter().map(|(n, t)| (n.clone(), t.target)).collect()
						}
						_ => vec![],
					});
				let mut parts = Vec::with_capacity(fields.len());
				for (name, pat) in fields {
					let ty = (known.iter().find(|(n, _)| n == name))
						.map(|(_, t)| *t)
						.unwrap_or_default();
					let field = self.ctx.core.names.field(resolved, name.as_str());
					let boxed = self.ctx.core.names.boxed(resolved, name);
					let pat = self.emit_slot(pat, &IrType::Pds(ty), scr_is_ref, boxed, rest)?;
					parts.push(layout::field(&field, pat));
				}
				Ok(quote!($ty_path { $(for p in parts join(, ) => $p), .. }))
			}
		}
	}

	/// A pattern of what may be behind a `Box`, which patterns do not look through.
	fn emit_slot(
		&mut self,
		pat: &IrPattern,
		ty: &IrType,
		is_ref: bool,
		boxed: bool,
		rest: &mut Rest,
	) -> Result<rust::Tokens> {
		if !boxed || matches!(pat, IrPattern::Wildcard) {
			return self.emit_pattern(pat, ty, is_ref, rest);
		}
		if let IrPattern::Bind(var, bound) = pat
			&& is_ref
		{
			return Ok(quote!($(self.bind_pattern(*var, "v", bound, ty, true))));
		}
		let raw = self.declare("boxed");
		let value = match is_ref {
			true => quote!(&**$(&raw)),
			false => quote!(*$(&raw)),
		};
		let mut inner = Rest::default();
		let pat = self.emit_pattern(pat, ty, is_ref, &mut inner)?;
		rest.guards.extend(inner.guards);
		rest.binds.push(quote!(let $pat = $value else { unreachable!() };));
		rest.binds.extend(inner.binds);
		Ok(quote!($raw))
	}
}

/// Arms without the one for anything else after those for both `true` and `false`.
fn reachable(arms: &[(IrPattern, Block)]) -> &[(IrPattern, Block)] {
	let is = |pat: &IrPattern, b: bool| match pat {
		IrPattern::Const(IrConst::Bool(c)) => *c == b,
		IrPattern::Const(IrConst::Pds(cv)) => {
			matches!(cv.unwrap_transparent().as_value(), Some(Value::Bool(c)) if *c == b)
		}
		_ => false,
	};
	match arms {
		[known @ .., (IrPattern::Wildcard, _)]
			if [true, false].iter().all(|b| known.iter().any(|(p, _)| is(p, *b))) =>
		{
			known
		}
		arms => arms,
	}
}
