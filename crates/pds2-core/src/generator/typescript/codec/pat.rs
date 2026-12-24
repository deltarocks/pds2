use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{
	Block, IntRange, IrConst, IrExpr, IrPattern, IrType, IrVisitor, Stmt, VarId, walk_op, walk_stmt,
};
use crate::codec::Op;
use crate::generator::common::{resolve_alias, scalar_of};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::{TypeKind, Value};
use crate::specializer::Scalar;
use crate::struct_ir::{SumRepr, Type as StructType};

use super::stmt::Tail;
use super::{TsEmitter, TsInt, is_path};

type Body<'f, 'c, 'a> = &'f dyn Fn(&mut TsEmitter<'c, 'a>, &Block) -> Result<Vec<js::Tokens>>;

/// True if an arm leaves the loop around the match.
fn leaves_loop(arms: &[(IrPattern, Block)]) -> bool {
	struct Finder(bool);
	impl IrVisitor for Finder {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			self.0 |= matches!(stmt, Stmt::Break(_));
			walk_stmt(self, stmt);
		}
		fn visit_op(&mut self, op: &Op) {
			if !matches!(op, Op::Loop { .. } | Op::While { .. }) {
				walk_op(self, op);
			}
		}
	}
	let mut finder = Finder(false);
	for (_, blk) in arms {
		finder.visit_block(blk);
	}
	finder.0
}

fn declares(stmts: &[js::Tokens]) -> bool {
	stmts
		.iter()
		.any(|s| layout::text_starts(s, "const ") || layout::text_starts(s, "let "))
}

impl<'c, 'a> TsEmitter<'c, 'a> {
	pub(super) fn match_stmts(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		tail: &Tail,
	) -> Result<Vec<js::Tokens>> {
		self.match_with(scrutinee, arms, tail, &|em, blk| em.block(blk, tail))
	}

	/// The literal a constant pattern is told by.
	fn case_literal(&self, c: &IrConst, on: &IrType) -> Result<Option<js::Tokens>> {
		Ok(match c {
			IrConst::Pds(cv) => match cv.unwrap_transparent().as_value() {
				Some(Value::Signed(_) | Value::Unsigned(_)) => {
					let n = cv.unwrap_transparent().as_int();
					n.map(|n| Self::emit_int_lit(n, self.int_of_ty(on)))
				}
				Some(Value::String(s)) => Some(quote!($(quoted(s.as_str())))),
				Some(Value::Bool(b)) => Some(quote!($(b.to_string()))),
				_ => None,
			},
			IrConst::Int(n) => Some(Self::emit_int_lit(*n, self.int_of_ty(on))),
			IrConst::Bool(b) => Some(quote!($(b.to_string()))),
			_ => None,
		})
	}

	fn int_of_ty(&self, ty: &IrType) -> TsInt {
		match ty {
			IrType::Int(r) => TsInt::from_range(*r),
			IrType::Pds(id) if id.is_valid() => {
				match scalar_of(self.ctx.core.types, self.unwrap_transparent(*id)) {
					Some(Scalar::U64 | Scalar::I64) => TsInt::BigInt,
					_ => TsInt::Number,
				}
			}
			_ => TsInt::Number,
		}
	}

	/// What a switch over all arms is on and the case of each.
	fn cases(
		&mut self,
		subject: &js::Tokens,
		ty: &IrType,
		arms: &[(IrPattern, Block)],
	) -> Result<Option<(js::Tokens, Vec<Option<js::Tokens>>)>> {
		if arms.len() < 3 && !arms.iter().all(|(p, _)| matches!(p, IrPattern::Variant { .. })) {
			return Ok(None);
		}
		if leaves_loop(arms) {
			return Ok(None);
		}
		let mut cases = Vec::with_capacity(arms.len());
		if (arms.iter()).all(|(p, _)| matches!(p, IrPattern::Const(_) | IrPattern::Wildcard)) {
			for (pat, _) in arms {
				cases.push(match pat {
					IrPattern::Const(c) => match self.case_literal(c, ty)? {
						Some(c) => Some(c),
						None => return Ok(None),
					},
					_ => None,
				});
			}
			return Ok(Some((subject.clone(), cases)));
		}
		let IrType::Pds(id) = ty else {
			return Ok(None);
		};
		let owner = self.unwrap_transparent(*id);
		let tagged = matches!(
			self.struct_ir(owner).ty,
			StructType::Sum {
				repr: SumRepr::Tagged,
				..
			}
		);
		if !tagged || self.ctx.core.types[owner].ts_bool.is_some() {
			return Ok(None);
		}
		for (pat, _) in arms {
			cases.push(match pat {
				IrPattern::Variant { name, payloads }
					if (payloads.iter())
						.all(|p| matches!(p, IrPattern::Bind(..) | IrPattern::Wildcard)) =>
				{
					Some(quote!($(quoted(self.ctx.core.names.variant(owner, name.as_str())))))
				}
				IrPattern::Wildcard => None,
				_ => return Ok(None),
			});
		}
		Ok(Some((quote!($subject.kind), cases)))
	}

	/// Statements for a match, those of an arm being written by `body`.
	pub(super) fn match_with(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		tail: &Tail,
		body: Body<'_, 'c, 'a>,
	) -> Result<Vec<js::Tokens>> {
		let mut out = Vec::new();
		let on = self.emit_expr(scrutinee)?;
		self.take_before(&mut out);
		let ty = on.ty.clone();
		let constant = (arms.len() > 2)
			&& (arms.iter()).all(|(p, _)| matches!(p, IrPattern::Const(_) | IrPattern::Wildcard))
			&& !leaves_loop(arms);
		let subject = match constant || is_path(&on.tokens) {
			true => on.tokens,
			false => {
				let ident = self.declare("on");
				out.push(quote!(const $(&ident) = $(on.tokens);));
				quote!($ident)
			}
		};
		let var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let returns = matches!(tail, Tail::Return);
		if let Some((on, cases)) = self.cases(&subject, &ty, arms)? {
			let mut written = Vec::new();
			let mut has_default = false;
			for ((pat, blk), case) in arms.iter().zip(cases) {
				let (_, mut stmts) = self.arm(pat, blk, &subject, &ty, var, body)?;
				if !returns && !self.block_diverges(blk) {
					stmts.push(quote!(break;));
				}
				has_default |= case.is_none();
				let head = match case {
					Some(case) => quote!(case $case:),
					None => quote!(default:),
				};
				written.push(match declares(&stmts) {
					true => quote!($head $(layout::block(stmts))),
					false => {
						let mut arm = head;
						arm.indent();
						for (i, s) in stmts.into_iter().enumerate() {
							if i > 0 {
								arm.push();
							}
							arm.append(s);
						}
						arm.unindent();
						arm
					}
				});
			}
			let variants = matches!(arms[0].0, IrPattern::Variant { .. });
			if !has_default && !variants && !matches!(tail, Tail::Drop) {
				let errors = self.perror();
				written.push(quote! {
					default:
						throw new $errors.NoArmMatched.Error();
				});
			}
			out.push(quote!(switch ($on) $(layout::block(written))));
			return Ok(out);
		}
		let mut chain: Vec<(Option<js::Tokens>, Vec<js::Tokens>, bool)> = Vec::new();
		for (pat, blk) in arms {
			let (cond, stmts) = self.arm(pat, blk, &subject, &ty, var, body)?;
			let last = cond.is_none();
			let leaves = returns || self.block_diverges(blk);
			chain.push((cond, stmts, leaves));
			if last {
				break;
			}
		}
		let open = chain.iter().all(|(cond, ..)| cond.is_some());
		if open && !matches!(tail, Tail::Drop) {
			if self.exhaustive(&ty, arms) {
				if let Some(last) = chain.last_mut() {
					last.0 = None;
				}
			} else {
				let errors = self.perror();
				chain.push((None, vec![quote!(throw new $errors.NoArmMatched.Error();)], true));
			}
		}
		if chain.iter().rev().skip(1).all(|(_, _, leaves)| *leaves) {
			for (cond, stmts, _) in chain {
				match cond {
					Some(cond) => out.push(quote!(if ($cond) $(layout::block(stmts)))),
					None => out.extend(stmts),
				}
			}
			return Ok(out);
		}
		let mut whole = quote!();
		for (i, (cond, stmts, _)) in chain.into_iter().enumerate() {
			if stmts.is_empty() && cond.is_none() {
				break;
			}
			if i > 0 {
				whole.append(quote!($[' ']else$[' ']));
			}
			match cond {
				Some(cond) => whole.append(quote!(if ($cond) $(layout::block(stmts)))),
				None if i > 0 => whole.append(layout::block(stmts)),
				None => {
					out.extend(stmts);
					return Ok(out);
				}
			}
		}
		out.push(whole);
		Ok(out)
	}

	fn exhaustive(&self, ty: &IrType, arms: &[(IrPattern, Block)]) -> bool {
		let IrType::Pds(id) = ty else {
			return matches!(ty, IrType::Option(_)) && arms.len() == 2;
		};
		match &self.struct_ir(self.unwrap_transparent(*id)).ty {
			StructType::Sum { variants, .. } => arms.len() == variants.len(),
			_ => false,
		}
	}

	/// The condition of an arm, none if it always holds, and its statements.
	fn arm(
		&mut self,
		pat: &IrPattern,
		blk: &Block,
		subject: &js::Tokens,
		ty: &IrType,
		var: Option<VarId>,
		body: Body<'_, 'c, 'a>,
	) -> Result<(Option<js::Tokens>, Vec<js::Tokens>)> {
		let saved = self.range_env.clone();
		if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (var, pat) {
			self.range_env.set_var(v, IntRange::exact(*n));
		}
		let out = self.scoped(|em| {
			let mut conds = Vec::new();
			let mut stmts = Vec::new();
			em.emit_pattern(pat, subject.clone(), ty, &mut conds, &mut stmts)?;
			stmts.extend(body(em, blk)?);
			let cond = match conds.is_empty() {
				true => None,
				false => Some(quote!($(for c in conds join( && ) => $c))),
			};
			Ok((cond, stmts))
		});
		self.range_env = saved;
		out
	}

	fn bind_place(
		&mut self,
		var: VarId,
		ty: &IrType,
		on: &IrType,
		subject: js::Tokens,
		binds: &mut Vec<js::Tokens>,
	) {
		let ty = match (ty, on) {
			(IrType::Pds(id), _) if !id.is_valid() => on.clone(),
			(_, IrType::Int(_) | IrType::Float(_)) => on.clone(),
			_ => ty.clone(),
		};
		if let IrType::Int(r) = ty {
			self.range_env.set_var(var, r);
		} else if let IrType::Pds(id) = ty {
			self.range_env.set_pds_var(var, id);
		}
		if is_path(&subject) {
			self.places.insert(var, (subject, ty));
			return;
		}
		let ident = self.declare("v");
		binds.push(quote!(const $(&ident) = $subject;));
		self.bind(var, ident, ty);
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
				self.bind_place(*var, ty, scr_ty, subject, binds);
				Ok(())
			}
			IrPattern::At(var, ty, inner) => {
				self.emit_pattern(inner, subject.clone(), scr_ty, conds, binds)?;
				self.bind_place(*var, ty, scr_ty, subject, binds);
				Ok(())
			}
			IrPattern::Const(c) => {
				if let IrConst::Int(n) = c
					&& self.int_of_ty(scr_ty) == TsInt::Number
					&& !IntRange::JS_SAFE.contains(*n)
				{
					conds.push(quote!(false));
					return Ok(());
				}
				if let Some(c) = self.case_literal(c, scr_ty)? {
					conds.push(match layout::text(&c).as_str() {
						"true" => subject,
						"false" => quote!(!$subject),
						_ => quote!($subject === $c),
					});
					return Ok(());
				}
				let value = self.emit_const(c)?.tokens;
				let eq = self.ctx.core.runtime("equal");
				conds.push(quote!($eq($subject, $value)));
				Ok(())
			}
			IrPattern::Lit(e) => {
				let value = self.emit_expr(e)?.tokens;
				let eq = self.ctx.core.runtime("equal");
				conds.push(quote!($eq($subject, $value)));
				Ok(())
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				conds.push(quote!($(&subject) !== undefined));
				self.emit_pattern(inner, subject, &inner_ty, conds, binds)
			}
			IrPattern::None => {
				conds.push(quote!($subject === undefined));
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
					let boxed = self.ctx.core.names.boxed(resolved, &Ident::new(slot));
					let inner_subject = match boxed {
						true => quote!($subject.value),
						false => subject,
					};
					self.emit_pattern(inner, inner_subject, &IrType::Pds(value), conds, binds)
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
				let (variants, repr) = match &sir.ty {
					StructType::Sum {
						repr: SumRepr::Option,
						..
					} if name.as_str() == "none" => {
						conds.push(quote!($subject === null));
						return Ok(());
					}
					StructType::Sum {
						variants,
						repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
						..
					} if !variants.is_empty() => (variants, repr),
					other => bail!("variant pattern on {other:?}"),
				};
				if *repr == SumRepr::Tagged
					&& let Some(truthy) = &self.ctx.core.types[resolved].ts_bool
				{
					conds.push(match *truthy == *name {
						true => subject,
						false => quote!(!$subject),
					});
					return Ok(());
				}
				let variant = (variants.iter().find(|v| v.name == *name)).ok_or_else(|| {
					anyhow!(
						"variant {name:?} not found in {:?}",
						self.ctx.core.types[resolved].name
					)
				})?;
				let info = (variant.payload_info())
					.ok_or_else(|| anyhow!("unsupported variant payload in {:?}", variant.name))?;
				let kind = self.ctx.core.names.variant(resolved, variant.name.as_str());
				if *repr == SumRepr::UntaggedTs {
					let Some(p) = payloads.first() else {
						conds.push(quote!($subject === $(quoted(kind))));
						return Ok(());
					};
					conds.push(quote!(typeof $(&subject) !== "string"));
					let ty = IrType::Pds(info.payload_tys.first().copied().unwrap_or_default());
					return self.emit_pattern(p, subject, &ty, conds, binds);
				}
				conds.push(quote!($(&subject).kind === $(quoted(kind))));
				let boxed_last = (info.slot).is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
				for (i, p) in payloads.iter().enumerate() {
					let ty = IrType::Pds(info.payload_tys.get(i).copied().unwrap_or_default());
					let field = info.ts_fields.get(i).copied().unwrap_or("value");
					let place = match boxed_last && i + 1 == payloads.len() {
						true => quote!($(&subject).$field.value),
						false => quote!($(&subject).$field),
					};
					self.emit_pattern(p, place, &ty, conds, binds)?;
				}
				Ok(())
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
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
				for (name, pat) in fields {
					let ty = (known.iter().find(|(n, _)| n == name))
						.map(|(_, t)| *t)
						.unwrap_or_default();
					let field = self.ctx.core.names.field(resolved, name.as_str());
					let place = match self.ctx.core.names.boxed(resolved, name) {
						true => quote!($(&subject).$field.value),
						false => quote!($(&subject).$field),
					};
					self.emit_pattern(pat, place, &IrType::Pds(ty), conds, binds)?;
				}
				Ok(())
			}
		}
	}
}
