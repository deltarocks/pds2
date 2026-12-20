use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail, ensure};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{
	Block, CodecError, CodecIr, ConstructKind, IrConst, IrExpr, IrPattern, IrType, IrVisitor, Op,
	Stmt, VarId, walk_expr,
};
use crate::hir::TypeId;
use crate::mir::{TypeKind, TypeMap, Value};
use crate::specializer::Registry;
use crate::specializer::expr::Elaborator;
use crate::specializer::model::{Tokens, ident, text};

use super::lean_codec::LeanCodecEmitter;

pub struct LeanProofEmitter<'a> {
	pub types: &'a TypeMap,
	pub reg: &'a Registry,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a BTreeMap<TypeId, String>,
	pub irs: &'a BTreeMap<TypeId, CodecIr>,
	pub nominal_adts: &'a BTreeSet<TypeId>,
	pub emit_selection: bool,
	pub emit_totality: bool,
}

enum ProofKind<'a> {
	ConstUnion(ConstUnionInfo<'a>),
	PatternUnion(PatternUnionInfo<'a>),
	Container(ContainerInfo<'a>),
}

struct ConstArm<'a> {
	variant: Ident,
	is_void: bool,
	value: &'a IrExpr,
	raw: Option<Value>,
}

struct ConstUnionInfo<'a> {
	tag_ty: TypeId,
	tag_expr: &'a IrExpr,
	arms: Vec<ConstArm<'a>>,
	thrown: Vec<&'a IrExpr>,
	rest_thrown: bool,
}

enum PatternArm<'a> {
	Live {
		pat: &'a IrPattern,
		variant: Ident,
		is_void: bool,
		child_call: Option<(TypeId, &'a [(Ident, IrExpr)])>,
	},
	Thrown(&'a IrPattern),
}

struct PatternUnionInfo<'a> {
	tag_expr: &'a IrExpr,
	arms: Vec<PatternArm<'a>>,
}

struct StoredFieldInfo<'a> {
	name: Ident,
	var: VarId,
	child_ty: TypeId,
	args: &'a [(Ident, IrExpr)],
}

struct VirtualFieldInfo<'a> {
	name: Ident,
	var: VarId,
	ty: TypeId,
	expected: &'a IrExpr,
}

struct ContainerInfo<'a> {
	stored: Vec<StoredFieldInfo<'a>>,
	virtuals: Vec<VirtualFieldInfo<'a>>,
	selects: bool,
}

#[derive(Default)]
struct Subst {
	vars: BTreeMap<VarId, Tokens>,
}

impl<'a> LeanProofEmitter<'a> {
	fn codec_emitter(&self) -> LeanCodecEmitter<'a> {
		LeanCodecEmitter {
			types: self.types,
			reg: self.reg,
			elab: self.elab,
			names: self.names,
		}
	}

	fn ty_name(&self, id: TypeId) -> Result<Tokens> {
		self.names
			.get(&id)
			.or_else(|| self.names.get(&self.elab.resolve(id)))
			.map(|n| text(n.clone()))
			.ok_or_else(|| anyhow!("no Lean name for {}", self.types[id].name.readable_name()))
	}

	fn is_never_block(&self, blk: &Block) -> bool {
		for stmt in &blk.stmts {
			let op = match stmt {
				Stmt::Let { op, .. } | Stmt::Do(op) => op,
				_ => continue,
			};
			match op {
				Op::Fail(CodecError::Thrown { .. }) => return true,
				Op::CallDecode { ty, .. } if self.reg.is_never(self.types, *ty) => return true,
				Op::WithContext { body, .. } if self.is_never_block(body) => return true,
				_ => {}
			}
		}
		false
	}

	fn is_no_arm_matched(&self, blk: &Block) -> bool {
		blk.stmts.iter().any(|s| {
			matches!(
				s,
				Stmt::Do(Op::Fail(CodecError::Runtime {
					name: "NoArmMatched",
					..
				})) | Stmt::Let {
					op: Op::Fail(CodecError::Runtime {
						name: "NoArmMatched",
						..
					}),
					..
				}
			)
		})
	}

	fn unwrap_decision<'b>(blk: &'b Block) -> Option<&'b Op> {
		match blk.stmts.as_slice() {
			[Stmt::Let { op, .. }] | [Stmt::Do(op)] => match op {
				Op::If {
					cond: IrExpr::Const(IrConst::Bool(true)),
					then_blk,
					..
				} => Self::unwrap_decision(then_blk),
				other => Some(other),
			},
			_ => None,
		}
	}

	fn extract_raw_value(expr: &IrExpr) -> Option<Value> {
		match expr {
			IrExpr::Const(IrConst::Bool(b)) => Some(Value::Bool(*b)),
			IrExpr::Const(IrConst::Int(n)) => Some(Value::Signed(*n)),
			IrExpr::Const(IrConst::Discriminant(d)) => Some(Value::UnionDescriminator(d.clone())),
			IrExpr::Const(IrConst::Pds(c)) => c.as_value().cloned(),
			IrExpr::Coerce { val, .. } => Self::extract_raw_value(val),
			_ => None,
		}
	}

	fn extract_variant_arm<'b>(
		&self,
		blk: &'b Block,
		expected_ty: TypeId,
	) -> Option<(Ident, bool, Option<(TypeId, &'b [(Ident, IrExpr)])>)> {
		let IrExpr::Construct {
			ty,
			kind: ConstructKind::Variant(variant, payload),
		} = &blk.ret
		else {
			return None;
		};
		if self.elab.resolve(*ty) != expected_ty {
			return None;
		}
		let child_call = blk.stmts.iter().find_map(|s| match s {
			Stmt::Let {
				op: Op::CallDecode { ty, args, .. },
				..
			} => Some((self.elab.resolve(*ty), args.as_slice())),
			_ => None,
		});
		Some((variant.clone(), payload.is_empty(), child_call))
	}

	fn analyze_union(
		&self,
		id: TypeId,
		ir: &'a CodecIr,
		analyzed: &BTreeMap<TypeId, ProofKind<'a>>,
	) -> Result<Option<ProofKind<'a>>> {
		if ir.params.is_empty() {
			return Ok(None);
		}
		// Expect first statement to bind the external tag from a pure expression.
		let [first, rest @ ..] = ir.decode.stmts.as_slice() else {
			return Ok(None);
		};
		let Stmt::Let {
			var: tag_var,
			ty: IrType::Pds(tag_ty),
			op: Op::Eval(tag_expr),
			..
		} = first
		else {
			return Ok(None);
		};
		let decision_op = match rest {
			[Stmt::Let { op, .. }] | [Stmt::Do(op)] => match op {
				Op::If {
					cond: IrExpr::Const(IrConst::Bool(true)),
					then_blk,
					..
				} => Self::unwrap_decision(then_blk),
				other => Some(other),
			},
			_ => return Ok(None),
		};
		let Some(mut cur_op) = decision_op else {
			return Ok(None);
		};

		let mut const_arms: Vec<ConstArm<'a>> = Vec::new();
		let mut thrown: Vec<&'a IrExpr> = Vec::new();
		let mut pat_arms: Vec<PatternArm<'a>> = Vec::new();
		let mut rest_thrown = false;

		loop {
			match cur_op {
				Op::If {
					cond: IrExpr::Eq(lhs, rhs),
					then_blk,
					else_blk,
				} if matches!(lhs.as_ref(), IrExpr::Var(v) if *v == *tag_var) => {
					if self.is_never_block(then_blk) {
						thrown.push(rhs);
					} else if let Some((variant, is_void, child_call)) =
						self.extract_variant_arm(then_blk, id)
					{
						if let Some((child_ty, _)) = child_call {
							ensure!(
								!Self::kind_selects(analyzed.get(&child_ty)),
								"variant {variant:?} holds a tagged value under a constant tag, which is not modelled"
							);
						}
						const_arms.push(ConstArm {
							variant,
							is_void,
							value: rhs,
							raw: Self::extract_raw_value(rhs),
						});
					} else {
						return Ok(None);
					}
					if let Some(next) = Self::unwrap_decision(else_blk) {
						cur_op = next;
					} else if self.is_no_arm_matched(else_blk) {
						break;
					} else if self.is_never_block(else_blk) {
						rest_thrown = true;
						break;
					} else {
						// Live catch-all default: not a selective union.
						return Ok(None);
					}
				}
				Op::Match { scrutinee, arms }
					if matches!(scrutinee, IrExpr::Var(v) if *v == *tag_var) =>
				{
					let [(pat, then_blk), (IrPattern::Wildcard, else_blk)] = arms.as_slice() else {
						return Ok(None);
					};
					if matches!(pat, IrPattern::Wildcard) && self.is_never_block(then_blk) {
						rest_thrown = true;
					} else if self.is_never_block(then_blk) {
						pat_arms.push(PatternArm::Thrown(pat));
					} else if let Some((variant, is_void, child_call)) =
						self.extract_variant_arm(then_blk, id)
					{
						pat_arms.push(PatternArm::Live {
							pat,
							variant,
							is_void,
							child_call,
						});
					} else {
						return Ok(None);
					}
					if let Some(next) = Self::unwrap_decision(else_blk) {
						cur_op = next;
					} else if self.is_no_arm_matched(else_blk) {
						break;
					} else if self.is_never_block(else_blk) {
						rest_thrown = true;
						break;
					} else {
						return Ok(None);
					}
				}
				Op::Fail(CodecError::Runtime {
					name: "NoArmMatched",
					..
				}) => break,
				Op::Fail(CodecError::Thrown { .. }) => {
					rest_thrown = true;
					break;
				}
				Op::CallDecode { ty, .. } if self.reg.is_never(self.types, *ty) => {
					rest_thrown = true;
					break;
				}
				_ => return Ok(None),
			}
		}

		if !pat_arms.is_empty() {
			ensure!(
				thrown.is_empty(),
				"a union that matches patterns throws on a pattern or by default, not on a constant"
			);
		}
		match (const_arms.is_empty(), pat_arms.is_empty()) {
			(false, true) => Ok(Some(ProofKind::ConstUnion(ConstUnionInfo {
				tag_ty: *tag_ty,
				tag_expr,
				arms: const_arms,
				thrown,
				rest_thrown,
			}))),
			(true, false) => Ok(Some(ProofKind::PatternUnion(PatternUnionInfo {
				tag_expr,
				arms: pat_arms,
			}))),
			(true, true) => bail!("every arm of the union throws, there is nothing to model"),
			(false, false) => bail!("a union matches either constants or patterns"),
		}
	}

	fn analyze_container(
		&self,
		id: TypeId,
		ir: &'a CodecIr,
		analyzed: &BTreeMap<TypeId, ProofKind<'a>>,
	) -> Option<ProofKind<'a>> {
		let IrExpr::Construct {
			ty,
			kind: ConstructKind::Record(stored_pairs),
		} = &ir.decode.ret
		else {
			return None;
		};
		if self.elab.resolve(*ty) != id {
			return None;
		}
		// Map decoded VarId -> (declared field TypeId, resolved child TypeId, args).
		let mut decoded: BTreeMap<VarId, (TypeId, TypeId, &'a [(Ident, IrExpr)])> = BTreeMap::new();
		let mut virtuals: Vec<VirtualFieldInfo<'a>> = Vec::new();
		for stmt in &ir.decode.stmts {
			match stmt {
				Stmt::Let {
					var,
					ty: IrType::Pds(decl_ty),
					op: Op::CallDecode { ty, args, .. },
					..
				} => {
					decoded.insert(*var, (*decl_ty, self.elab.resolve(*ty), args.as_slice()));
				}
				Stmt::Do(Op::Guard {
					err:
						CodecError::VirtualFieldMismatch {
							field,
							got,
							expected,
						},
					..
				}) => {
					if let IrExpr::Var(v) = got.as_ref()
						&& let Some((decl_ty, _, _)) = decoded.get(v)
					{
						// Preserve the schema-declared field type (e.g. alias `Flags` rather than resolved `FlagsValue`).
						let field_ty = match &self.types[id].kind {
							TypeKind::Native(n) => n
								.fields
								.iter()
								.find(|(n, _)| n == field)
								.map(|(_, t)| t.target)
								.unwrap_or(*decl_ty),
							_ => *decl_ty,
						};
						virtuals.push(VirtualFieldInfo {
							name: field.clone(),
							var: *v,
							ty: field_ty,
							expected,
						});
					}
				}
				_ => {}
			}
		}

		let mut stored = Vec::with_capacity(stored_pairs.len());
		let mut selects = false;
		for (name, expr) in stored_pairs {
			let IrExpr::Var(var) = expr else {
				continue;
			};
			let Some((_, child_ty, args)) = decoded.get(var) else {
				continue;
			};
			if Self::kind_selects(analyzed.get(child_ty)) {
				selects = true;
			}
			stored.push(StoredFieldInfo {
				name: name.clone(),
				var: *var,
				child_ty: *child_ty,
				args,
			});
		}

		if virtuals.is_empty() && !selects {
			return None;
		}
		Some(ProofKind::Container(ContainerInfo {
			stored,
			virtuals,
			selects,
		}))
	}

	fn kind_selects(kind: Option<&ProofKind<'_>>) -> bool {
		match kind {
			Some(ProofKind::ConstUnion(_) | ProofKind::PatternUnion(_)) => true,
			Some(ProofKind::Container(c)) => c.selects,
			None => false,
		}
	}

	fn params_tokens(&self, id: TypeId) -> Result<Tokens> {
		let mut out = Tokens::new();
		for (name, ty) in &self.types[id].params {
			let n = ident(name.as_str());
			let ty_tok = self.ty_name(*ty)?;
			out.space();
			quote_in!(out => ($n : $ty_tok));
		}
		Ok(out)
	}

	fn emit_pure_pattern(&self, pat: &IrPattern, binds: bool, ty: Option<TypeId>) -> Result<Tokens> {
		let ce = self.codec_emitter();
		Ok(match pat {
			IrPattern::Wildcard => quote!(_),
			IrPattern::Bind(_, _) if !binds => quote!(_),
			IrPattern::Bind(v, _) => text(LeanCodecEmitter::var_name(*v)),
			IrPattern::At(v, _, inner) => {
				if !binds {
					self.emit_pure_pattern(inner, false, ty)?
				} else {
					let var = text(LeanCodecEmitter::var_name(*v));
					let sub = self.emit_pure_pattern(inner, true, ty)?;
					quote!($var@($sub))
				}
			}
			IrPattern::Const(c) => match c {
				IrConst::Bool(b) => text(b.to_string()),
				IrConst::Int(n) => {
					if *n < 0 {
						quote!(($(n.to_string())))
					} else {
						text(n.to_string())
					}
				}
				IrConst::Discriminant(d) => quote!(.$(ident(d.as_str()))),
				IrConst::Pds(e) => text(ce.pds_const(e)?),
				other => bail!("unsupported pattern constant {other:?}"),
			},
			IrPattern::Wrap(inner) => self.emit_pure_pattern(inner, binds, ty)?,
			IrPattern::Variant { name, payloads } => {
				let head = ident(name.as_str());
				if payloads.is_empty() {
					// Check if the underlying inductive constructor carries a payload.
					let needs_wild = ty.is_some_and(|t| {
						let r = self.elab.resolve(t);
						let TypeKind::Native(n) = &self.types[r].kind else {
							return false;
						};
						n.fields
							.iter()
							.find(|(f, _)| f == name)
							.is_some_and(|(_, fty)| !self.types.is_void(fty.target))
					});
					if needs_wild {
						quote!(.$head _)
					} else {
						quote!(.$head)
					}
				} else {
					let parts: Vec<Tokens> = payloads
						.iter()
						.map(|p| self.emit_pure_pattern(p, binds, None))
						.collect::<Result<_>>()?;
					quote!(.$head $(for p in parts join($[' ']) => $p))
				}
			}
			IrPattern::Record { fields } => {
				let parts: Vec<Tokens> = fields
					.iter()
					.map(|(n, p)| {
						let fname = ident(n.as_str());
						let pat = self.emit_pure_pattern(p, binds, None)?;
						Ok(quote!($fname := $pat))
					})
					.collect::<Result<_>>()?;
				quote!({ $(for p in parts join(, ) => $p), .. })
			}
			other => bail!("pattern {other:?} is not modelled"),
		})
	}

	fn emit_pure_expr(&self, expr: &IrExpr, subst: &Subst) -> Result<Tokens> {
		let ce = self.codec_emitter();
		Ok(match expr {
			IrExpr::Var(v) => match subst.vars.get(v) {
				Some(s) => s.clone(),
				None => text(LeanCodecEmitter::var_name(*v)),
			},
			IrExpr::Param(p) => text(ident(p.as_str())),
			IrExpr::SelfVal => quote!(v),
			IrExpr::Const(c) => match c {
				IrConst::Unit => quote!(()),
				IrConst::Bool(b) => text(b.to_string()),
				IrConst::Int(n) => {
					if *n < 0 {
						quote!(($(n.to_string())))
					} else {
						text(n.to_string())
					}
				}
				IrConst::Discriminant(d) => quote!(.$(ident(d.as_str()))),
				IrConst::Pds(e) => text(ce.pds_const(e)?),
				other => bail!("constant {other:?} is not modelled"),
			},
			IrExpr::Coerce { val, .. } => self.emit_pure_expr(val, subst)?,
			IrExpr::Unwrap(inner) => self.emit_pure_expr(inner, subst)?,
			IrExpr::RecordField { base, field } => {
				let b = self.emit_pure_expr(base, subst)?;
				let f = ident(field.as_str());
				quote!($b.$f)
			}
			IrExpr::VirtualCall { ty, name, base, .. } => {
				let t = self.ty_name(*ty)?;
				let n = ident(name.as_str());
				let b = self.emit_pure_expr(base, subst)?;
				quote!(($t.$n $b))
			}
			IrExpr::Construct { ty, kind } => match kind {
				ConstructKind::Literal(inner) => self.emit_pure_expr(inner, subst)?,
				ConstructKind::Wrap(inner) => {
					let v = self.emit_pure_expr(inner, subst)?;
					if ce.is_option_type(*ty) {
						quote!((Option.some $v))
					} else {
						v
					}
				}
				ConstructKind::Variant(name, payloads) => {
					let ty_name = self.ty_name(*ty)?;
					if ce.is_option_type(*ty) && name.as_str() == "none" {
						return Ok(quote!(Option.none));
					}
					let vname = ident(name.as_str());
					if payloads.is_empty() {
						quote!(($ty_name.$vname))
					} else {
						let parts: Vec<Tokens> = payloads
							.iter()
							.map(|e| self.emit_pure_expr(e, subst))
							.collect::<Result<_>>()?;
						quote!(($ty_name.$vname $(for p in parts join($[' ']) => $p)))
					}
				}
				ConstructKind::Record(fields) => {
					if fields.is_empty() && ce.is_empty_type(*ty) {
						return Ok(quote!(()));
					}
					let ty_name = self.ty_name(*ty)?;
					let parts: Vec<Tokens> = fields
						.iter()
						.map(|(n, e)| {
							let fname = ident(n.as_str());
							let val = self.emit_pure_expr(e, subst)?;
							Ok(quote!($fname := $val))
						})
						.collect::<Result<_>>()?;
					quote!(({ $(for p in parts join(, ) => $p) } : $ty_name))
				}
				ConstructKind::List(items) => {
					let parts: Vec<Tokens> = items
						.iter()
						.map(|e| self.emit_pure_expr(e, subst))
						.collect::<Result<_>>()?;
					quote!([$(for p in parts join(, ) => $p)])
				}
				other => bail!("construction {other:?} is not modelled"),
			},
			IrExpr::MatchExpr { scrutinee, arms } => {
				let scrut = self.emit_pure_expr(scrutinee, subst)?;
				let mut arm_tokens = Vec::with_capacity(arms.len());
				for (pat, rhs) in arms {
					let p = self.emit_pure_pattern(pat, true, None)?;
					let r = self.emit_pure_expr(rhs, subst)?;
					arm_tokens.push(quote!(| $p => $r));
				}
				quote! {
					(match $scrut with
						$(for a in arm_tokens join($['\r']) => $a))
				}
			}
			other => bail!("expression {other:?} is not modelled"),
		})
	}

	fn emit_selected_call(
		&self,
		target: TypeId,
		args: &[(Ident, IrExpr)],
		value: Tokens,
		subst: &Subst,
	) -> Result<Tokens> {
		let target_name = self.ty_name(target)?;
		let mut arg_tokens = Vec::with_capacity(self.types[target].params.len());
		for (param, _) in &self.types[target].params {
			let (_, arg) = args
				.iter()
				.find(|(n, _)| n == param)
				.ok_or_else(|| {
					anyhow!(
						"{} is used without {param:?}",
						self.types[target].name.readable_name()
					)
				})?;
			arg_tokens.push(self.emit_pure_expr(arg, subst)?);
		}
		Ok(quote!($target_name.Selected$(for a in arg_tokens => $[' ']$a) $value))
	}

	fn expr_uses_var(expr: &IrExpr, target: VarId) -> bool {
		struct Finder {
			target: VarId,
			found: bool,
		}
		impl IrVisitor for Finder {
			fn visit_expr(&mut self, expr: &IrExpr) {
				if self.found {
					return;
				}
				if matches!(expr, IrExpr::Var(v) if *v == self.target) {
					self.found = true;
					return;
				}
				walk_expr(self, expr);
			}
		}
		let mut f = Finder {
			target,
			found: false,
		};
		expr.accept(&mut f);
		f.found
	}

	fn collect_match_scrutinees(expr: &IrExpr, stored: &[StoredFieldInfo<'_>], out: &mut Vec<usize>) {
		struct Collector<'s, 'o> {
			stored: &'s [StoredFieldInfo<'s>],
			out: &'o mut Vec<usize>,
		}
		impl IrVisitor for Collector<'_, '_> {
			fn visit_expr(&mut self, expr: &IrExpr) {
				if let IrExpr::MatchExpr { scrutinee, .. } = expr
					&& let IrExpr::Var(v) = scrutinee.as_ref()
					&& let Some(at) = self.stored.iter().position(|f| f.var == *v)
					&& !self.out.contains(&at)
				{
					self.out.push(at);
				}
				walk_expr(self, expr);
			}
		}
		expr.accept(&mut Collector { stored, out });
	}

	fn emit_const_union(&self, id: TypeId, info: &ConstUnionInfo<'a>) -> Result<Tokens> {
		let name = &self.ty_name(id)?;
		let tag_name = &self.ty_name(info.tag_ty)?;
		let empty_subst = Subst::default();
		let mut items: Vec<Tokens> = Vec::new();

		// 1. Arm, arm, tag, select definitions (shared by Selection and Totality)
		let arm_variants: Vec<String> = info
			.arms
			.iter()
			.map(|a| ident(a.variant.as_str()))
			.collect();
		items.push(quote! {
			inductive $name.Arm where
				$(for v in &arm_variants join($['\r']) => | $v)
		});

		let arm_cases: Vec<Tokens> = info
			.arms
			.iter()
			.zip(&arm_variants)
			.map(|(arm, v)| {
				if arm.is_void {
					quote!(| .$v => .$v)
				} else {
					quote!(| .$v _ => .$v)
				}
			})
			.collect();
		items.push(quote! {
			def $name.arm : $name -> $name.Arm
				$(for c in arm_cases join($['\r']) => $c)
		});

		let mut tag_cases = Vec::with_capacity(info.arms.len());
		for (arm, v) in info.arms.iter().zip(&arm_variants) {
			let val = self.emit_pure_expr(arm.value, &empty_subst)?;
			tag_cases.push(if arm.is_void {
				quote!(| .$v => $val)
			} else {
				quote!(| .$v _ => $val)
			});
		}
		items.push(quote! {
			def $name.tag : $name -> $tag_name
				$(for c in tag_cases join($['\r']) => $c)
		});

		let numeric = info
			.arms
			.iter()
			.all(|a| matches!(a.raw, Some(Value::Unsigned(_) | Value::Signed(_))));
		if numeric {
			let mut branches = Vec::with_capacity(info.arms.len());
			for (arm, v) in info.arms.iter().zip(&arm_variants) {
				let val = self.emit_pure_expr(arm.value, &empty_subst)?;
				branches.push(quote!(if tag = $val then Option.some .$v else));
			}
			items.push(quote! {
				def $name.select (tag : $tag_name) : Option $name.Arm :=
					$(for b in branches join($['\r']) => $b)
					Option.none
			});
		} else {
			let exhaustive = match info.arms.first().and_then(|a| a.raw.as_ref()) {
				Some(Value::Bool(_)) => {
					info.arms.iter().any(|a| matches!(a.raw, Some(Value::Bool(false))))
						&& info.arms.iter().any(|a| matches!(a.raw, Some(Value::Bool(true))))
				}
				_ => {
					let resolved = self.elab.resolve(info.tag_ty);
					let all = match &self.types[resolved].kind {
						TypeKind::Native(n) => n.fields.len(),
						_ => 0,
					};
					let named: BTreeSet<String> = info
						.arms
						.iter()
						.filter_map(|a| a.raw.as_ref().map(|r| format!("{r:?}")))
						.collect();
					all > 0 && named.len() == all
				}
			};
			let mut cases = Vec::with_capacity(info.arms.len() + usize::from(!exhaustive));
			for (arm, v) in info.arms.iter().zip(&arm_variants) {
				let val = self.emit_pure_expr(arm.value, &empty_subst)?;
				cases.push(quote!(| $val => Option.some .$v));
			}
			if !exhaustive {
				cases.push(quote!(| _ => Option.none));
			}
			items.push(quote! {
				def $name.select (tag : $tag_name) : Option $name.Arm :=
					match tag with
					$(for c in cases join($['\r']) => $c)
			});
		}

		// 2. Selection theorems & Selected predicate
		if self.emit_selection {
			let params = self.params_tokens(id)?;
			let tag_value = self.emit_pure_expr(info.tag_expr, &empty_subst)?;
			items.push(quote! {
				theorem $name.select_tag (v : $name) : $name.select v.tag = Option.some v.arm := by
					cases v <;> rfl
			});
			items.push(quote! {
				theorem $name.select_determines (tag : $tag_name) (v : $name) : $name.select tag = Option.some v.arm -> tag = v.tag := by
					intro h
					cases v <;> simp only [$name.select, $name.arm] at h <;> ($("repeat'") split at h) <;> simp_all [$name.tag]
			});
			items.push(quote! {
				@[simp] theorem $name.select_iff (tag : $tag_name) (v : $name) : $name.select tag = Option.some v.arm <-> tag = v.tag :=
					Iff.intro ($name.select_determines tag v) (fun h => by subst h; exact $name.select_tag v)
			});
			items.push(quote! {
				@[simp] def $name.Selected$params (v : $name) : Prop :=
					$name.select $tag_value = Option.some v.arm
			});
			if !info.thrown.is_empty() {
				let parts: Vec<Tokens> = info
					.thrown
					.iter()
					.map(|e| {
						let val = self.emit_pure_expr(e, &empty_subst)?;
						Ok(quote!($name.select $val = Option.none))
					})
					.collect::<Result<_>>()?;
				items.push(quote! {
					theorem $name.select_thrown : $(for p in parts join($[' ']$("/\\")$[' ']) => $p) := by
						simp [$name.select]
				});
			}
		}

		// 3. Totality theorems
		if self.emit_totality {
			if !info.rest_thrown {
				let none = if info.thrown.is_empty() {
					quote!(Not ($name.select tag = Option.none))
				} else {
					let parts: Vec<Tokens> = info
						.thrown
						.iter()
						.map(|e| {
							let val = self.emit_pure_expr(e, &empty_subst)?;
							Ok(quote!(tag = $val))
						})
						.collect::<Result<_>>()?;
					quote!($name.select tag = Option.none -> $(for p in parts join($[' ']$("\\/")$[' ']) => $p))
				};
				items.push(quote! {
					theorem $name.select_total (tag : $tag_name) : $none := by
						first | (cases tag <;> simp [$name.select]; done) | (revert tag; decide)
				});
			}
			items.push(quote! {
				theorem $name.tag_injective (a b : $name) : a.tag = b.tag -> a.arm = b.arm := by
					cases a <;> cases b <;> simp [$name.tag, $name.arm]
			});
		}

		Ok(quote!($(for item in items join($['\n']) => $item)))
	}

	fn emit_pattern_union(
		&self,
		id: TypeId,
		info: &PatternUnionInfo<'a>,
		analyzed: &BTreeMap<TypeId, ProofKind<'a>>,
	) -> Result<Tokens> {
		if !self.emit_selection {
			return Ok(Tokens::new());
		}
		let name = &self.ty_name(id)?;
		let params = self.params_tokens(id)?;
		let empty_subst = Subst::default();
		let tag_value = self.emit_pure_expr(info.tag_expr, &empty_subst)?;

		let live = info
			.arms
			.iter()
			.rposition(|a| matches!(a, PatternArm::Live { .. }))
			.map_or(0, |at| at + 1);
		let mut rows = Vec::with_capacity(live + 1);
		for arm in &info.arms[..live] {
			match arm {
				PatternArm::Thrown(pat) => {
					let p = self.emit_pure_pattern(pat, false, None)?;
					rows.push(quote!(| $p, _ => False));
				}
				PatternArm::Live {
					pat,
					variant,
					is_void,
					child_call,
				} => {
					let holds = match child_call {
						Some((child_ty, child_args))
							if !*is_void && Self::kind_selects(analyzed.get(child_ty)) =>
						{
							Some(self.emit_selected_call(
								*child_ty,
								child_args,
								quote!(value),
								&empty_subst,
							)?)
						}
						_ => None,
					};
					let head = ident(variant.as_str());
					let val_pat = match (&holds, *is_void) {
						(_, true) => quote!(.$head),
						(Some(_), false) => quote!(.$head value),
						(None, false) => quote!(.$head _),
					};
					let p = self.emit_pure_pattern(pat, holds.is_some(), None)?;
					let rhs = holds.unwrap_or_else(|| quote!(True));
					rows.push(quote!(| $p, $val_pat => $rhs));
				}
			}
		}
		rows.push(quote!(| _, _ => False));
		Ok(quote! {
			@[simp] def $name.Selected$params (v : $name) : Prop :=
				match $tag_value, v with
				$(for r in rows join($['\r']) => $r)
		})
	}

	fn emit_container(
		&self,
		id: TypeId,
		info: &ContainerInfo<'a>,
		analyzed: &BTreeMap<TypeId, ProofKind<'a>>,
	) -> Result<Tokens> {
		if !self.emit_selection {
			return Ok(Tokens::new());
		}
		let name = &self.ty_name(id)?;
		let params = &self.params_tokens(id)?;
		let mut items: Vec<Tokens> = Vec::new();

		let mut stored_subst = Subst::default();
		for f in &info.stored {
			let fname = ident(f.name.as_str());
			stored_subst.vars.insert(f.var, quote!(v.$fname));
		}

		// 1. Virtual field reconstruction functions
		for vf in &info.virtuals {
			let vname = ident(vf.name.as_str());
			let vty = self.ty_name(vf.ty)?;
			let body = self.emit_pure_expr(vf.expected, &stored_subst)?;
			items.push(quote! {
				@[simp] def $name.$vname$params (v : $name) : $vty :=
					$body
			});
		}

		if !info.selects {
			return Ok(quote!($(for item in items join($['\n']) => $item)));
		}

		// 2. Selected predicate (virtual fields replaced with `(Name.virt params v)`)
		let mut sel_subst = Subst {
			vars: stored_subst.vars.clone(),
		};
		for vf in &info.virtuals {
			let vname = ident(vf.name.as_str());
			let ps: Vec<String> = self.types[id]
				.params
				.iter()
				.map(|(p, _)| ident(p.as_str()))
				.collect();
			let call = quote!(($name.$vname$(for p in ps => $[' ']$p) v));
			sel_subst.vars.insert(vf.var, call);
		}
		let mut parts = Vec::new();
		for f in &info.stored {
			if Self::kind_selects(analyzed.get(&f.child_ty)) {
				let fname = ident(f.name.as_str());
				parts.push(self.emit_selected_call(
					f.child_ty,
					f.args,
					quote!(v.$fname),
					&sel_subst,
				)?);
			}
		}
		items.push(quote! {
			@[simp] def $name.Selected$params (v : $name) : Prop :=
				$(for p in parts join($[' ']$("/\\")$['\r']) => $p)
		});

		if !self.types[id].params.is_empty() || info.virtuals.is_empty() {
			return Ok(quote!($(for item in items join($['\n']) => $item)));
		}

		// 3. virtual_fields_select & virtual_fields_determined theorems
		let mut scrutinees = Vec::new();
		for vf in &info.virtuals {
			Self::collect_match_scrutinees(vf.expected, &info.stored, &mut scrutinees);
		}
		let binders: Vec<String> = (0..info.stored.len()).map(|i| format!("f{i}")).collect();
		let cases: Vec<String> = scrutinees.iter().map(|at| format!("f{at}")).collect();

		items.push(quote! {
			theorem $name.virtual_fields_select (v : $name) : $name.Selected v := by
				cases v with
				| mk $(for b in &binders join($[' ']) => $b) =>
					$(for f in &cases => cases $f <;>$[' '])simp
		});

		let mut free_subst = Subst {
			vars: stored_subst.vars.clone(),
		};
		let mut determined = Vec::new();
		for vf in &info.virtuals {
			let vname = ident(vf.name.as_str());
			free_subst.vars.insert(vf.var, text(vname.clone()));
			let read = info.stored.iter().any(|f| {
				f.args
					.iter()
					.any(|(_, arg)| Self::expr_uses_var(arg, vf.var))
			});
			if read {
				let is_adt = self.nominal_adts.contains(&self.elab.resolve(vf.ty));
				determined.push((vname, self.ty_name(vf.ty)?, is_adt));
			}
		}

		if !determined.is_empty() {
			let mut free_parts = Vec::new();
			for f in &info.stored {
				if Self::kind_selects(analyzed.get(&f.child_ty)) {
					let fname = ident(f.name.as_str());
					free_parts.push(self.emit_selected_call(
						f.child_ty,
						f.args,
						quote!(v.$fname),
						&free_subst,
					)?);
				}
			}
			let adt_cases: Vec<&str> = determined
				.iter()
				.filter(|(_, _, is_adt)| *is_adt)
				.map(|(f, _, _)| f.as_str())
				.collect();
			items.push(quote! {
				theorem $name.virtual_fields_determined $(for (f, ty, _) in &determined join($[' ']) => ($f : $ty)) (v : $name) : $(for p in free_parts join($[' ']$("/\\")$[' ']) => $p) -> $(for (f, _, _) in &determined join($[' ']$("/\\")$[' ']) => $f = $name.$f v) := by
					intro h
					cases v with
					| mk $(for b in &binders join($[' ']) => $b) =>
						$(for f in &cases => cases $f <;>$[' '])$(for &f in &adt_cases => cases $f <;>$[' '])simp_all <;> (rename_i x; cases x; simp_all)
			});
		}

		Ok(quote!($(for item in items join($['\n']) => $item)))
	}

	/// Analyze all types in topological order and emit Lean proof defs/theorems keyed by `TypeId`.
	pub fn emit_all(&self, ordered: &[TypeId]) -> Result<BTreeMap<TypeId, Tokens>> {
		let mut analyzed: BTreeMap<TypeId, ProofKind<'a>> = BTreeMap::new();
		let mut emitted: BTreeMap<TypeId, Tokens> = BTreeMap::new();

		for &id in ordered {
			let resolved = self.elab.resolve(id);
			if id != resolved {
				continue;
			}
			let Some(ir) = self.irs.get(&id) else {
				continue;
			};
			let kind = if let Some(u) = self.analyze_union(id, ir, &analyzed)? {
				Some(u)
			} else {
				self.analyze_container(id, ir, &analyzed)
			};
			let Some(kind) = kind else {
				continue;
			};
			let code = match &kind {
				ProofKind::ConstUnion(info) => self.emit_const_union(id, info)?,
				ProofKind::PatternUnion(info) => self.emit_pattern_union(id, info, &analyzed)?,
				ProofKind::Container(info) => self.emit_container(id, info, &analyzed)?,
			};
			analyzed.insert(id, kind);
			if !code.is_empty() {
				emitted.insert(id, code);
			}
		}

		Ok(emitted)
	}
}
