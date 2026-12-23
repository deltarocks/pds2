use std::cell::Cell;
use std::collections::BTreeMap;

use anyhow::{Context as _, Result, anyhow, bail};

use crate::ast::{BinOp, FieldRefSegment, Ident};
use crate::generator::common::scalar_of;
use crate::hir::TypeId;
use crate::mir::{self, ConstVal, Construction, Expr, TypeKind, TypeMap};
use crate::specializer::eval::{int_of, signed, width};
use crate::specializer::expr::{Elaborator, describe, wrapped};
use crate::specializer::{Registry, Scalar, Wire};

use super::ir::*;

#[derive(Clone, Default)]
pub struct MirScope {
	pub self_val: Option<(TypeId, IrExpr)>,
	/// When `Some`, `FieldRefSegment::Arg(name)` resolves from this map (used for alias chains).
	/// When `None`, `FieldRefSegment::Arg(name)` lowers to `IrExpr::Param(name)`.
	pub params: Option<BTreeMap<Ident, IrExpr>>,
	pub vars: Vec<(Ident, IrExpr)>,
	pub fields: Vec<(Ident, IrExpr)>,
}

impl MirScope {
	pub fn empty() -> Self {
		Self::default()
	}
	pub fn for_self(id: TypeId) -> Self {
		Self {
			self_val: Some((id, IrExpr::SelfVal)),
			..Self::default()
		}
	}
	pub fn with_self(id: TypeId, expr: IrExpr) -> Self {
		Self {
			self_val: Some((id, expr)),
			..Self::default()
		}
	}
	pub fn with_var(&self, name: Ident, expr: IrExpr) -> Self {
		let mut next = self.clone();
		next.vars.push((name, expr));
		next
	}
	pub fn with_vars(&self, extra: impl IntoIterator<Item = (Ident, IrExpr)>) -> Self {
		let mut next = self.clone();
		next.vars.extend(extra);
		next
	}
	pub fn with_fields(&self, fields: Vec<(Ident, IrExpr)>) -> Self {
		let mut next = self.clone();
		next.fields = fields;
		next
	}
}

pub struct LoweringCx<'a> {
	pub id: TypeId,
	pub native: &'a mir::NativeType,
	pub codec: &'static str,
	pub wire: Wire,
	pub elab: &'a Elaborator<'a>,
	pub types: &'a TypeMap,
	pub reg: &'a Registry,
	next_var: Cell<u32>,
}

impl<'a> LoweringCx<'a> {
	pub fn new(
		id: TypeId,
		native: &'a mir::NativeType,
		codec: &'static str,
		wire: Wire,
		elab: &'a Elaborator<'a>,
	) -> Self {
		Self {
			id,
			native,
			codec,
			wire,
			elab,
			types: elab.types,
			reg: elab.reg,
			next_var: Cell::new(0),
		}
	}

	pub fn fresh_var(&self) -> VarId {
		let id = self.next_var.get();
		self.next_var.set(id + 1);
		VarId(id)
	}

	pub fn block(&self) -> BlockBuilder<'_, 'a> {
		BlockBuilder {
			cx: self,
			stmts: Vec::new(),
		}
	}

	pub fn name(&self, id: TypeId) -> String {
		self.elab.name(id)
	}

	pub fn resolve(&self, id: TypeId) -> TypeId {
		self.elab.resolve(id)
	}

	pub fn variant(&self) -> &str {
		self.native
			.specializer
			.as_ref()
			.map_or("default", |(_, v)| v.as_str())
	}

	pub fn specialization_use(&self, name: &str) -> Result<&'a mir::Type> {
		crate::specializer::specialization_use(self.native, name)
			.ok_or_else(|| anyhow!("{} lacks `{name}` specialization", self.name(self.id)))
	}

	pub fn thrown_id(&self, name: &str) -> Result<TypeId> {
		self.native
			.throws
			.iter()
			.find(|(_, id)| self.types[*id].name.item.as_str() == name)
			.map(|(_, id)| *id)
			.ok_or_else(|| {
				anyhow!(
					"{} fails with {name}, which its native does not list in `throws`",
					self.name(self.id)
				)
			})
	}

	pub fn params(&self) -> Vec<(Ident, TypeId)> {
		self.types[self.id].params.clone()
	}

	pub fn ir(&self, encode: Block, decode: Block) -> CodecIr {
		CodecIr {
			wire: self.wire,
			params: self.params(),
			encode,
			decode,
		}
	}

	/// Resolve a type-use through any alias chain, lowering arguments symbolically.
	pub fn resolve_use(
		&self,
		u: &mir::Type,
		scope: &MirScope,
	) -> Result<(TypeId, Option<TypeId>, Vec<(Ident, IrExpr)>)> {
		let nominal = self.types.nominal(u.target);
		let mut args = self.lower_args(&u.args, scope)?;
		let mut target = u.target;
		while let TypeKind::Alias(t) = &self.types[target].kind {
			let alias_scope = MirScope {
				params: Some(args.into_iter().collect()),
				..MirScope::empty()
			};
			args = self.lower_args(&t.args, &alias_scope)?;
			target = t.target;
		}
		Ok((target, nominal, args))
	}

	fn lower_args(
		&self,
		args: &[(Ident, Expr)],
		scope: &MirScope,
	) -> Result<Vec<(Ident, IrExpr)>> {
		args.iter()
			.map(|(n, e)| {
				let v = self
					.lower_mir(e, scope)
					.with_context(|| format!("argument {n:?}"))?;
				Ok((n.clone(), v))
			})
			.collect()
	}

	pub fn encode_use(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		u: &mir::Type,
		val: IrExpr,
		scope: &MirScope,
	) -> Result<()> {
		self.encode_use_with(b, self.codec, u, val, scope)
	}

	pub fn encode_use_with(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		codec: &'static str,
		u: &mir::Type,
		val: IrExpr,
		scope: &MirScope,
	) -> Result<()> {
		let (target, _, args) = self.resolve_use(u, scope)?;
		if self.types.is_void(target) {
			return Ok(());
		}
		b.do_(Op::CallEncode {
			ty: target,
			codec,
			val: IrExpr::Coerce {
				val: Box::new(val),
				ty: u.target,
			},
			args,
		});
		Ok(())
	}

	pub fn decode_use(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		name: impl Into<String>,
		u: &mir::Type,
		scope: &MirScope,
	) -> Result<IrExpr> {
		self.decode_use_with(b, self.codec, name, u, scope)
	}

	pub fn decode_use_with(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		codec: &'static str,
		name: impl Into<String>,
		u: &mir::Type,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let (target, nominal, args) = self.resolve_use(u, scope)?;
		if self.types.is_void(target) {
			return Ok(IrExpr::Construct {
				ty: nominal.unwrap_or(target),
				kind: ConstructKind::Record(vec![]),
			});
		}
		Ok(b.let_(
			name,
			IrType::Pds(nominal.unwrap_or(target)),
			Op::CallDecode {
				ty: target,
				nominal,
				codec,
				args,
			},
		))
	}

	pub fn encode_type(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		ty: TypeId,
		val: IrExpr,
	) -> Result<()> {
		let target = self.resolve(ty);
		if self.types.is_void(target) {
			return Ok(());
		}
		b.do_(Op::CallEncode {
			ty: target,
			codec: self.codec,
			val: IrExpr::Coerce {
				val: Box::new(val),
				ty,
			},
			args: vec![],
		});
		Ok(())
	}

	pub fn decode_type(
		&self,
		b: &mut BlockBuilder<'_, 'a>,
		name: impl Into<String>,
		ty: TypeId,
	) -> Result<IrExpr> {
		let nominal = self.types.nominal(ty);
		let target = self.resolve(ty);
		if self.types.is_void(target) {
			return Ok(IrExpr::Construct {
				ty: nominal.unwrap_or(target),
				kind: ConstructKind::Record(vec![]),
			});
		}
		Ok(b.let_(
			name,
			IrType::Pds(nominal.unwrap_or(target)),
			Op::CallDecode {
				ty: target,
				nominal,
				codec: self.codec,
				args: vec![],
			},
		))
	}

	pub fn lower_field(
		&self,
		holder: TypeId,
		base: IrExpr,
		field: &Ident,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let id = self.resolve(holder);
		let TypeKind::Native(native) = &self.types[id].kind else {
			bail!("{} is not a native", self.name(id));
		};
		match self.reg.struct_lowering_of(native) {
			Some(lowering) => lowering.lower_field(self, base, id, native, field, scope),
			None => Ok(IrExpr::RecordField {
				base: Box::new(base),
				field: field.clone(),
			}),
		}
	}

	pub fn lower_virtual_field(
		&self,
		holder: TypeId,
		base: IrExpr,
		field: &Ident,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let id = self.resolve(holder);
		let TypeKind::Native(native) = &self.types[id].kind else {
			bail!("{} is not a native", self.name(id));
		};
		match self.reg.struct_lowering_of(native) {
			Some(lowering) => lowering.lower_virtual_field(self, base, id, native, field, scope),
			None => bail!("{} has no virtual field {field:?}", self.name(id)),
		}
	}

	pub fn lower_mir(&self, e: &Expr, scope: &MirScope) -> Result<IrExpr> {
		Ok(match e {
			Expr::Const(v) => IrExpr::Const(IrConst::Pds(ConstVal::literal(v.clone()))),
			Expr::Pattern(_) => bail!("{} can't be lowered to codec IR", describe(e)),
			Expr::Op(op, ..) => bail!("`{}` of values that are not constant can't be lowered to codec IR", op.name()),
			Expr::Var(n, _) => scope
				.vars
				.iter()
				.rev()
				.find(|(v, _)| v == n)
				.map(|(_, e)| e.clone())
				.ok_or_else(|| anyhow!("{n:?} is not bound"))?,
			Expr::Field(f) => self.lower_path(f, scope)?,
			Expr::Construct(id, c) => self.lower_construction(*id, c, scope)?,
			Expr::Binary(op, a, b) => self.lower_binary(*op, a, b, scope)?,
			Expr::Compare(op, a, b, ty) => self.lower_compare(*op, a, b, *ty, scope)?,
			Expr::Eq(a, b) => IrExpr::Eq(
				Box::new(self.lower_mir(a, scope)?),
				Box::new(self.lower_mir(b, scope)?),
			),
			Expr::Cast(inner, to) => self.lower_cast(inner, *to, scope)?,
			Expr::Typed(inner, ty) => {
				if inner.is_untyped_literal() {
					let built = self.elab.build(*ty, inner)?;
					return self.lower_mir(&built, scope);
				}
				IrExpr::Coerce {
					val: Box::new(self.lower_mir(inner, scope)?),
					ty: *ty,
				}
			}
			Expr::Match {
				scrutinee, arms, ..
			} => {
				let scrutinee = self.lower_mir(scrutinee, scope)?;
				let arms = arms
					.iter()
					.map(|(pat, rhs)| {
						let mut bound = Vec::new();
						let pat = self.lower_pattern(pat, &mut bound)?;
						let inner_scope = scope.with_vars(bound);
						let rhs = self.lower_mir(rhs, &inner_scope)?;
						Ok((pat, rhs))
					})
					.collect::<Result<Vec<_>>>()?;
				IrExpr::MatchExpr {
					scrutinee: Box::new(scrutinee),
					arms,
				}
			}
			Expr::List(items) => {
				let lowered = items
					.iter()
					.map(|item| self.lower_mir(item, scope))
					.collect::<Result<Vec<_>>>()?;
				IrExpr::PdsList(Box::new(IrExpr::MakeList {
					elem_ty: IrType::Pds(TypeId::default()),
					items: lowered,
				}))
			}
			Expr::Record(_) | Expr::Call(..) => {
				bail!("{} can't be lowered to codec IR", describe(e))
			}
		})
	}

	fn lower_path(&self, f: &mir::Field, scope: &MirScope) -> Result<IrExpr> {
		let mut cur: Option<(TypeId, IrExpr)> = None;
		for item in &f.0 {
			let next_expr = match &item.segment {
				FieldRefSegment::Arg(name) => {
					if item.local.get() {
						scope
							.vars
							.iter()
							.rev()
							.find(|(v, _)| v == name)
							.map(|(_, e)| e.clone())
							.ok_or_else(|| anyhow!("binding {name:?} is not bound"))?
					} else if let Some(params) = &scope.params {
						params
							.get(name)
							.cloned()
							.ok_or_else(|| anyhow!("argument {name:?} is not bound"))?
					} else {
						IrExpr::Param(name.clone())
					}
				}
				FieldRefSegment::Down { to, .. } => {
					match scope
						.fields
						.iter()
						.find(|(n, _)| n == to)
						.filter(|_| cur.is_none())
					{
						Some((_, e)) => e.clone(),
						None => {
							let (holder, base, root) = match &cur {
								Some((ty, e)) => (*ty, e.clone(), false),
								None => scope
									.self_val
									.clone()
									.map(|(ty, e)| (ty, e, true))
									.ok_or_else(|| anyhow!("{f:?} needs a value to read from"))?,
							};
							let sub_scope = if root {
								scope.clone()
							} else {
								MirScope::with_self(holder, base.clone())
							};
							self.lower_field(holder, base, to, &sub_scope)?
						}
					}
				}
				FieldRefSegment::Virtual(name) => {
					let (holder, base, root) = match &cur {
						Some((ty, e)) => (*ty, e.clone(), false),
						None => scope
							.self_val
							.clone()
							.map(|(ty, e)| (ty, e, true))
							.ok_or_else(|| anyhow!("{f:?} needs a value to read from"))?,
					};
					let sub_scope = if root {
						scope.clone()
					} else {
						MirScope::with_self(holder, base.clone())
					};
					self.lower_virtual_field(holder, base, name, &sub_scope)?
				}
			};
			cur = Some((item.to.get(), next_expr));
		}
		cur.map(|(_, e)| e)
			.ok_or_else(|| anyhow!("empty field reference"))
	}

	fn lower_construction(
		&self,
		id: TypeId,
		c: &Construction,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let kind = match c {
			Construction::Literal(v) => {
				return Ok(IrExpr::Const(IrConst::Pds(ConstVal::typed_literal(
					id,
					v.clone(),
				))));
			}
			Construction::Wrap(inner) => ConstructKind::Wrap(Box::new(self.lower_mir(inner, scope)?)),
			Construction::Variant(name, args) => ConstructKind::Variant(
				name.clone(),
				args.iter()
					.map(|a| self.lower_mir(a, scope))
					.collect::<Result<_>>()?,
			),
			Construction::Record(fields) => ConstructKind::Record(
				fields
					.iter()
					.map(|(n, e)| Ok((n.clone(), self.lower_mir(e, scope)?)))
					.collect::<Result<_>>()?,
			),
			Construction::List(items) => ConstructKind::List(
				items
					.iter()
					.map(|e| self.lower_mir(e, scope))
					.collect::<Result<_>>()?,
			),
		};
		Ok(IrExpr::Construct { ty: id, kind })
	}

	fn lower_binary(&self, op: BinOp, a: &Expr, b: &Expr, scope: &MirScope) -> Result<IrExpr> {
		if op.is_comparison() {
			return self.lower_compare(op, a, b, TypeId::default(), scope);
		}
		if op.is_logical() {
			let as_bool = |e: &Expr| -> Result<IrExpr> {
				let ir = self.lower_mir(e, scope)?;
				Ok(match ir {
					IrExpr::IntCmp { .. }
					| IrExpr::FloatCmp { .. }
					| IrExpr::Eq(..)
					| IrExpr::And(..)
					| IrExpr::Or(..)
					| IrExpr::Not(..)
					| IrExpr::Const(IrConst::Bool(_)) => ir,
					_ => IrExpr::AsBool(Box::new(ir)),
				})
			};
			let la = as_bool(a)?;
			let lb = as_bool(b)?;
			return Ok(match op {
				BinOp::And => IrExpr::And(Box::new(la), Box::new(lb)),
				BinOp::Or => IrExpr::Or(Box::new(la), Box::new(lb)),
				_ => unreachable!(),
			});
		}
		let ty = a.ty().or_else(|| b.ty());
		let scalar = ty.and_then(|t| scalar_of(self.types, self.resolve(t)));
		let la = self.lower_mir(a, scope)?;
		let lb = self.lower_mir(b, scope)?;
		if matches!(scalar, Some(Scalar::F32 | Scalar::F64)) {
			let res = IrExpr::FloatBin {
				op,
				lhs: Box::new(IrExpr::AsFloat(Box::new(la))),
				rhs: Box::new(IrExpr::AsFloat(Box::new(lb))),
			};
			return Ok(IrExpr::FloatVal {
				ty: ty.expect("float scalar"),
				val: Box::new(res),
			});
		}
		let int_op = match op {
			BinOp::Add => IntBinOp::Add,
			BinOp::Sub => IntBinOp::Sub,
			BinOp::Mul => IntBinOp::Mul,
			BinOp::Div => IntBinOp::Div,
			BinOp::Rem => IntBinOp::Rem,
			_ => bail!("{} is not arithmetic", op.symbol()),
		};
		let res = IrExpr::IntBin {
			op: int_op,
			lhs: Box::new(IrExpr::AsInt(Box::new(la))),
			rhs: Box::new(IrExpr::AsInt(Box::new(lb))),
		};
		Ok(match (ty, scalar) {
			(Some(ty), Some(s)) => IrExpr::Number {
				ty,
				val: Box::new(IrExpr::WrapScalar {
					val: Box::new(res),
					scalar: s,
				}),
			},
			_ => IrExpr::Construct {
				ty: TypeId::default(),
				kind: ConstructKind::Literal(Box::new(res)),
			},
		})
	}

	fn lower_compare(
		&self,
		op: BinOp,
		a: &Expr,
		b: &Expr,
		ty: TypeId,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let cmp = CmpOp::from_binop(op)
			.ok_or_else(|| anyhow!("{} is not a comparison", op.symbol()))?;
		let operand_ty = a.ty().or_else(|| b.ty());
		let scalar = operand_ty.and_then(|t| scalar_of(self.types, self.resolve(t)));
		let la = self.lower_mir(a, scope)?;
		let lb = self.lower_mir(b, scope)?;
		let cond = if matches!(scalar, Some(Scalar::F32 | Scalar::F64)) {
			IrExpr::FloatCmp {
				op: cmp,
				lhs: Box::new(IrExpr::AsFloat(Box::new(la))),
				rhs: Box::new(IrExpr::AsFloat(Box::new(lb))),
			}
		} else {
			IrExpr::IntCmp {
				op: cmp,
				lhs: Box::new(IrExpr::AsInt(Box::new(la))),
				rhs: Box::new(IrExpr::AsInt(Box::new(lb))),
			}
		};
		Ok(if ty.is_valid() {
			IrExpr::BoolVal {
				ty,
				val: Box::new(cond),
			}
		} else {
			cond
		})
	}

	fn lower_cast(&self, inner: &Expr, to: TypeId, scope: &MirScope) -> Result<IrExpr> {
		if inner.is_untyped_literal() {
			let built = self.elab.build(to, inner)?;
			return self.lower_mir(&built, scope);
		}
		let lowered = self.lower_mir(inner, scope)?;
		let Some(from_ty) = inner.ty() else {
			return Ok(IrExpr::Coerce {
				val: Box::new(lowered),
				ty: to,
			});
		};
		let (from_r, to_r) = (self.resolve(from_ty), self.resolve(to));
		let coerce = |val: IrExpr, ty| IrExpr::Coerce {
			val: Box::new(val),
			ty,
		};
		let lowered = match self.types.nominal(from_ty) {
			Some(_) => coerce(lowered, from_r),
			None => lowered,
		};
		if let Some(nominal) = self.types.nominal(to) {
			let plain = self.convert(lowered, from_r, to_r)?;
			return Ok(coerce(plain, nominal));
		}
		self.convert(lowered, from_r, to)
	}

	fn convert(&self, lowered: IrExpr, from_r: TypeId, to: TypeId) -> Result<IrExpr> {
		let to_r = self.resolve(to);
		if from_r == to_r {
			return Ok(lowered);
		}
		let number = |id| scalar_of(self.types, id).filter(|s| s.is_number());
		if let (Some(fs), Some(ts)) = (number(from_r), number(to_r)) {
			if matches!(ts, Scalar::F32 | Scalar::F64) {
				let flt = if matches!(fs, Scalar::F32 | Scalar::F64) {
					IrExpr::AsFloat(Box::new(lowered))
				} else {
					IrExpr::IntToFloat(Box::new(IrExpr::AsInt(Box::new(lowered))))
				};
				return Ok(IrExpr::FloatVal {
					ty: to,
					val: Box::new(flt),
				});
			}
			let int = if matches!(fs, Scalar::F32 | Scalar::F64) {
				IrExpr::FloatToInt(Box::new(IrExpr::AsFloat(Box::new(lowered))))
			} else {
				IrExpr::AsInt(Box::new(lowered))
			};
			return Ok(IrExpr::Number {
				ty: to,
				val: Box::new(IrExpr::WrapScalar {
					val: Box::new(int),
					scalar: ts,
				}),
			});
		}
		if let TypeKind::Native(outer) = &self.types[to_r].kind
			&& let Some(inner) = wrapped(self.reg, outer)
		{
			let inner = self.convert(lowered, from_r, inner)?;
			return Ok(IrExpr::Construct {
				ty: to,
				kind: ConstructKind::Wrap(Box::new(inner)),
			});
		}
		let TypeKind::Native(native) = &self.types[from_r].kind else {
			bail!("{} can't be cast to {}", self.name(from_r), self.name(to));
		};
		match self.reg.struct_lowering_of(native) {
			Some(lowering) => lowering.lower_cast(self, lowered, from_r, native, to),
			None => bail!("{} can't be cast to {}", self.name(from_r), self.name(to)),
		}
	}

	pub fn lower_pattern(
		&self,
		pat: &mir::Pattern,
		bound: &mut Vec<(Ident, IrExpr)>,
	) -> Result<IrPattern> {
		Ok(match pat {
			mir::Pattern::Wildcard => IrPattern::Wildcard,
			mir::Pattern::Bind(name, ty) => {
				let v = self.fresh_var();
				bound.push((name.clone(), IrExpr::Var(v)));
				IrPattern::Bind(v, IrType::Pds(*ty))
			}
			mir::Pattern::At(name, ty, inner) => {
				let v = self.fresh_var();
				bound.push((name.clone(), IrExpr::Var(v)));
				let inner = self.lower_pattern(inner, bound)?;
				IrPattern::At(v, IrType::Pds(*ty), Box::new(inner))
			}
			mir::Pattern::Const(val) => IrPattern::Const(IrConst::Pds(ConstVal::literal(val.clone()))),
			mir::Pattern::Lit(e) => {
				IrPattern::Lit(Box::new(IrExpr::Const(IrConst::Pds(ConstVal::from_expr(e)?))))
			}
			mir::Pattern::Variant {
				variant, payload, ..
			} => {
				let payloads = match payload {
					Some(sub) => vec![self.lower_pattern(sub, bound)?],
					None => vec![],
				};
				IrPattern::Variant {
					name: variant.clone(),
					payloads,
				}
			}
			mir::Pattern::Record { fields, .. } | mir::Pattern::RawRecord { fields, .. } => {
				let fields = fields
					.iter()
					.map(|(n, sub)| Ok((n.clone(), self.lower_pattern(sub, bound)?)))
					.collect::<Result<Vec<_>>>()?;
				IrPattern::Record { fields }
			}
		})
	}
}

pub struct BlockBuilder<'b, 'a> {
	cx: &'b LoweringCx<'a>,
	stmts: Vec<Stmt>,
}

impl<'b, 'a> BlockBuilder<'b, 'a> {
	pub fn cx(&self) -> &'b LoweringCx<'a> {
		self.cx
	}

	pub fn sub(&self) -> BlockBuilder<'b, 'a> {
		BlockBuilder {
			cx: self.cx,
			stmts: Vec::new(),
		}
	}

	pub fn let_var(&mut self, name: impl Into<String>, ty: IrType, op: Op) -> VarId {
		let var = self.cx.fresh_var();
		self.stmts.push(Stmt::Let {
			var,
			name: name.into(),
			ty,
			op,
		});
		var
	}

	pub fn let_(&mut self, name: impl Into<String>, ty: IrType, op: Op) -> IrExpr {
		IrExpr::Var(self.let_var(name, ty, op))
	}

	pub fn let_val(&mut self, name: impl Into<String>, ty: IrType, expr: IrExpr) -> IrExpr {
		self.let_(name, ty, Op::Eval(expr))
	}

	pub fn let_mut(&mut self, name: impl Into<String>, ty: IrType, init: IrExpr) -> VarId {
		let var = self.cx.fresh_var();
		self.stmts.push(Stmt::LetMut {
			var,
			name: name.into(),
			ty,
			init,
		});
		var
	}

	pub fn assign(&mut self, var: VarId, val: IrExpr) {
		self.stmts.push(Stmt::Assign { var, val });
	}

	pub fn do_(&mut self, op: Op) {
		self.stmts.push(Stmt::Do(op));
	}

	pub fn guard(&mut self, cond: IrExpr, err: CodecError) {
		self.do_(Op::Guard { cond, err });
	}

	pub fn fail(&mut self, err: CodecError) {
		self.do_(Op::Fail(err));
	}

	pub fn break_(&mut self, val: IrExpr) {
		self.stmts.push(Stmt::Break(val));
	}

	pub fn continue_(&mut self) {
		self.stmts.push(Stmt::Continue);
	}

	pub fn if_unit(
		&mut self,
		cond: IrExpr,
		then_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>) -> Result<()>,
		else_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>) -> Result<()>,
	) -> Result<()> {
		let mut tb = self.sub();
		then_fn(&mut tb)?;
		let mut eb = self.sub();
		else_fn(&mut eb)?;
		self.do_(Op::If {
			cond,
			then_blk: tb.finish_unit(),
			else_blk: eb.finish_unit(),
		});
		Ok(())
	}

	pub fn if_then(
		&mut self,
		cond: IrExpr,
		then_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>) -> Result<()>,
	) -> Result<()> {
		self.if_unit(cond, then_fn, |_| Ok(()))
	}

	pub fn for_each(
		&mut self,
		list: IrExpr,
		item_name: impl Into<String>,
		item_ty: IrType,
		body_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>, IrExpr, IrExpr) -> Result<()>,
	) -> Result<()> {
		let item = self.cx.fresh_var();
		let index = self.cx.fresh_var();
		let mut body = self.sub();
		body_fn(&mut body, IrExpr::Var(item), IrExpr::Var(index))?;
		self.do_(Op::ForEach {
			list,
			item,
			item_name: item_name.into(),
			item_ty,
			index,
			body: body.finish_unit(),
		});
		Ok(())
	}

	pub fn repeat(
		&mut self,
		count: IrExpr,
		body_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>, IrExpr) -> Result<()>,
	) -> Result<()> {
		let index = self.cx.fresh_var();
		let mut body = self.sub();
		body_fn(&mut body, IrExpr::Var(index))?;
		self.do_(Op::Repeat {
			count,
			index,
			body: body.finish_unit(),
		});
		Ok(())
	}

	pub fn while_(
		&mut self,
		cond: IrExpr,
		body_fn: impl FnOnce(&mut BlockBuilder<'b, 'a>) -> Result<()>,
	) -> Result<()> {
		let mut body = self.sub();
		body_fn(&mut body)?;
		self.do_(Op::While {
			cond,
			body: body.finish_unit(),
		});
		Ok(())
	}

	pub fn finish(self, ret: IrExpr) -> Block {
		Block {
			stmts: self.stmts,
			ret,
		}
	}

	pub fn finish_unit(self) -> Block {
		Block {
			stmts: self.stmts,
			ret: IrExpr::Const(IrConst::Unit),
		}
	}
}

// Concise expression helper constructors
pub fn int(n: i128) -> IrExpr {
	IrExpr::Const(IrConst::Int(n))
}
pub fn bool_(b: bool) -> IrExpr {
	IrExpr::Const(IrConst::Bool(b))
}
pub fn unit() -> IrExpr {
	IrExpr::Const(IrConst::Unit)
}
pub fn int_bin(op: IntBinOp, lhs: IrExpr, rhs: IrExpr) -> IrExpr {
	IrExpr::IntBin {
		op,
		lhs: Box::new(lhs),
		rhs: Box::new(rhs),
	}
}
pub fn int_cmp(op: CmpOp, lhs: IrExpr, rhs: IrExpr) -> IrExpr {
	IrExpr::IntCmp {
		op,
		lhs: Box::new(lhs),
		rhs: Box::new(rhs),
	}
}
pub fn and(a: IrExpr, b: IrExpr) -> IrExpr {
	IrExpr::And(Box::new(a), Box::new(b))
}
pub fn or(a: IrExpr, b: IrExpr) -> IrExpr {
	IrExpr::Or(Box::new(a), Box::new(b))
}
pub fn not(a: IrExpr) -> IrExpr {
	IrExpr::Not(Box::new(a))
}
pub fn eq(a: IrExpr, b: IrExpr) -> IrExpr {
	IrExpr::Eq(Box::new(a), Box::new(b))
}

/// Range `(lo, hi)` for a `bits`-wide signed or unsigned integer.
pub fn int_range(bits: u32, is_signed: bool) -> (i128, i128) {
	if is_signed {
		(-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
	} else {
		(0, (1i128 << bits) - 1)
	}
}

/// Range check `lo <= val && val <= hi`.
pub fn in_range(val: IrExpr, lo: i128, hi: i128) -> IrExpr {
	and(
		int_cmp(CmpOp::Ge, val.clone(), int(lo)),
		int_cmp(CmpOp::Le, val, int(hi)),
	)
}

/// Check if a `Scalar` integer fits in `bits` bits (always true when `bits == width(s)`).
pub fn scalar_fits(scalar: Scalar, bits: u32) -> bool {
	match scalar {
		Scalar::Bool => true,
		s => width(s) == Some(bits),
	}
}

/// Helper: check `int_of` on a constant MIR expression.
pub fn const_int(e: &Expr) -> Option<i128> {
	int_of(e)
}

pub fn is_signed(s: Scalar) -> bool {
	signed(s)
}
