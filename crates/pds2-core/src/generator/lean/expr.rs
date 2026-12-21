use std::collections::BTreeMap;

use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::{CmpOp, ConstructKind, IntBinOp, IrConst, IrExpr, IrPattern, IrType, VarId};
use crate::generator::common::scalar_of;
use crate::hir::TypeId;
use crate::mir::{self, ConstKind, ConstVal, TypeKind, TypeMap, Value};
use crate::specializer::Scalar;
use crate::specializer::expr::Elaborator;
use crate::specializer::model::{Tokens, ident, text};

/// Shared Lean 4 type/value/pattern/expression emission environment used by both
/// wire codec generation ([`super::codec`]) and proof generation ([`super::proofs`]).
#[derive(Clone, Copy)]
pub struct LeanEnv<'a> {
	pub types: &'a TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a BTreeMap<TypeId, String>,
}

/// Variable substitution table for pure proof expressions.
#[derive(Default)]
pub struct Subst {
	pub vars: BTreeMap<VarId, Tokens>,
}

/// Pattern emission mode (wire codecs vs pure proof predicates).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PatternMode {
	/// Wire codec `match` patterns (always bind variables, parenthesize compound payloads).
	Codec,
	/// Pure proof patterns (`binds = true` keeps bindings; `binds = false` replaces with `_`).
	Proof { binds: bool },
}

impl<'a> LeanEnv<'a> {
	pub fn ty_name(&self, id: TypeId) -> Result<Tokens> {
		let s = self
			.names
			.get(&id)
			.cloned()
			.or_else(|| self.names.get(&self.elab.resolve(id)).cloned())
			.ok_or_else(|| anyhow!("no Lean name for {}", self.types[id].name.readable_name()))?;
		Ok(text(s))
	}

	pub fn var_name(v: VarId) -> String {
		format!("v{}", v.0)
	}

	pub fn var_tok(v: VarId) -> Tokens {
		text(Self::var_name(v))
	}

	pub fn is_option_type(&self, id: TypeId) -> bool {
		let id = self.elab.resolve(id);
		matches!(
			&self.types[id].kind,
			TypeKind::Native(n)
				if matches!(
					n.specializer.as_ref().map(|(s, _)| s.as_str()),
					Some("option" | "optional")
				)
		)
	}

	pub fn is_empty_type(&self, id: TypeId) -> bool {
		let id = self.elab.resolve(id);
		self.types.is_void(id)
			|| matches!(
				&self.types[id].kind,
				TypeKind::Native(n)
					if matches!(
						n.specializer.as_ref().map(|(s, _)| s.as_str()),
						Some("spare" | "fixed")
					)
			)
	}

	pub fn is_protobuf_message(&self, id: TypeId) -> Option<&'a mir::NativeType> {
		let id = self.elab.resolve(id);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return None;
		};
		let is_pb = n.library.as_ref().map(|l| l.as_str()) == Some("protobuf")
			&& n.specializer.as_ref().map(|(s, _)| s.as_str()) == Some("message");
		is_pb.then_some(n)
	}

	pub fn proto_field_kind(native: &mir::NativeType, field: &Ident) -> Option<&'static str> {
		for item in &native.body {
			if item.name.as_ref() == Some(field) {
				return Some(match item.kind.as_str() {
					"field" => "required",
					"repeated" => "repeated",
					_ => "optional",
				});
			}
		}
		None
	}

	pub fn is_union_variant_void(&self, ty: TypeId, variant: &Ident) -> bool {
		let id = self.elab.resolve(ty);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return false;
		};
		if let Some((_, fty)) = n.fields.iter().find(|(f, _)| f == variant) {
			return self.types.is_void(fty.target);
		}
		// Protobuf enum known variants have no payload.
		n.library.as_ref().map(|l| l.as_str()) == Some("protobuf")
			&& n.specializer.as_ref().map(|(s, _)| s.as_str()) == Some("enum")
	}

	pub fn is_union_default_variant(&self, ty: TypeId, variant: &Ident) -> bool {
		let id = self.elab.resolve(ty);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return false;
		};
		n.body
			.iter()
			.zip(n.fields.iter())
			.any(|(item, (f, _))| item.kind.as_str() == "default" && f == variant)
	}

	pub fn ir_type(&self, ty: &IrType) -> Result<Tokens> {
		Ok(match ty {
			IrType::Unit => quote!(Unit),
			IrType::Bool => quote!(Bool),
			IrType::Int(_) => quote!(Int),
			IrType::Float(_) => quote!(Float),
			IrType::Bytes => quote!(List UInt8),
			IrType::Bits => quote!(List Bool),
			IrType::String => quote!(String),
			IrType::Pds(id) => {
				if !id.is_valid() || self.is_empty_type(*id) {
					quote!(Unit)
				} else {
					self.ty_name(*id)?
				}
			}
			IrType::List(inner) => quote!(List ($(self.ir_type(inner)?))),
			IrType::Option(inner) => quote!(Option ($(self.ir_type(inner)?))),
			IrType::Tuple(elems) => {
				if elems.is_empty() {
					quote!(Unit)
				} else {
					let parts: Vec<Tokens> = elems
						.iter()
						.map(|e| self.ir_type(e))
						.collect::<Result<_>>()?;
					quote!(($(for p in parts join($[' ']$("×")$[' ']) => $p)))
				}
			}
		})
	}

	pub fn pds_value(v: &Value) -> Result<Tokens> {
		Ok(match v {
			Value::Unsigned(n) => text(n.to_string()),
			Value::Signed(n) if *n >= 0 => text(n.to_string()),
			Value::Signed(n) => quote!(($(n.to_string()))),
			Value::Float(f) => text(format!("{f:?}")),
			Value::Bool(b) => text(b.to_string()),
			Value::String(s) => text(format!("{s:?}")),
			Value::Bytes(bs) => quote!([$(for b in bs join(, ) => $(b.to_string()))]),
			Value::UnionDescriminator(name) => quote!(.$(ident(name.as_str()))),
			other => bail!("{other:?} is not modelled"),
		})
	}

	pub fn pds_const(&self, val: &ConstVal) -> Result<Tokens> {
		Ok(match &val.kind {
			ConstKind::Literal(v) => Self::pds_value(v)?,
			ConstKind::Wrap(inner) => {
				let v = self.pds_const(inner)?;
				if val.ty.is_some_and(|ty| self.is_option_type(ty)) {
					quote!((Option.some ($v)))
				} else {
					v
				}
			}
			ConstKind::Variant(name, payloads) => {
				let ty = val.ty.ok_or_else(|| anyhow!("untyped variant {name:?}"))?;
				let ty_name = self.ty_name(ty)?;
				if self.is_option_type(ty) && name.as_str() == "none" {
					return Ok(quote!(Option.none));
				}
				let vname = ident(name.as_str());
				if payloads.is_empty() {
					quote!(($ty_name.$vname))
				} else {
					let parts: Vec<Tokens> = payloads
						.iter()
						.map(|e| self.pds_const(e))
						.collect::<Result<_>>()?;
					quote!(($ty_name.$vname $(for p in parts join($[' ']) => $p)))
				}
			}
			ConstKind::Record(fields) => {
				if fields.is_empty() && val.ty.is_none_or(|ty| self.is_empty_type(ty)) {
					return Ok(quote!(()));
				}
				let ty = val.ty.ok_or_else(|| anyhow!("untyped record constant"))?;
				let ty_name = self.ty_name(ty)?;
				let parts: Vec<Tokens> = fields
					.iter()
					.map(|(n, e)| {
						let fname = ident(n.as_str());
						let val = self.pds_const(e)?;
						Ok(quote!($fname := $val))
					})
					.collect::<Result<_>>()?;
				quote!(({ $(for p in parts join(, ) => $p) } : $ty_name))
			}
			ConstKind::List(items) => {
				let parts: Vec<Tokens> = items
					.iter()
					.map(|e| self.pds_const(e))
					.collect::<Result<_>>()?;
				quote!([$(for p in parts join(, ) => $p)])
			}
		})
	}

	pub fn emit_const(&self, c: &IrConst) -> Result<Tokens> {
		Ok(match c {
			IrConst::Unit => quote!(()),
			IrConst::Bool(b) => text(b.to_string()),
			IrConst::Int(n) => quote!(($(n.to_string()) : Int)),
			IrConst::Float(f) => quote!(($(format!("{f:?}")) : Float)),
			IrConst::Bytes(bs) => {
				quote!(([$(for b in bs join(, ) => $(b.to_string()))] : List UInt8))
			}
			IrConst::Bits(bv) => {
				quote!(([$(for b in bv.iter() join(, ) => $(b.to_string()))] : List Bool))
			}
			IrConst::String(s) => text(format!("{s:?}")),
			IrConst::Discriminant(id) => quote!(.$(ident(id.as_str()))),
			IrConst::Pds(e) => self.pds_const(e)?,
			IrConst::EmptyList(ty) => quote!(($("[]") : List ($(self.ir_type(ty)?)))),
			IrConst::None(ty) => quote!((Option.none : Option ($(self.ir_type(ty)?)))),
		})
	}

	pub fn emit_pattern(
		&self,
		pat: &IrPattern,
		mode: PatternMode,
		scrutinee_ty: Option<TypeId>,
	) -> Result<Tokens> {
		let binds = match mode {
			PatternMode::Codec => true,
			PatternMode::Proof { binds } => binds,
		};
		Ok(match pat {
			IrPattern::Wildcard => quote!(_),
			IrPattern::Bind(_, _) if !binds => quote!(_),
			IrPattern::Bind(v, _) => Self::var_tok(*v),
			IrPattern::At(v, _, inner) => {
				if !binds {
					self.emit_pattern(inner, mode, scrutinee_ty)?
				} else {
					let var = Self::var_tok(*v);
					let sub = self.emit_pattern(inner, mode, scrutinee_ty)?;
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
				IrConst::Pds(e) => self.pds_const(e)?,
				other if mode == PatternMode::Codec => self.emit_const(other)?,
				other => bail!("unsupported pattern constant {other:?}"),
			},
			IrPattern::Lit(_) => match mode {
				PatternMode::Codec => bail!("non-literal IrPattern::Lit must be lowered as if-chain"),
				PatternMode::Proof { .. } => bail!("pattern {pat:?} is not modelled"),
			},
			IrPattern::Wrap(inner) => {
				if mode == PatternMode::Codec && scrutinee_ty.is_some_and(|t| self.is_option_type(t)) {
					quote!(Option.some ($(self.emit_pattern(inner, mode, None)?)))
				} else {
					self.emit_pattern(inner, mode, if mode == PatternMode::Codec { None } else { scrutinee_ty })?
				}
			}
			IrPattern::Some(inner) if mode == PatternMode::Codec => {
				quote!(Option.some ($(self.emit_pattern(inner, mode, None)?)))
			}
			IrPattern::None if mode == PatternMode::Codec => quote!(Option.none),
			IrPattern::Variant { name, payloads } => {
				if mode == PatternMode::Codec
					&& scrutinee_ty.is_some_and(|t| self.is_option_type(t))
					&& name.as_str() == "none"
				{
					return Ok(quote!(Option.none));
				}
				let head = ident(name.as_str());
				if payloads.is_empty() {
					match mode {
						PatternMode::Codec => match scrutinee_ty {
							Some(t) if self.is_union_default_variant(t, name) => {
								if self.is_union_variant_void(t, name) {
									quote!(.$head _)
								} else {
									quote!(.$head _ _)
								}
							}
							Some(t) if !self.is_union_variant_void(t, name) => quote!(.$head _),
							_ => quote!(.$head),
						},
						PatternMode::Proof { .. } => {
							let needs_wild = scrutinee_ty.is_some_and(|t| {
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
						}
					}
				} else {
					let mut parts = Vec::with_capacity(payloads.len());
					for p in payloads {
						let tok = self.emit_pattern(p, mode, None)?;
						if mode == PatternMode::Codec && pattern_needs_parens(p) {
							parts.push(quote!(($tok)));
						} else {
							parts.push(tok);
						}
					}
					quote!(.$head $(for p in parts join($[' ']) => $p))
				}
			}
			IrPattern::Record { fields } => {
				let parts: Vec<Tokens> = fields
					.iter()
					.map(|(n, p)| {
						let fname = ident(n.as_str());
						let pat = self.emit_pattern(p, mode, None)?;
						Ok(quote!($fname := $pat))
					})
					.collect::<Result<_>>()?;
				quote!({ $(for p in parts join(, ) => $p), .. })
			}
			other => bail!("pattern {other:?} is not modelled"),
		})
	}

	/// Emit a pure expression for Lean proof obligations (`selection` / `totality`).
	pub fn emit_pure_expr(&self, expr: &IrExpr, subst: &Subst) -> Result<Tokens> {
		Ok(match expr {
			IrExpr::Var(v) => match subst.vars.get(v) {
				Some(s) => s.clone(),
				None => Self::var_tok(*v),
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
				IrConst::Pds(e) => self.pds_const(e)?,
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
					if self.is_option_type(*ty) {
						quote!((Option.some $v))
					} else {
						v
					}
				}
				ConstructKind::Variant(name, payloads) => {
					let ty_name = self.ty_name(*ty)?;
					if self.is_option_type(*ty) && name.as_str() == "none" {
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
					if fields.is_empty() && self.is_empty_type(*ty) {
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
					let p = self.emit_pattern(pat, PatternMode::Proof { binds: true }, None)?;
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

	/// Emit a pure expression inside a Lean wire codec (`encode` / `decode`).
	pub fn emit_codec_expr(&self, expr: &IrExpr, cur_ty: TypeId) -> Result<Tokens> {
		Ok(match expr {
			IrExpr::Var(v) => Self::var_tok(*v),
			IrExpr::SelfVal => quote!(self),
			IrExpr::Param(p) => text(ident(p.as_str())),
			IrExpr::Const(c) => self.emit_const(c)?,

			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind, cur_ty)?,
			IrExpr::RecordField { base, field } => {
				let b = self.emit_codec_expr(base, cur_ty)?;
				let f = ident(field.as_str());
				quote!(($b).$f)
			}
			IrExpr::OptRecordField { base, field } => {
				let b = self.emit_codec_expr(base, cur_ty)?;
				let f = ident(field.as_str());
				if let Some(native) = self.is_protobuf_message(cur_ty) {
					match Self::proto_field_kind(native, field) {
						Some("required") => quote!((Option.some ($b).$f)),
						Some("repeated") => {
							quote!((if ($(&b)).$(&f).isEmpty then Option.none else Option.some ($b).$f))
						}
						_ => quote!(($b).$f),
					}
				} else {
					quote!(($b).$f)
				}
			}
			IrExpr::Unwrap(inner) => self.emit_codec_expr(inner, cur_ty)?,

			IrExpr::AsInt(inner) => {
				quote!((Codec.ToInt.toIntVal ($(self.emit_codec_expr(inner, cur_ty)?))))
			}
			IrExpr::AsFloat(inner) => {
				quote!((Codec.ToFloat.toFloatVal ($(self.emit_codec_expr(inner, cur_ty)?))))
			}
			IrExpr::AsBool(inner) => {
				quote!((Codec.ToInt.toIntVal ($(self.emit_codec_expr(inner, cur_ty)?)) != 0))
			}
			IrExpr::AsBytes(inner) => self.emit_codec_expr(inner, cur_ty)?,
			IrExpr::AsString(inner) => self.emit_codec_expr(inner, cur_ty)?,
			IrExpr::AsList(inner) => self.emit_codec_expr(inner, cur_ty)?,
			IrExpr::Number { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((Codec.FromInt.fromIntVal ($v) : $ty_name))
			}
			IrExpr::FloatVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((Codec.FromFloat.fromFloatVal ($v) : $ty_name))
			}
			IrExpr::BoolVal { ty, val }
			| IrExpr::BytesVal { ty, val }
			| IrExpr::StringVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((($v) : $ty_name))
			}
			IrExpr::Coerce { val, ty } => {
				let target = self.elab.resolve(*ty);
				let ty_name = self.ty_name(*ty)?;
				if scalar_of(self.types, target).is_some_and(|s| s.is_number() || s == Scalar::Bool) {
					let v = self.emit_codec_expr(val, cur_ty)?;
					quote!((Codec.FromInt.fromIntVal (Codec.ToInt.toIntVal ($v)) : $ty_name))
				} else {
					self.emit_codec_expr(val, cur_ty)?
				}
			}

			IrExpr::IntBin { op, lhs, rhs } => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				match op {
					IntBinOp::Add => quote!(($a + $b)),
					IntBinOp::Sub => quote!(($a - $b)),
					IntBinOp::Mul => quote!(($a * $b)),
					IntBinOp::Div => quote!(($a / $b)),
					IntBinOp::Rem => quote!((Int.emod $a $b)),
					IntBinOp::BitAnd => quote!((Codec.intBitAnd $a $b)),
					IntBinOp::BitOr => quote!((Codec.intBitOr $a $b)),
					IntBinOp::BitXor => quote!((Codec.intBitXor $a $b)),
					IntBinOp::Shl => quote!((Codec.intShl $a $b)),
					IntBinOp::Shr => quote!((Codec.intShr $a $b)),
					IntBinOp::NextMultipleOf => quote!((Codec.intNextMultipleOf $a $b)),
					IntBinOp::DivCeil => quote!((Codec.intDivCeil $a $b)),
				}
			}
			IrExpr::IntNeg(e) => quote!((-($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::MaskBits { val, bits } => {
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((Codec.maskBits ($v) $(bits.to_string())))
			}
			IrExpr::SignExtend { val, bits } => {
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((Codec.signExtend ($v) $(bits.to_string())))
			}
			IrExpr::WrapScalar { val, scalar } => {
				let v = self.emit_codec_expr(val, cur_ty)?;
				match crate::specializer::eval::width(*scalar) {
					Some(bits) if crate::specializer::eval::signed(*scalar) => {
						quote!((Codec.signExtend ($v) $(bits.to_string())))
					}
					Some(bits) => quote!((Codec.maskBits ($v) $(bits.to_string()))),
					None => v,
				}
			}
			IrExpr::FloatToInt(e) => quote!((Codec.floatToInt ($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::IntToFloat(e) => quote!((Float.ofInt ($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				let sym = match op {
					crate::ast::BinOp::Add => "+",
					crate::ast::BinOp::Sub => "-",
					crate::ast::BinOp::Mul => "*",
					crate::ast::BinOp::Div => "/",
					other => bail!("unsupported float binop {other:?}"),
				};
				quote!(($a $sym $b))
			}

			IrExpr::IntCmp { op, lhs, rhs } => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				match op {
					CmpOp::Eq => quote!(($a == $b)),
					CmpOp::Ne => quote!(($a != $b)),
					CmpOp::Lt => quote!((decide ($a < $b))),
					CmpOp::Le => quote!((decide ($a $("≤") $b))),
					CmpOp::Gt => quote!((decide ($a > $b))),
					CmpOp::Ge => quote!((decide ($a $("≥") $b))),
				}
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				let sym = match op {
					CmpOp::Eq => "==",
					CmpOp::Ne => "!=",
					CmpOp::Lt => "<",
					CmpOp::Le => "<=",
					CmpOp::Gt => ">",
					CmpOp::Ge => ">=",
				};
				quote!(($a $sym $b))
			}
			IrExpr::Eq(lhs, rhs) => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				quote!((($a) == ($b)))
			}
			IrExpr::And(lhs, rhs) => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				quote!((($a) && ($b)))
			}
			IrExpr::Or(lhs, rhs) => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				quote!((($a) || ($b)))
			}
			IrExpr::Not(e) => quote!((!($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				let c = self.emit_codec_expr(cond, cur_ty)?;
				let t = self.emit_codec_expr(then_val, cur_ty)?;
				let e = self.emit_codec_expr(else_val, cur_ty)?;
				quote!((if ($c) then ($t) else ($e)))
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let scr = self.emit_codec_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee.as_ref(), IrExpr::SelfVal).then_some(cur_ty);
				if arms.iter().any(|(p, _)| matches!(p, IrPattern::Lit(_))) {
					let mut acc = quote!(default);
					for (pat, rhs) in arms.iter().rev() {
						let r = self.emit_codec_expr(rhs, cur_ty)?;
						acc = match pat {
							IrPattern::Wildcard => r,
							IrPattern::Lit(e) => {
								let e_tok = self.emit_codec_expr(e, cur_ty)?;
								quote!((if ($(&scr)) == ($e_tok) then ($r) else ($acc)))
							}
							IrPattern::Const(c) => {
								let c_tok = self.emit_const(c)?;
								quote!((if ($(&scr)) == ($c_tok) then ($r) else ($acc)))
							}
							p => {
								let p_tok = self.emit_pattern(p, PatternMode::Codec, scr_ty)?;
								quote!((match ($(&scr)) with | $p_tok => ($r) | _ => ($acc)))
							}
						};
					}
					acc
				} else {
					let mut parts = Vec::with_capacity(arms.len());
					for (pat, rhs) in arms {
						let p_tok = self.emit_pattern(pat, PatternMode::Codec, scr_ty)?;
						let r_tok = self.emit_codec_expr(rhs, cur_ty)?;
						parts.push(quote!(| $p_tok => ($r_tok)));
					}
					quote!((match ($scr) with $(for p in parts join($[' ']) => $p)))
				}
			}
			IrExpr::LetExpr { var, val, body, .. } => {
				let v = Self::var_tok(*var);
				let val_tok = self.emit_codec_expr(val, cur_ty)?;
				let body_tok = self.emit_codec_expr(body, cur_ty)?;
				quote!((let $v := ($val_tok); ($body_tok)))
			}

			IrExpr::Len(e) => quote!((Int.ofNat ($(self.emit_codec_expr(e, cur_ty)?)).length)),
			IrExpr::Index { target, index } => {
				let t = self.emit_codec_expr(target, cur_ty)?;
				let i = self.emit_codec_expr(index, cur_ty)?;
				quote!((Codec.ToInt.toIntVal (($t).getD ($i).toNat 0)))
			}
			IrExpr::Slice { target, start, end } => {
				let t = self.emit_codec_expr(target, cur_ty)?;
				let s = self.emit_codec_expr(start, cur_ty)?;
				let e = self.emit_codec_expr(end, cur_ty)?;
				quote!((Codec.sliceList ($t) ($s) ($e)))
			}
			IrExpr::Concat(a, b) => {
				let a = self.emit_codec_expr(a, cur_ty)?;
				let b = self.emit_codec_expr(b, cur_ty)?;
				quote!((($a) ++ ($b)))
			}
			IrExpr::StartsWith { bytes, prefix } => {
				let b = self.emit_codec_expr(bytes, cur_ty)?;
				let p = self.emit_codec_expr(prefix, cur_ty)?;
				quote!((Codec.startsWith ($b) ($p)))
			}
			IrExpr::AnyNonZero(bytes) => {
				quote!((Codec.anyNonZero ($(self.emit_codec_expr(bytes, cur_ty)?))))
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				let b = self.emit_codec_expr(bytes, cur_ty)?;
				quote!((Codec.anyMaskedNonZero ($b) $(mask.to_string())))
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let b = self.emit_codec_expr(bytes, cur_ty)?;
				let i = self.emit_codec_expr(index, cur_ty)?;
				let v = self.emit_codec_expr(val, cur_ty)?;
				quote!((Codec.withByteAt ($b) ($i) ($v)))
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let a = self.emit_codec_expr(lhs, cur_ty)?;
				let b = self.emit_codec_expr(rhs, cur_ty)?;
				match op {
					CmpOp::Eq => quote!((Codec.bytesOrd ($a) ($b) == .eq)),
					CmpOp::Ne => quote!((Codec.bytesOrd ($a) ($b) != .eq)),
					CmpOp::Lt => quote!((Codec.bytesOrd ($a) ($b) == .lt)),
					CmpOp::Le => quote!((Codec.bytesOrd ($a) ($b) != .gt)),
					CmpOp::Gt => quote!((Codec.bytesOrd ($a) ($b) == .gt)),
					CmpOp::Ge => quote!((Codec.bytesOrd ($a) ($b) != .lt)),
				}
			}
			IrExpr::ZeroBytes(len) => {
				let l = self.emit_codec_expr(len, cur_ty)?;
				quote!((List.replicate ($l).toNat (0 : UInt8)))
			}
			IrExpr::MakeList { items, .. } => {
				let parts: Vec<Tokens> = items
					.iter()
					.map(|e| self.emit_codec_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				quote!([$(for p in parts join(, ) => $p)])
			}
			IrExpr::ListPush { list, item } => {
				let l = self.emit_codec_expr(list, cur_ty)?;
				let i = self.emit_codec_expr(item, cur_ty)?;
				quote!((($l) ++ [$i]))
			}
			IrExpr::ListContains { list, item } => {
				let l = self.emit_codec_expr(list, cur_ty)?;
				let i = self.emit_codec_expr(item, cur_ty)?;
				quote!((($l).contains ($i)))
			}
			IrExpr::Tuple(items) => {
				let parts: Vec<Tokens> = items
					.iter()
					.map(|e| self.emit_codec_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				quote!(($(for p in parts join(, ) => $p)))
			}
			IrExpr::TupleGet { tuple, index } => {
				let t = self.emit_codec_expr(tuple, cur_ty)?;
				let mut out = quote!(($t));
				if *index == 0 {
					quote_in!(out => .1);
				} else if *index == 1 {
					quote_in!(out => .2);
				} else {
					for _ in 0..*index {
						quote_in!(out => .2);
					}
				}
				out
			}
			IrExpr::Some(e) => quote!((Option.some ($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::IsSome(e) => quote!((($(self.emit_codec_expr(e, cur_ty)?)).isSome)),
			IrExpr::UnwrapOr { opt, default } => {
				let o = self.emit_codec_expr(opt, cur_ty)?;
				let d = self.emit_codec_expr(default, cur_ty)?;
				quote!((($o).getD ($d)))
			}
			IrExpr::Utf8Encode(e) => quote!((Codec.utf8Encode ($(self.emit_codec_expr(e, cur_ty)?)))),
			IrExpr::BitsToBytes(e) => {
				quote!((Codec.bitsToBytes ($(self.emit_codec_expr(e, cur_ty)?))))
			}
			IrExpr::BytesToBits(e) => {
				quote!((Codec.bytesToBits ($(self.emit_codec_expr(e, cur_ty)?))))
			}
			IrExpr::VirtualCall { body, .. } => self.emit_codec_expr(body, cur_ty)?,
			IrExpr::PdsList(e) => self.emit_codec_expr(e, cur_ty)?,
		})
	}

	fn emit_construct(
		&self,
		ty: TypeId,
		kind: &ConstructKind,
		cur_ty: TypeId,
	) -> Result<Tokens> {
		Ok(match kind {
			ConstructKind::Literal(e) => self.emit_codec_expr(e, cur_ty)?,
			ConstructKind::Wrap(inner) => {
				let v = self.emit_codec_expr(inner, cur_ty)?;
				if self.is_option_type(ty) {
					let ty_name = self.ty_name(ty)?;
					quote!((Option.some ($v) : $ty_name))
				} else {
					v
				}
			}
			ConstructKind::Variant(name, payloads) => {
				let ty_name = self.ty_name(ty)?;
				if self.is_option_type(ty) && name.as_str() == "none" {
					return Ok(quote!((Option.none : $ty_name)));
				}
				let vname = ident(name.as_str());
				if payloads.is_empty() {
					quote!($ty_name.$vname)
				} else {
					let parts: Vec<Tokens> = payloads
						.iter()
						.map(|e| Ok(quote!(($(self.emit_codec_expr(e, cur_ty)?)))))
						.collect::<Result<_>>()?;
					quote!(($ty_name.$vname $(for p in parts join($[' ']) => $p)))
				}
			}
			ConstructKind::Record(fields) => {
				if fields.is_empty() && self.is_empty_type(ty) {
					return Ok(quote!(()));
				}
				let ty_name = self.ty_name(ty)?;
				let parts: Vec<Tokens> = fields
					.iter()
					.map(|(n, e)| {
						let fname = ident(n.as_str());
						let val = self.emit_codec_expr(e, cur_ty)?;
						Ok(quote!($fname := $val))
					})
					.collect::<Result<_>>()?;
				quote!(({ $(for p in parts join(, ) => $p) } : $ty_name))
			}
			ConstructKind::SparseRecord(fields) => {
				let ty_name = self.ty_name(ty)?;
				let pb = self.is_protobuf_message(ty);
				let parts: Vec<Tokens> = fields
					.iter()
					.map(|(n, opt_e)| {
						let fname = ident(n.as_str());
						let e = self.emit_codec_expr(opt_e, cur_ty)?;
						let val = match pb.and_then(|native| Self::proto_field_kind(native, n)) {
							Some("required") => quote!(($e).get!),
							Some("repeated") => quote!(($e).getD $("[]")),
							_ => e,
						};
						Ok(quote!($fname := $val))
					})
					.collect::<Result<_>>()?;
				quote!(({ $(for p in parts join(, ) => $p) } : $ty_name))
			}
			ConstructKind::List(items) => {
				let parts: Vec<Tokens> = items
					.iter()
					.map(|e| self.emit_codec_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				quote!([$(for p in parts join(, ) => $p)])
			}
			ConstructKind::ListExpr(e) => self.emit_codec_expr(e, cur_ty)?,
		})
	}
}

fn pattern_needs_parens(pat: &IrPattern) -> bool {
	match pat {
		IrPattern::Wrap(_) | IrPattern::Some(_) | IrPattern::Record { .. } => true,
		IrPattern::Variant { payloads, .. } => !payloads.is_empty(),
		IrPattern::Const(IrConst::Pds(c)) => matches!(
			c.kind,
			ConstKind::Wrap(_) | ConstKind::Variant(_, _) | ConstKind::Record(_) | ConstKind::List(_)
		),
		_ => false,
	}
}
