use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::{BinOp, Ident};
use crate::codec::{
	Block, CmpOp, ConstructKind, FloatTy, IntBinOp, IntRange, IrConst, IrExpr, IrPattern, IrType,
	can_negate_cleanly, const_int_of, is_logic_operand, negate_cmp,
};
use crate::generator::common::{resolve_alias, scalar_of};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::TypeKind;
use crate::specializer::Scalar;
use crate::specializer::ts::typed_array;
use crate::struct_ir::{SparseField, StructIr, SumRepr, Type as StructType};

use super::stmt::Tail;
use super::{Mode, TsEmitter, TsInt, Val, js_atom, js_side, ts_cmp_sym};

impl<'c, 'a> TsEmitter<'c, 'a> {
	pub(super) fn emit_const(&self, c: &IrConst) -> Result<Val> {
		Ok(match c {
			IrConst::Int(n) => {
				let r = IntRange::exact(*n);
				let ti = TsInt::from_range(r);
				Val {
					tokens: Self::emit_int_lit(*n, ti),
					ty: IrType::Int(r),
				}
			}
			IrConst::Float(f) => Val {
				tokens: quote!($(format!("{f:?}"))),
				ty: IrType::Float(FloatTy::F64),
			},
			IrConst::Bool(b) => Val {
				tokens: quote!($(b.to_string())),
				ty: IrType::Bool,
			},
			IrConst::Bytes(bs) => {
				let elems = bs.iter().map(|b| quote!($(b.to_string()))).collect();
				Val {
					tokens: quote!(new Uint8Array($(layout::array("[", elems)))),
					ty: IrType::Bytes,
				}
			}
			IrConst::Bits(bits) => {
				let mut bytes = Vec::with_capacity(bits.len().div_ceil(8));
				for chunk in 0..bits.len().div_ceil(8) {
					let mut b = 0u8;
					for bit_i in 0..8 {
						if bits.get(chunk * 8 + bit_i).unwrap_or(false) {
							b |= 1 << (7 - bit_i);
						}
					}
					bytes.push(b.to_string());
				}
				Val {
					tokens: quote!({ bytes: new Uint8Array([$(for e in bytes join(, ) => $e)]), len: $(bits.len().to_string()) }),
					ty: IrType::Bits,
				}
			}
			IrConst::String(s) => Val {
				tokens: quote!($(quoted(s.as_str()))),
				ty: IrType::String,
			},
			IrConst::Discriminant(n) => Val {
				tokens: quote!($(quoted(n.as_str()))),
				ty: IrType::String,
			},
			IrConst::None(t) => Val {
				tokens: quote!(undefined),
				ty: IrType::Option(Box::new(t.clone())),
			},
			IrConst::EmptyList(t) => Val {
				tokens: quote!([]),
				ty: IrType::List(Box::new(t.clone())),
			},
			IrConst::Unit => Val {
				tokens: quote!(undefined),
				ty: IrType::Unit,
			},
			IrConst::Pds(cv) => {
				let expr = cv.clone().into_expr();
				if cv.ty.is_none()
					&& let crate::mir::Expr::Const(v) = &expr
				{
					match v {
						crate::mir::Value::Signed(n) => return self.emit_const(&IrConst::Int(*n)),
						crate::mir::Value::Unsigned(n) => {
							return self.emit_const(&IrConst::Int(i128::try_from(*n)?));
						}
						crate::mir::Value::Float(f) => return self.emit_const(&IrConst::Float(*f)),
						crate::mir::Value::Bool(b) => return self.emit_const(&IrConst::Bool(*b)),
						crate::mir::Value::String(s) => {
							return self.emit_const(&IrConst::String(s.clone()));
						}
						crate::mir::Value::Bytes(bs) => {
							return self.emit_const(&IrConst::Bytes(bs.clone()));
						}
						crate::mir::Value::UnionDescriminator(d) => {
							return self.emit_const(&IrConst::Discriminant(d.clone()));
						}
						_ => {}
					}
				}
				let toks = (self.ctx.core.lower)(&expr, false)?;
				Val {
					tokens: toks,
					ty: IrType::Pds(cv.ty.unwrap_or_default()),
				}
			}
		})
	}

	pub(super) fn emit_expr(&mut self, expr: &IrExpr) -> Result<Val> {
		match expr {
			IrExpr::Var(v) => {
				if let Some(val) = self.inlined.remove(v) {
					return Ok(val);
				}
				if let Some((place, ty)) = self.places.get(v) {
					return Ok(Val {
						tokens: place.clone(),
						ty: ty.clone(),
					});
				}
				if let Some(bytes) = self.constants.get(v) {
					let bytes = bytes.iter().map(|b| quote!($(b.to_string()))).collect();
					return Ok(Val {
						tokens: layout::array("[", bytes),
						ty: IrType::Bytes,
					});
				}
				if let Some(start) = self.regions.get(v) {
					return Ok(Val {
						tokens: quote!($(self.io_ident.as_str()).as_bytes().subarray($(start.as_str()))),
						ty: IrType::Bytes,
					});
				}
				let info = (self.vars.get(v)).ok_or_else(|| anyhow!("unbound IR variable {v:?}"))?;
				Ok(Val {
					tokens: quote!($(info.ident.as_str())),
					ty: info.ty.clone(),
				})
			}
			IrExpr::Param(name) => {
				let arg_ident = self.ctx.core.arg(name.as_str());
				let param_ty = self
					.ctx
					.core
					.params
					.iter()
					.find(|(n, _)| n == name)
					.map(|(_, t)| *t)
					.unwrap_or_default();
				if !param_ty.is_valid() {
					return Ok(Val {
						tokens: quote!($arg_ident),
						ty: IrType::Int(TsInt::JS_LEN),
					});
				}
				Ok(Val {
					tokens: quote!($arg_ident),
					ty: IrType::Pds(param_ty),
				})
			}
			IrExpr::SelfVal => Ok(Val {
				tokens: quote!(value),
				ty: IrType::Pds(self.ctx.core.id),
			}),
			IrExpr::Const(c) => self.emit_const(c),
			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind),
			IrExpr::Number { ty, val } => {
				if !ty.is_valid() {
					return self.emit_expr(val);
				}
				let resolved = self.unwrap_transparent(*ty);
				let vr = self.expr_range(val);
				let inner = match self.struct_ir(resolved).ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(val)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						quote!($(js_atom(v.tokens)) !== $zero)
					}
					Some(Scalar::I64) => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						if vr.fits(IntRange::I64) {
							vt
						} else {
							quote!(BigInt.asIntN(64, $vt))
						}
					}
					Some(Scalar::U64) => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						if vr.fits(IntRange::U64) {
							vt
						} else {
							quote!(BigInt.asUintN(64, $vt))
						}
					}
					Some(s) if IntRange::from_scalar(s).is_some() => {
						let sr = IntRange::from_scalar(s).unwrap();
						if vr.fits(sr) {
							self.emit_js_number(val)?
						} else if self.mode != Mode::Decode && vr.min >= 0 && vr.fits(IntRange::JS_SAFE) {
							self.emit_narrowed(val, sr)?
						} else {
							let v = self.emit_expr(val)?;
							match Self::val_ts_int(&v) {
								Some(TsInt::BigInt) => {
									let vt = v.tokens;
									match s {
										Scalar::I8 => quote!(Number(BigInt.asIntN(8, $vt))),
										Scalar::U8 => quote!(Number(BigInt.asUintN(8, $vt))),
										Scalar::I16 => quote!(Number(BigInt.asIntN(16, $vt))),
										Scalar::U16 => quote!(Number(BigInt.asUintN(16, $vt))),
										Scalar::I32 => quote!(Number(BigInt.asIntN(32, $vt))),
										Scalar::U32 => quote!(Number(BigInt.asUintN(32, $vt))),
										_ => quote!(Number($vt)),
									}
								}
								_ => {
									let vt = js_atom(v.tokens);
									match s {
										Scalar::I8 => quote!(($vt << 24) >> 24),
										Scalar::U8 => quote!($vt & 0xff),
										Scalar::I16 => quote!(($vt << 16) >> 16),
										Scalar::U16 => quote!($vt & 0xffff),
										Scalar::I32 => quote!($vt | 0),
										Scalar::U32 => quote!($vt >>> 0),
										_ => vt,
									}
								}
							}
						}
					}
					_ => self.emit_js_number(val)?,
				};
				let tokens = self.brand_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::FloatVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::StringVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::BytesVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::BoolVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::RecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("RecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let fty = match self.struct_ir(resolved).ty.record_fields() {
					Some(fields) => fields
						.iter()
						.find(|(n, _)| n == field)
						.map(|(_, t)| *t)
						.unwrap_or_default(),
					None => match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => n
							.fields
							.iter()
							.find(|(n, _)| n == field)
							.map(|(_, t)| t.target)
							.unwrap_or_default(),
						_ => TypeId::default(),
					},
				};
				let fname = self.ctx.core.names.field(resolved, field.as_str());
				let bt = js_atom(bv.tokens);
				let mut tok = quote!($bt.$fname);
				if self.ctx.core.names.boxed(resolved, field) {
					tok = quote!($tok.value);
				}
				Ok(Val {
					tokens: tok,
					ty: IrType::Pds(fty),
				})
			}
			IrExpr::OptRecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("OptRecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let sir = self.struct_ir(resolved);
				let fshape = sir.ty.find_sparse_field(field).ok_or_else(|| {
					anyhow!(
						"sparse field {field:?} not found on {:?}",
						self.ctx.core.types[resolved].name
					)
				})?;
				let bt = js_atom(bv.tokens);
				match fshape {
					SparseField::Direct { ty: fty, .. } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
					SparseField::Optional { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
					SparseField::Repeated { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf),
							ty: IrType::Option(Box::new(IrType::List(Box::new(IrType::Pds(
								fty,
							))))),
						})
					}
					SparseField::Oneof { group, ty: fty } => {
						let gf = self.ctx.core.names.field(resolved, group.as_str());
						let vname = self.ctx.core.names.variant(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($(&bt).$(&gf)?.kind === $(quoted(vname)) ? $bt.$gf.value : undefined),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
				}
			}
			IrExpr::VirtualCall {
				ty,
				name,
				base,
				body,
			} => {
				let resolved = resolve_alias(self.ctx.core.types, *ty);
				let declared = match &self.ctx.core.types[resolved].kind {
					TypeKind::Native(n) => (n.virtual_fields.iter())
						.find(|(v, _)| v == name)
						.map(|(_, t)| t.target),
					_ => None,
				};
				let computed = || match body.as_ref() {
					IrExpr::MatchExpr { arms, .. } => arms.iter().find_map(|(_, e)| match e {
						IrExpr::Const(IrConst::Pds(cv)) => cv.ty,
						_ => None,
					}),
					_ => None,
				};
				let ty = declared.or_else(computed).unwrap_or_default();
				let base = self.emit_expr(base)?.tokens;
				let helper = format!("virtual_{}", name.as_str());
				let helper = match resolved == self.ctx.core.id {
					true => quote!($helper),
					false => self.ctx.core.names.item(resolved, &helper),
				};
				Ok(Val {
					tokens: quote!($helper($base)),
					ty: IrType::Pds(ty),
				})
			}
			IrExpr::Unwrap(e) => {
				let v = self.emit_expr(e)?;
				let inner_ty = match &v.ty {
					IrType::Pds(id) if id.is_valid() => {
						let resolved = resolve_alias(self.ctx.core.types, *id);
						match self.struct_ir(resolved).ty.as_transparent() {
							Some(inner) => IrType::Pds(inner),
							None => v.ty.clone(),
						}
					}
					_ => v.ty.clone(),
				};
				Ok(Val {
					tokens: v.tokens,
					ty: inner_ty,
				})
			}
			IrExpr::AsInt(e) => {
				let v = self.emit_expr(e)?;
				match &v.ty {
					IrType::Int(_) => Ok(v),
					IrType::Bool => Ok(Val {
						tokens: quote!(($(v.tokens) ? 1 : 0)),
						ty: IrType::Int(IntRange::BOOL),
					}),
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(*id);
						let scalar = self
							.struct_ir(unwrapped)
							.ty
							.as_scalar()
							.or_else(|| scalar_of(self.ctx.core.types, unwrapped));
						match scalar {
							Some(Scalar::Bool) => Ok(Val {
								tokens: quote!(($(v.tokens) ? 1 : 0)),
								ty: IrType::Int(IntRange::BOOL),
							}),
							Some(s) if IntRange::from_scalar(s).is_some() => Ok(Val {
								tokens: v.tokens,
								ty: IrType::Int(IntRange::from_scalar(s).unwrap()),
							}),
							_ => Ok(Val {
								tokens: quote!(BigInt($(v.tokens))),
								ty: IrType::INT,
							}),
						}
					}
					_ => Ok(Val {
						tokens: quote!(BigInt($(v.tokens))),
						ty: IrType::INT,
					}),
				}
			}
			IrExpr::AsFloat(e) => {
				let v = self.emit_expr(e)?;
				let tok = match v.ty {
					IrType::Float(_) => v.tokens,
					IrType::Pds(id)
						if id.is_valid()
							&& matches!(
								scalar_of(self.ctx.core.types, self.unwrap_transparent(id)),
								Some(Scalar::F32 | Scalar::F64)
							) =>
					{
						v.tokens
					}
					_ => quote!(Number($(v.tokens))),
				};
				Ok(Val {
					tokens: tok,
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::AsBool(e) => {
				let v = self.emit_expr(e)?;
				let is_already_bool = matches!(v.ty, IrType::Bool)
					|| matches!(v.ty, IrType::Pds(id) if id.is_valid() && self.struct_ir(self.unwrap_transparent(id)).ty.as_scalar() == Some(Scalar::Bool));
				let tokens = if is_already_bool {
					v.tokens
				} else {
					quote!(Boolean($(v.tokens)))
				};
				Ok(Val {
					tokens,
					ty: IrType::Bool,
				})
			}
			IrExpr::AsBytes(e) => {
				let v = self.emit_expr(e)?;
				match &v.ty {
					IrType::Bytes => Ok(v),
					IrType::String => {
						let enc = self.ctx.core.runtime("utf8_encode");
						Ok(Val {
							tokens: quote!($enc($(v.tokens))),
							ty: IrType::Bytes,
						})
					}
					IrType::Pds(id) if id.is_valid() => {
						match self
							.struct_ir(resolve_alias(self.ctx.core.types, *id))
							.ty
							.as_scalar()
						{
							Some(Scalar::String) => {
								let enc = self.ctx.core.runtime("utf8_encode");
								Ok(Val {
									tokens: quote!($enc($(v.tokens))),
									ty: IrType::Bytes,
								})
							}
							_ => Ok(Val {
								tokens: v.tokens,
								ty: IrType::Bytes,
							}),
						}
					}
					_ => Ok(v),
				}
			}
			IrExpr::AsString(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: v.tokens,
					ty: IrType::String,
				})
			}
			IrExpr::AsList(e) => self.emit_expr(e),
			IrExpr::WrapScalar { val, scalar } => {
				let sr = IntRange::from_scalar(*scalar).unwrap_or(IntRange::I128);
				match scalar {
					Scalar::I64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						Ok(Val {
							tokens: quote!(BigInt.asIntN(64, $vt)),
							ty: IrType::Int(sr),
						})
					}
					Scalar::U64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						Ok(Val {
							tokens: quote!(BigInt.asUintN(64, $vt)),
							ty: IrType::Int(sr),
						})
					}
					Scalar::Bool => {
						let v = self.emit_expr(val)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						Ok(Val {
							tokens: quote!(($(v.tokens) !== $zero ? 1 : 0)),
							ty: IrType::Int(IntRange::BOOL),
						})
					}
					Scalar::I8
					| Scalar::U8
					| Scalar::I16
					| Scalar::U16
					| Scalar::I32
					| Scalar::U32 => {
						let v = self.emit_expr(val)?;
						let tok = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => {
								let vt = v.tokens;
								match scalar {
									Scalar::I8 => quote!(Number(BigInt.asIntN(8, $vt))),
									Scalar::U8 => quote!(Number(BigInt.asUintN(8, $vt))),
									Scalar::I16 => quote!(Number(BigInt.asIntN(16, $vt))),
									Scalar::U16 => quote!(Number(BigInt.asUintN(16, $vt))),
									Scalar::I32 => quote!(Number(BigInt.asIntN(32, $vt))),
									Scalar::U32 => quote!(Number(BigInt.asUintN(32, $vt))),
									_ => unreachable!(),
								}
							}
							_ => {
								let vt = js_atom(v.tokens);
								match scalar {
									Scalar::I8 => quote!(($vt << 24) >> 24),
									Scalar::U8 => quote!($vt & 0xff),
									Scalar::I16 => quote!(($vt << 16) >> 16),
									Scalar::U16 => quote!($vt & 0xffff),
									Scalar::I32 => quote!($vt | 0),
									Scalar::U32 => quote!($vt >>> 0),
									_ => unreachable!(),
								}
							}
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(sr),
						})
					}
					_ => self.emit_expr(val),
				}
			}
			IrExpr::Coerce { val, ty } => {
				let scalar = match ty.is_valid() {
					true => scalar_of(self.ctx.core.types, self.unwrap_transparent(*ty)),
					false => None,
				};
				if let IrExpr::Len(_) = val.as_ref()
					&& let Some(range) = scalar.and_then(IntRange::from_scalar)
					&& range.fits(IntRange::JS_SAFE)
				{
					let tokens = self.emit_narrowed(val, range)?;
					return Ok(Val {
						tokens: self.brand_nominal(*ty, tokens),
						ty: IrType::Pds(*ty),
					});
				}
				let v = self.emit_expr(val)?;
				self.coerce_ts_val(v, *ty)
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = match op {
					BinOp::Add => "+",
					BinOp::Sub => "-",
					BinOp::Mul => "*",
					BinOp::Div => "/",
					BinOp::Rem => "%",
					_ => bail!("unsupported float binop {op:?}"),
				};
				Ok(Val {
					tokens: quote!($(js_atom(a.tokens)) $sym $(js_atom(b.tokens))),
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = ts_cmp_sym(*op);
				Ok(Val {
					tokens: quote!($(js_atom(a.tokens)) $sym $(js_atom(b.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::FloatToInt(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!(BigInt(Math.trunc($(v.tokens)))),
					ty: IrType::INT,
				})
			}
			IrExpr::IntToFloat(e) => {
				let tok = self.emit_js_number(e)?;
				Ok(Val {
					tokens: tok,
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::IntBin { op, lhs, rhs } => {
				let lr = self.expr_range(lhs);
				let rr = self.expr_range(rhs);
				let res_r = self.expr_range(expr);
				let can_number = match op {
					IntBinOp::Add
					| IntBinOp::Sub
					| IntBinOp::Mul
					| IntBinOp::Div
					| IntBinOp::Rem
					| IntBinOp::NextMultipleOf
					| IntBinOp::DivCeil => {
						lr.fits(IntRange::JS_SAFE)
							&& rr.fits(IntRange::JS_SAFE)
							&& res_r.fits(IntRange::JS_SAFE)
					}
					IntBinOp::BitAnd | IntBinOp::BitOr | IntBinOp::BitXor => {
						(lr.fits(IntRange::I32)
							&& rr.fits(IntRange::I32)
							&& res_r.fits(IntRange::I32))
							|| (lr.fits(IntRange::U32)
								&& rr.fits(IntRange::U32)
								&& res_r.fits(IntRange::U32))
					}
					IntBinOp::Shl => {
						rr.min >= 0
							&& rr.max < 32
							&& ((lr.fits(IntRange::I32) && res_r.fits(IntRange::I32))
								|| (lr.fits(IntRange::U32) && res_r.fits(IntRange::U32)))
					}
					IntBinOp::Shr => {
						rr.min >= 0
							&& rr.max < 32
							&& (lr.fits(IntRange::U32) || lr.fits(IntRange::I32))
					}
				};
				if can_number {
					let at = js_atom(self.emit_int_as(lhs, TsInt::Number)?);
					let bt = match (op, const_int_of(rhs)) {
						(IntBinOp::BitAnd | IntBinOp::BitOr | IntBinOp::BitXor, Some(n)) if n > 9 => {
							quote!($(format!("{n:#x}")))
						}
						_ => js_atom(self.emit_int_as(rhs, TsInt::Number)?),
					};
					let tok = match op {
						IntBinOp::Add => quote!($at + $bt),
						IntBinOp::Sub => quote!($at - $bt),
						IntBinOp::Mul => quote!($at * $bt),
						IntBinOp::Div => quote!(Math.trunc($at / $bt)),
						IntBinOp::Rem => quote!($at % $bt),
						IntBinOp::NextMultipleOf => {
							quote!(Math.ceil($at / $(&bt)) * $bt)
						}
						IntBinOp::DivCeil => {
							if lr.min >= 0 && rr.min >= 1 {
								quote!(Math.ceil($at / $bt))
							} else {
								quote!(((__a: number, __b: number) => __a <= 0 ? 0 : Math.ceil(__a / __b))($at, $bt))
							}
						}
						IntBinOp::BitAnd => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at & $bt) >>> 0)
							} else {
								quote!($at & $bt)
							}
						}
						IntBinOp::BitOr => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at | $bt) >>> 0)
							} else {
								quote!($at | $bt)
							}
						}
						IntBinOp::BitXor => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at ^ $bt) >>> 0)
							} else {
								quote!($at ^ $bt)
							}
						}
						IntBinOp::Shl => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at << $bt) >>> 0)
							} else {
								quote!($at << $bt)
							}
						}
						IntBinOp::Shr => {
							if lr.min >= 0 {
								quote!($at >>> $bt)
							} else {
								quote!($at >> $bt)
							}
						}
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::Int(res_r),
					})
				} else {
					let at = js_atom(self.emit_int_as(lhs, TsInt::BigInt)?);
					let bt = js_atom(self.emit_int_as(rhs, TsInt::BigInt)?);
					let tok = match op {
						IntBinOp::Add => quote!($at + $bt),
						IntBinOp::Sub => quote!($at - $bt),
						IntBinOp::Mul => quote!($at * $bt),
						IntBinOp::Div => quote!($at / $bt),
						IntBinOp::Rem => quote!($at % $bt),
						IntBinOp::NextMultipleOf => {
							quote!(((__a: bigint, __b: bigint) => { const __r = __a % __b; return __r === 0n ? __a : __a + (__b - __r); })($at, $bt))
						}
						IntBinOp::DivCeil => {
							quote!(((__a: bigint, __b: bigint) => __a <= 0n ? 0n : (__a + __b - 1n) / __b)($at, $bt))
						}
						IntBinOp::BitAnd => quote!($at & $bt),
						IntBinOp::BitOr => quote!($at | $bt),
						IntBinOp::BitXor => quote!($at ^ $bt),
						IntBinOp::Shl => quote!($at << $bt),
						IntBinOp::Shr => quote!($at >> $bt),
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::INT,
					})
				}
			}
			IrExpr::IntNeg(e) => {
				let res_r = self.expr_range(expr);
				let target = TsInt::from_range(res_r);
				let tok = js_atom(self.emit_int_as(e, target)?);
				Ok(Val {
					tokens: quote!(-$tok),
					ty: IrType::Int(target.range()),
				})
			}
			IrExpr::SignExtend { val, bits } => {
				let target_r = IntRange::signed_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					return self.emit_expr(val);
				}
				if *bits <= 32 {
					let v = self.emit_expr(val)?;
					let tok = match Self::val_ts_int(&v) {
						Some(TsInt::BigInt) => {
							quote!(Number(BigInt.asIntN($(bits.to_string()), $(v.tokens))))
						}
						_ => {
							let vt = js_atom(v.tokens);
							let shift = 32 - *bits;
							if shift == 0 {
								quote!($vt | 0)
							} else {
								quote!(($vt << $(shift.to_string())) >> $(shift.to_string()))
							}
						}
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target_r),
					});
				}
				let vt = self.emit_int_as(val, TsInt::BigInt)?;
				let raw = quote!(BigInt.asIntN($(bits.to_string()), $vt));
				if TsInt::from_range(target_r) == TsInt::Number {
					Ok(Val {
						tokens: quote!(Number($raw)),
						ty: IrType::Int(target_r),
					})
				} else {
					Ok(Val {
						tokens: raw,
						ty: IrType::Int(target_r),
					})
				}
			}
			IrExpr::MaskBits { val, bits } => {
				let target_r = IntRange::unsigned_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					return self.emit_expr(val);
				}
				if *bits <= 32 {
					let v = self.emit_expr(val)?;
					let tok = match Self::val_ts_int(&v) {
						Some(TsInt::BigInt) => {
							quote!(Number(BigInt.asUintN($(bits.to_string()), $(v.tokens))))
						}
						_ if *bits == 32 => quote!($(js_atom(v.tokens)) >>> 0),
						_ => {
							let mask = (1u32 << *bits) - 1;
							quote!($(js_atom(v.tokens)) & $(format!("{mask:#x}")))
						}
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target_r),
					});
				}
				let vt = self.emit_int_as(val, TsInt::BigInt)?;
				let raw = quote!(BigInt.asUintN($(bits.to_string()), $vt));
				if TsInt::from_range(target_r) == TsInt::Number {
					Ok(Val {
						tokens: quote!(Number($raw)),
						ty: IrType::Int(target_r),
					})
				} else {
					Ok(Val {
						tokens: raw,
						ty: IrType::Int(target_r),
					})
				}
			}
			IrExpr::IntCmp {
				op: CmpOp::Le,
				lhs,
				rhs,
			} if const_int_of(rhs) == Some(0) && self.expr_range(lhs).min == 0 => {
				self.emit_expr(&IrExpr::IntCmp {
					op: CmpOp::Eq,
					lhs: lhs.clone(),
					rhs: rhs.clone(),
				})
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				if let (CmpOp::Eq, IrExpr::IntBin { op: IntBinOp::BitAnd, lhs: shifted, rhs: one }) =
					(op, lhs.as_ref())
					&& const_int_of(one) == Some(1)
					&& const_int_of(rhs) == Some(1)
				{
					let (bits, at) = match shifted.as_ref() {
						IrExpr::IntBin {
							op: IntBinOp::Shr,
							lhs,
							rhs,
						} => (lhs.as_ref(), const_int_of(rhs)),
						bits => (bits, Some(0)),
					};
					if let Some(at) = at {
						let v = self.emit_expr(bits)?;
						let suffix = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => "n",
							_ => "",
						};
						let bits = js_atom(v.tokens);
						let mask = format!("{:#x}{suffix}", 1u128 << at);
						return Ok(Val {
							tokens: quote!(($bits & $mask) !== 0$suffix),
							ty: IrType::Bool,
						});
					}
				}
				let sym = ts_cmp_sym(*op);
				let (at, bt) = match (const_int_of(lhs), const_int_of(rhs)) {
					(None, Some(rc)) => {
						let a = self.emit_expr(lhs)?;
						let a_ti = Self::val_ts_int(&a).unwrap_or(TsInt::BigInt);
						let target = if a_ti == TsInt::Number && IntRange::JS_SAFE.contains(rc) {
							TsInt::Number
						} else {
							TsInt::BigInt
						};
						(
							self.cast_val_to_int(a, target),
							Self::emit_int_lit(rc, target),
						)
					}
					(Some(lc), None) => {
						let b = self.emit_expr(rhs)?;
						let b_ti = Self::val_ts_int(&b).unwrap_or(TsInt::BigInt);
						let target = if b_ti == TsInt::Number && IntRange::JS_SAFE.contains(lc) {
							TsInt::Number
						} else {
							TsInt::BigInt
						};
						(
							Self::emit_int_lit(lc, target),
							self.cast_val_to_int(b, target),
						)
					}
					_ => {
						let a = self.emit_expr(lhs)?;
						let b = self.emit_expr(rhs)?;
						let common = TsInt::common(
							Self::val_ts_int(&a).unwrap_or(TsInt::BigInt),
							Self::val_ts_int(&b).unwrap_or(TsInt::BigInt),
						);
						(
							self.cast_val_to_int(a, common),
							self.cast_val_to_int(b, common),
						)
					}
				};
				Ok(Val {
					tokens: quote!($(compared(lhs, at)) $sym $(compared(rhs, bt))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Eq(lhs, rhs) => {
				let (a, b, plain) = self.emit_sides(lhs, rhs)?;
				let equal = self.ctx.core.runtime("equal");
				Ok(Val {
					tokens: match plain {
						true => quote!($(js_side(a)) === $(js_side(b))),
						false => quote!($equal($a, $b)),
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::And(lhs, rhs) => {
				match (self.holds(lhs), self.holds(rhs)) {
					(Some(true), _) => return self.emit_expr(rhs),
					(_, Some(true)) => return self.emit_expr(lhs),
					_ => {}
				}
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let at = if is_logic_operand(lhs) {
					a.tokens
				} else {
					js_atom(a.tokens)
				};
				let bt = if is_logic_operand(rhs) {
					b.tokens
				} else {
					js_atom(b.tokens)
				};
				Ok(Val {
					tokens: quote!($at && $bt),
					ty: IrType::Bool,
				})
			}
			IrExpr::Or(lhs, rhs) => {
				match (
					self.range_env
						.eval_bool(lhs, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(rhs, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
					(Some(false), _) => return self.emit_expr(rhs),
					(_, Some(false)) => return self.emit_expr(lhs),
					_ => {}
				}
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let at = if is_logic_operand(lhs) {
					a.tokens
				} else {
					js_atom(a.tokens)
				};
				let bt = if is_logic_operand(rhs) {
					b.tokens
				} else {
					js_atom(b.tokens)
				};
				Ok(Val {
					tokens: quote!($at || $bt),
					ty: IrType::Bool,
				})
			}
			IrExpr::Not(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!(!$(js_atom(v.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				let c = self.emit_expr(cond)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let t = self.emit_expr(then_val)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let e = self.emit_expr(else_val)?;
				self.range_env = saved_env;
				let (ty, tt, et) = match (Self::val_ts_int(&t), Self::val_ts_int(&e)) {
					(Some(a), Some(b)) => {
						let target = TsInt::common(a, b);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(t, target),
							self.cast_val_to_int(e, target),
						)
					}
					_ => (t.ty, t.tokens, e.tokens),
				};
				Ok(Val {
					tokens: quote!(($(c.tokens) ? $tt : $et)),
					ty,
				})
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let arms: Vec<(IrPattern, Block)> = (arms.iter())
					.map(|(p, e)| (p.clone(), Block::ret(e.clone())))
					.collect();
				let ty = (arms.iter())
					.find_map(|(_, blk)| self.static_ty(&blk.ret))
					.unwrap_or(IrType::Unit);
				let ident = self.declare("value");
				let mut before = std::mem::take(&mut self.before);
				let typed = match &ty {
					IrType::Unit => quote!(),
					ty => quote!(: $(self.ts_ty(ty))),
				};
				before.push(quote!(let $(&ident)$typed;));
				before.extend(self.match_stmts(scrutinee, &arms, &Tail::Assign(ident.clone()))?);
				self.before = before;
				Ok(Val {
					tokens: quote!($ident),
					ty,
				})
			}
			IrExpr::LetExpr {
				var,
				ty,
				val,
				body,
			} => {
				let v_r = self.expr_range(val);
				let v = self.emit_expr(val)?;
				let ident = self.declare("v");
				let actual_ty = if matches!(v.ty, IrType::Int(_) | IrType::Float(_)) {
					v.ty.clone()
				} else {
					ty.clone()
				};
				self.before.push(quote!(const $(&ident) = $(v.tokens);));
				self.bind(*var, ident, actual_ty);
				if let IrType::Int(decl_r) = ty {
					self.range_env
						.set_var(*var, v_r.intersect(*decl_r).unwrap_or(v_r));
				}
				self.emit_expr(body)
			}
			IrExpr::Len(e) => {
				let range = self.expr_range(expr);
				Ok(Val {
					tokens: self.byte_count(e)?,
					ty: IrType::Int(range),
				})
			}
			IrExpr::Index { target, index } => {
				let tv = self.emit_expr(target)?;
				let idx_num = self.emit_js_number(index)?;
				let recv = js_atom(tv.tokens);
				match &tv.ty {
					IrType::Bytes => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: IrType::U8,
					}),
					IrType::List(inner) => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: (**inner).clone(),
					}),
					_ => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: IrType::Unit,
					}),
				}
			}
			IrExpr::Slice { target, start, end } => {
				let tv = self.emit_expr(target)?;
				let s_num = self.emit_js_number(start)?;
				let e_num = self.emit_js_number(end)?;
				let ty = tv.ty.clone();
				let recv = js_atom(tv.tokens);
				Ok(Val {
					tokens: quote!($recv.slice($s_num, $e_num)),
					ty,
				})
			}
			IrExpr::Concat(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ty = a.ty.clone();
				Ok(Val {
					tokens: quote! {
						new Uint8Array([...$(js_atom(a.tokens)), ...$(js_atom(b.tokens))])
					},
					ty,
				})
			}
			IrExpr::StartsWith { bytes, prefix } => {
				let region = match bytes.as_ref() {
					IrExpr::Var(v) => self.regions.get(v).cloned(),
					_ => None,
				};
				let io = self.io_ident.clone();
				let prefix = match (region, self.constant_bytes(prefix)) {
					(Some(start), Some(constant)) if constant.len() == 1 => {
						return Ok(Val {
							tokens: quote!($io.as_bytes()[$start] === $(constant[0].to_string())),
							ty: IrType::Bool,
						});
					}
					_ => js_atom(self.emit_expr(prefix)?.tokens),
				};
				let bytes = js_atom(self.emit_expr(bytes)?.tokens);
				Ok(Val {
					tokens: quote!($prefix.every((b, i) => $bytes[i] === b)),
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyNonZero(bytes) => {
				let bv = self.emit_expr(bytes)?;
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((b) => b !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				let bv = self.emit_expr(bytes)?;
				let m = format!("{mask:#x}");
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((b) => (b & $m) !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let bv = self.emit_expr(bytes)?;
				let idx_num = self.emit_js_number(index)?;
				let val_num = self.emit_js_number(val)?;
				Ok(Val {
					tokens: quote! {
						$(js_atom(bv.tokens)).with($idx_num, $val_num)
					},
					ty: IrType::Bytes,
				})
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = ts_cmp_sym(*op);
				Ok(Val {
					tokens: quote! {
						(((a: Uint8Array, b: Uint8Array) => {
							const at = a.findIndex((v, i) => v !== b[i]);
							return at < 0 || at >= b.length ? a.length - b.length : a[at] - b[at];
						})($(a.tokens), $(b.tokens)) $sym 0)
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::ZeroBytes(len) => {
				let l_num = self.emit_js_number(len)?;
				Ok(Val {
					tokens: quote!(new Uint8Array($l_num)),
					ty: IrType::Bytes,
				})
			}
			IrExpr::MakeList { elem_ty, items } => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					toks.push(self.emit_expr(item)?.tokens);
				}
				Ok(Val {
					tokens: quote!([$(for t in toks join(, ) => $t)]),
					ty: IrType::List(Box::new(elem_ty.clone())),
				})
			}
			IrExpr::ListPush { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let ty = lv.ty.clone();
				Ok(Val {
					tokens: quote!([...$(lv.tokens), $(iv.tokens)]),
					ty,
				})
			}
			IrExpr::ListContains { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let eq = self.ctx.core.runtime("equal");
				Ok(Val {
					tokens: quote!($(js_atom(lv.tokens)).some((item) => $eq(item, $(iv.tokens)))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Tuple(items) => {
				let mut toks = Vec::with_capacity(items.len());
				let mut tys = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					tys.push(iv.ty);
					toks.push(iv.tokens);
				}
				Ok(Val {
					tokens: quote!([$(for t in toks join(, ) => $t)] as const),
					ty: IrType::Tuple(tys),
				})
			}
			IrExpr::TupleGet { tuple, index } => {
				if let IrExpr::Var(v) = tuple.as_ref()
					&& let Some(item) = self.tuples.get(v).and_then(|items| items.get(*index))
				{
					return Ok(item.clone());
				}
				let tv = self.emit_expr(tuple)?;
				let elem_ty = match &tv.ty {
					IrType::Tuple(ts) => ts.get(*index).cloned().unwrap_or(IrType::Unit),
					_ => IrType::Unit,
				};
				Ok(Val {
					tokens: quote!($(js_atom(tv.tokens))[$(index.to_string())]),
					ty: elem_ty,
				})
			}
			IrExpr::Some(e) => {
				let v = self.emit_expr(e)?;
				let ty = IrType::Option(Box::new(v.ty));
				Ok(Val {
					tokens: v.tokens,
					ty,
				})
			}
			IrExpr::IsSome(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!($(js_atom(v.tokens)) !== undefined),
					ty: IrType::Bool,
				})
			}
			IrExpr::UnwrapOr { opt, default } => {
				let ov = self.emit_expr(opt)?;
				let dv = self.emit_expr(default)?;
				let ty = dv.ty;
				Ok(Val {
					tokens: quote!($(js_atom(ov.tokens)) ?? $(js_atom(dv.tokens))),
					ty,
				})
			}
			IrExpr::Utf8Encode(e) => {
				let v = self.emit_expr(e)?;
				let enc = self.ctx.core.runtime("utf8_encode");
				Ok(Val {
					tokens: quote!($enc($(v.tokens))),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BitsToBytes(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!($(js_atom(v.tokens)).bytes),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BytesToBits(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!({ bytes: $(js_atom(v.tokens.clone())), len: $(js_atom(v.tokens)).length * 8 }),
					ty: IrType::Bits,
				})
			}
			IrExpr::PdsList(e) => self.emit_expr(e),
		}
	}

	fn emit_construct(&mut self, ty: TypeId, kind: &ConstructKind) -> Result<Val> {
		let resolved = resolve_alias(self.ctx.core.types, ty);
		let sir = self.struct_ir(resolved);
		let inner = match kind {
			ConstructKind::Literal(e) => {
				if !ty.is_valid() {
					return self.emit_expr(e);
				}
				match sir.ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(e)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						quote!(($(v.tokens) !== $zero))
					}
					Some(Scalar::I64 | Scalar::U64) => self.emit_int_as(e, TsInt::BigInt)?,
					Some(s) if s.is_number() && !matches!(s, Scalar::F32 | Scalar::F64) => {
						self.emit_js_number(e)?
					}
					_ => self.emit_expr(e)?.tokens,
				}
			}
			ConstructKind::Wrap(e) => {
				let v = self.emit_expr(e)?;
				if let Some((_, slot)) = sir.ty.as_option_ref() {
					let slot_ident = Ident::new(slot);
					self.ctx.core.names.slot_new(resolved, &slot_ident, v.tokens)
				} else {
					v.tokens
				}
			}
			ConstructKind::Record(fields) => {
				if sir.is_unit() {
					quote!(null)
				} else {
					let mut parts = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						let val_tok = self.ctx.core.names.slot_new(resolved, fname, v.tokens);
						let rf = self.ctx.core.names.field(resolved, fname.as_str());
						parts.push(layout::field(&rf, val_tok));
					}
					layout::record(quote!(), parts)
				}
			}
			ConstructKind::SparseRecord(entries) => {
				let _ = entries;
				bail!("fields of {:?} are read in place", self.ctx.core.types[resolved].name)
			}
			ConstructKind::Variant(name, payloads) => match &sir.ty {
				StructType::Sum {
					repr: SumRepr::Option,
					..
				} if name.as_str() == "none" => quote!(null),
				StructType::Sum { variants, .. } if variants.is_empty() => {
					for p in payloads {
						let pv = self.emit_expr(p)?;
						if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, pid)).is_never())
						{
							return Ok(Val {
								tokens: pv.tokens,
								ty: IrType::Pds(ty),
							});
						}
					}
					quote!(((() => { throw new Error("unreachable"); })() as never))
				}
				StructType::Sum {
					variants,
					repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
					..
				} => {
					let allow_ts_bool = *repr == SumRepr::Tagged;
					let ts_untagged = *repr == SumRepr::UntaggedTs;
					if allow_ts_bool
						&& let Some(truthy) = &self.ctx.core.types[resolved].ts_bool
					{
						let b = (*truthy == *name).to_string();
						return Ok(Val {
							tokens: quote!($b),
							ty: IrType::Pds(ty),
						});
					}
					let Some(variant) = variants.iter().find(|v| v.name == *name) else {
						for p in payloads {
							let pv = self.emit_expr(p)?;
							if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, pid)).is_never())
							{
								return Ok(Val {
									tokens: pv.tokens,
									ty: IrType::Pds(ty),
								});
							}
						}
						bail!(
							"variant {name:?} not found in {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let vinfo = variant.payload_info().ok_or_else(|| {
						anyhow!("unsupported variant payload in {:?}", variant.name)
					})?;
					let kind = self.ctx.core.names.variant(resolved, variant.name.as_str());
					if ts_untagged {
						if payloads.is_empty() {
							quote!($(quoted(kind)))
						} else {
							self.emit_expr(&payloads[0])?.tokens
						}
					} else {
						let mut parts = vec![quote!(kind: $(quoted(kind)))];
						let last_idx = payloads.len().saturating_sub(1);
						for (i, p) in payloads.iter().enumerate() {
							let pv = self.emit_expr(p)?;
							let mut tok = pv.tokens;
							if i == last_idx
								&& let Some(elem) = vinfo.ts_list_elem
								&& let Some(ta) = typed_array(self.ctx.core.names, elem)
							{
								tok = quote!(new $ta($tok));
							}
							if i == last_idx
								&& let Some(slot) = vinfo.slot
							{
								tok = self.ctx.core.names.slot_new(resolved, slot, tok);
							}
							let fname = vinfo.ts_fields.get(i).copied().unwrap_or("value");
							parts.push(layout::field(fname, tok));
						}
						layout::record(quote!(), parts)
					}
				}
				other => bail!("ConstructKind::Variant on {other:?}"),
			},
			ConstructKind::List(items) => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					toks.push(self.emit_expr(item)?.tokens);
				}
				self.finish_list_construct(&sir, quote!([$(for t in toks join(, ) => $t)]))
			}
			ConstructKind::ListExpr(e) => {
				let v = self.emit_expr(e)?;
				match v.ty == IrType::Pds(self.ctx.core.id) {
					true => v.tokens,
					false => self.finish_list_construct(&sir, v.tokens),
				}
			}
		};
		let tokens = self.brand_nominal(ty, inner);
		Ok(Val {
			tokens,
			ty: IrType::Pds(ty),
		})
	}

	fn finish_list_construct(&self, sir: &StructIr, arr_tok: js::Tokens) -> js::Tokens {
		if let Some(elem) = sir
			.ty
			.as_list()
			.or_else(|| sir.ty.as_fixed_array().map(|(e, _, _)| e))
		{
			match typed_array(self.ctx.core.names, elem) {
				Some(ta) => quote!(new $ta($arr_tok)),
				None => arr_tok,
			}
		} else if sir.ty.as_map().is_some() {
			quote!(new Map($arr_tok))
		} else {
			arr_tok
		}
	}

	pub(super) fn brand_nominal(&self, ty: TypeId, inner: js::Tokens) -> js::Tokens {
		if ty.is_valid() && self.ctx.core.types[ty].nominal {
			let nty = self.ctx.core.names.ty(ty);
			quote!(($inner as $nty))
		} else {
			inner
		}
	}

	pub(super) fn ts_zero_default(&self, ty: TypeId, default_variant: Option<&Ident>) -> js::Tokens {
		let resolved = resolve_alias(self.ctx.core.types, ty);
		let raw = if let Some(s) = scalar_of(self.ctx.core.types, resolved) {
			match s {
				Scalar::Bool => quote!(false),
				Scalar::String => quote!($(quoted(""))),
				Scalar::Bytes => quote!(new Uint8Array(0)),
				Scalar::I64 | Scalar::U64 => quote!(0n),
				_ => quote!(0),
			}
		} else if let Some(v) = default_variant {
			let vname = self.ctx.core.names.variant(resolved, v.as_str());
			quote!($(quoted(vname)))
		} else {
			let wide = match &self.struct_ir(resolved).ty {
				StructType::Sum {
					variants,
					repr: SumRepr::Tagged | SumRepr::UntaggedTs,
					..
				} => variants
					.last()
					.and_then(|v| v.payload_info())
					.and_then(|vi| vi.payload_tys.first().copied())
					.and_then(|t| scalar_of(self.ctx.core.types, t))
					.is_some_and(|s| matches!(s, Scalar::I64 | Scalar::U64)),
				_ => false,
			};
			if wide { quote!(0n) } else { quote!(0) }
		};
		self.brand_nominal(ty, raw)
	}

	pub(super) fn coerce_ts_val(&self, v: Val, target_ty: TypeId) -> Result<Val> {
		if !target_ty.is_valid() {
			return Ok(v);
		}
		let dst_scalar = scalar_of(self.ctx.core.types, self.unwrap_transparent(target_ty));
		let dst_wide = matches!(dst_scalar, Some(Scalar::I64 | Scalar::U64));
		let src_wide = match v.ty {
			IrType::Int(r) => TsInt::from_range(r) == TsInt::BigInt,
			IrType::Pds(s) if s.is_valid() => {
				matches!(
					scalar_of(self.ctx.core.types, self.unwrap_transparent(s)),
					Some(Scalar::I64 | Scalar::U64)
				)
			}
			_ => false,
		};
		let tok = if dst_wide && !src_wide {
			quote!(BigInt($(v.tokens)))
		} else if !dst_wide && src_wide && dst_scalar.is_some_and(|s| s.is_number()) {
			quote!(Number($(v.tokens)))
		} else {
			v.tokens
		};
		let tok = self.brand_nominal(target_ty, tok);
		Ok(Val {
			tokens: tok,
			ty: IrType::Pds(target_ty),
		})
	}

	pub(super) fn emit_negated_bool(&mut self, expr: &IrExpr) -> Result<js::Tokens> {
		match expr {
			IrExpr::Not(inner) => Ok(self.emit_expr(inner)?.tokens),
			IrExpr::IntCmp { op, lhs, rhs } => {
				let neg = IrExpr::IntCmp {
					op: negate_cmp(*op),
					lhs: lhs.clone(),
					rhs: rhs.clone(),
				};
				Ok(self.emit_expr(&neg)?.tokens)
			}
			IrExpr::IsSome(inner) => {
				let v = self.emit_expr(inner)?;
				Ok(quote!($(js_atom(v.tokens)) === undefined))
			}
			IrExpr::And(a, b) => {
				match (self.holds(a), self.holds(b)) {
					(Some(true), _) => return self.emit_negated_bool(b),
					(_, Some(true)) => return self.emit_negated_bool(a),
					_ => {}
				}
				if can_negate_cleanly(a) && can_negate_cleanly(b) {
					let na = self.emit_negated_bool(a)?;
					let nb = self.emit_negated_bool(b)?;
					Ok(quote!($na || $nb))
				} else {
					let c = self.emit_expr(expr)?;
					Ok(quote!(!$(js_atom(c.tokens))))
				}
			}
			IrExpr::Eq(lhs, rhs) => {
				let (a, b, plain) = self.emit_sides(lhs, rhs)?;
				let equal = self.ctx.core.runtime("equal");
				Ok(match plain {
					true => quote!($(js_side(a)) !== $(js_side(b))),
					false => quote!(!$equal($a, $b)),
				})
			}
			_ => {
				let c = self.emit_expr(expr)?;
				Ok(quote!(!$(js_atom(c.tokens))))
			}
		}
	}

	/// If a condition is known to hold or not. Values to write are numbers which may not fit
	/// their type.
	pub(super) fn holds(&self, cond: &IrExpr) -> Option<bool> {
		if self.mode == Mode::Encode && self.checks_given(cond) {
			return None;
		}
		(self.range_env).eval_bool(cond, self.ctx.core.types, self.ctx.core.elab.reg)
	}

	fn checks_given(&self, cond: &IrExpr) -> bool {
		fn given(e: &IrExpr) -> bool {
			match e {
				IrExpr::SelfVal => true,
				IrExpr::AsInt(e) | IrExpr::RecordField { base: e, .. } => given(e),
				_ => false,
			}
		}
		match cond {
			IrExpr::And(a, b) => self.checks_given(a) || self.checks_given(b),
			IrExpr::IntCmp { lhs, rhs, .. } => {
				given(lhs) && const_int_of(rhs).is_some() && self.expr_range(lhs).max > 1
			}
			_ => false,
		}
	}

	/// The type a value is built as.
	fn static_ty(&self, e: &IrExpr) -> Option<IrType> {
		match e {
			IrExpr::Construct { ty, .. }
			| IrExpr::Number { ty, .. }
			| IrExpr::BoolVal { ty, .. }
			| IrExpr::Coerce { ty, .. }
				if ty.is_valid() =>
			{
				Some(IrType::Pds(*ty))
			}
			IrExpr::Const(IrConst::Pds(cv)) => cv.ty.map(IrType::Pds),
			IrExpr::Eq(..) | IrExpr::IntCmp { .. } | IrExpr::And(..) | IrExpr::Or(..) => {
				Some(IrType::Bool)
			}
			_ => None,
		}
	}

	/// The sides of a comparison and if `===` tells that they are equal.
	fn emit_sides(&mut self, lhs: &IrExpr, rhs: &IrExpr) -> Result<(js::Tokens, js::Tokens, bool)> {
		let (a, b) = (self.emit_expr(lhs)?, self.emit_expr(rhs)?);
		let scalar = |v: &Val| match v.ty {
			IrType::Int(_) | IrType::Bool | IrType::String => true,
			IrType::Pds(id) if id.is_valid() => {
				scalar_of(self.ctx.core.types, self.unwrap_transparent(id))
					.is_some_and(|s| !matches!(s, Scalar::Bytes | Scalar::F32 | Scalar::F64))
			}
			_ => false,
		};
		let wide = |v: &Val| match v.ty {
			IrType::Int(r) => TsInt::from_range(r) == TsInt::BigInt,
			IrType::Pds(id) if id.is_valid() => matches!(
				scalar_of(self.ctx.core.types, self.unwrap_transparent(id)),
				Some(Scalar::I64 | Scalar::U64)
			),
			_ => false,
		};
		let plain = (scalar(&a) || scalar(&b)) && wide(&a) == wide(&b);
		Ok((a.tokens, b.tokens, plain))
	}

}

/// A side of a comparison, which sums and products bind tighter than.
fn compared(e: &IrExpr, t: js::Tokens) -> js::Tokens {
	match e {
		IrExpr::IntBin {
			op: IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul,
			..
		} => t,
		_ => js_side(t),
	}
}
