use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::{BinOp, Ident};
use crate::codec::{
	ConstructKind, FloatTy, IntBinOp, IntRange, IrConst, IrExpr, IrPattern, IrType,
	can_negate_cleanly, const_int_of, is_logic_operand, negate_cmp,
};
use crate::generator::common::{resolve_alias, scalar_of};
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::TypeKind;
use crate::specializer::Scalar;
use crate::specializer::ts::typed_array;
use crate::struct_ir::{FieldDefault, SparseField, StructIr, SumRepr, Type as StructType};

use super::{Mode, TsEmitter, TsInt, Val, VarInfo, js_atom, ts_cmp_sym};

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
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bs.len().to_string())),
						ty: IrType::Bytes,
					}
				} else {
					let elems: Vec<String> = bs.iter().map(|b| b.to_string()).collect();
					Val {
						tokens: quote!(new Uint8Array([$(for e in elems join(, ) => $e)])),
						ty: IrType::Bytes,
					}
				}
			}
			IrConst::Bits(bits) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bits.len().to_string())),
						ty: IrType::Bits,
					}
				} else {
					let mut bytes = Vec::with_capacity(bits.len().div_ceil(8));
					for chunk in 0..bits.len().div_ceil(8) {
						let mut b = 0u8;
						for bit_i in 0..8 {
							let idx = chunk * 8 + bit_i;
							if idx < bits.len() && bits.get(idx).unwrap_or(false) {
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
				tokens: quote!(null),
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
				let info = self
					.vars
					.get(v)
					.ok_or_else(|| anyhow!("unbound IR variable {v:?}"))?;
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
				tokens: quote!(_0),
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
						quote!(($(v.tokens) !== $zero))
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
							tokens: quote!($bt.$rf ?? null),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
					SparseField::Repeated { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf ?? null),
							ty: IrType::Option(Box::new(IrType::List(Box::new(IrType::Pds(
								fty,
							))))),
						})
					}
					SparseField::Oneof { group, ty: fty } => {
						let gf = self.ctx.core.names.field(resolved, group.as_str());
						let vname = self.ctx.core.names.variant(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($(&bt).$(&gf)?.kind === $(quoted(vname)) ? $bt.$gf.value : null),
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
				let has_virt_fn = match &self.ctx.core.types[resolved].kind {
					TypeKind::Native(n) => n.virtual_fields.iter().any(|(v, _)| v == name),
					_ => false,
				};
				if has_virt_fn {
					let vty = match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => n
							.virtual_fields
							.iter()
							.find(|(v, _)| v == name)
							.map(|(_, t)| t.target)
							.unwrap_or_default(),
						_ => TypeId::default(),
					};
					let bv = self.emit_expr(base)?;
					let vfn = self
						.ctx
						.core
						.names
						.item(resolved, &format!("virtual_{}", name.as_str()));
					return Ok(Val {
						tokens: quote!($vfn($(bv.tokens))),
						ty: IrType::Pds(vty),
					});
				}
				self.emit_expr(body)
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
				let is_real = self.is_real_bytes(e);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size && !is_real {
					let len = self.bytes_len_in_size(v);
					return Ok(Val {
						tokens: len,
						ty: IrType::Bytes,
					});
				}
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
					let bt = js_atom(self.emit_int_as(rhs, TsInt::Number)?);
					let tok = match op {
						IntBinOp::Add => quote!($at + $bt),
						IntBinOp::Sub => quote!($at - $bt),
						IntBinOp::Mul => quote!($at * $bt),
						IntBinOp::Div => quote!(Math.trunc($at / $bt)),
						IntBinOp::Rem => quote!($at % $bt),
						IntBinOp::NextMultipleOf => {
							quote!(((__a: number, __b: number) => { const __r = __a % __b; return __r === 0 ? __a : __a + (__b - __r); })($at, $bt))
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
			IrExpr::IntCmp { op, lhs, rhs } => {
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
					tokens: quote!($(js_atom(at)) $sym $(js_atom(bt))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Eq(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let eq = self.ctx.core.runtime("equal");
				Ok(Val {
					tokens: quote!($eq($(a.tokens), $(b.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::And(lhs, rhs) => {
				match (
					self.range_env
						.eval_bool(lhs, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(rhs, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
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
				let sv = self.emit_expr(scrutinee)?;
				let scr_ident = &self.fresh("mscr");
				let scr_ty = sv.ty.clone();
				let scr_var = match scrutinee.as_ref() {
					IrExpr::Var(v) => Some(*v),
					_ => None,
				};
				struct PendingArm {
					conds: Vec<js::Tokens>,
					binds: Vec<js::Tokens>,
					val: Val,
				}
				let mut pending = Vec::with_capacity(arms.len());
				let mut common_int: Option<TsInt> = None;
				let mut any_non_int = false;
				let mut first_non_int_ty: Option<IrType> = None;
				for (pat, rhs) in arms {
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
					let rv = self.emit_expr(rhs)?;
					if let Some(ti) = Self::val_ts_int(&rv) {
						common_int = Some(match common_int {
							Some(prev) => TsInt::common(prev, ti),
							None => ti,
						});
					} else {
						any_non_int = true;
						if first_non_int_ty.is_none() {
							first_non_int_ty = Some(rv.ty.clone());
						}
					}
					self.vars = prev_vars;
					self.range_env = saved_env;
					let is_catchall = conds.is_empty();
					pending.push(PendingArm {
						conds,
						binds,
						val: rv,
					});
					if is_catchall {
						break;
					}
				}
				let unified_int = if !any_non_int { common_int } else { None };
				let ty = if let Some(ti) = unified_int {
					IrType::Int(ti.range())
				} else {
					first_non_int_ty.unwrap_or(IrType::Unit)
				};
				let mut branches = Vec::with_capacity(pending.len());
				for arm in pending {
					let rtok = if let Some(ti) = unified_int {
						self.cast_val_to_int(arm.val, ti)
					} else {
						arm.val.tokens
					};
					let binds = arm.binds;
					if arm.conds.is_empty() {
						branches.push(quote! {
							{
								$(for b in binds join($['\r']) => $b)
								return $rtok;
							}
						});
					} else {
						let conds = arm.conds;
						let cond_tok = if conds.len() == 1 {
							conds.into_iter().next().unwrap()
						} else {
							quote!($(for c in conds join( && ) => ($c)))
						};
						branches.push(quote! {
							if ($cond_tok) {
								$(for b in binds join($['\r']) => $b)
								return $rtok;
							}
						});
					}
				}
				Ok(Val {
					tokens: quote! {
						(() => {
							const $scr_ident = $(sv.tokens);
							$(for b in branches join($['\r']) => $b)
							throw new Error("non-exhaustive match");
						})()
					},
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
				let ident = Self::var_ident(*var, "l");
				let actual_ty = if matches!(v.ty, IrType::Int(_) | IrType::Float(_)) {
					v.ty.clone()
				} else {
					ty.clone()
				};
				let prev = self.vars.clone();
				let saved_env = self.range_env.clone();
				if let IrType::Int(decl_r) = ty {
					self.range_env
						.set_var(*var, v_r.intersect(*decl_r).unwrap_or(v_r));
				} else if let IrType::Pds(id) = &actual_ty {
					self.range_env.set_pds_var(*var, *id);
				}
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
					},
				);
				let b = self.emit_expr(body)?;
				self.vars = prev;
				self.range_env = saved_env;
				let b_ty = b.ty.clone();
				Ok(Val {
					tokens: quote! {
						(() => {
							const $ident = $(v.tokens);
							return $(b.tokens);
						})()
					},
					ty: b_ty,
				})
			}
			IrExpr::Len(e) => {
				let is_real = self.is_real_bytes(e);
				let len_r = self.expr_range(expr);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size
					&& !is_real
					&& matches!(v.ty, IrType::Bytes | IrType::Bits)
				{
					return Ok(Val {
						tokens: v.tokens,
						ty: IrType::Int(len_r),
					});
				}
				let recv = js_atom(v.tokens);
				if matches!(v.ty, IrType::Bits) {
					return Ok(Val {
						tokens: quote!($recv.len),
						ty: IrType::Int(len_r),
					});
				}
				if self.is_map_type(&v.ty) {
					return Ok(Val {
						tokens: quote!($recv.size),
						ty: IrType::Int(len_r),
					});
				}
				Ok(Val {
					tokens: quote!($recv.length),
					ty: IrType::Int(len_r),
				})
			}
			IrExpr::Index { target, index } => {
				let tv = self.emit_expr(target)?;
				let idx_num = self.emit_js_number(index)?;
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(0),
						ty: IrType::U8,
					});
				}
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
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(Math.max(0, $(js_atom(e_num)) - $(js_atom(s_num)))),
						ty: tv.ty,
					});
				}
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
				if self.mode == Mode::Size && matches!(a.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(($(a.tokens) + $(b.tokens))),
						ty: IrType::Bytes,
					});
				}
				let ty = a.ty.clone();
				Ok(Val {
					tokens: quote! {
						((__a: Uint8Array, __b: Uint8Array) => {
							const __c = new Uint8Array(__a.length + __b.length);
							__c.set(__a, 0);
							__c.set(__b, __a.length);
							return __c;
						})($(a.tokens), $(b.tokens))
					},
					ty,
				})
			}
			IrExpr::StartsWith { bytes, prefix } => {
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				let pv = self.emit_expr(prefix)?;
				Ok(Val {
					tokens: quote! {
						((__b: Uint8Array, __p: Uint8Array) => {
							if (__b.length < __p.length) return false;
							for (let __i = 0; __i < __p.length; __i++) {
								if (__b[__i] !== __p[__i]) return false;
							}
							return true;
						})($(bv.tokens), $(pv.tokens))
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyNonZero(bytes) => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((__b) => __b !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				let m = format!("{mask:#x}");
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((__b) => (__b & $m) !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let bv = self.emit_expr(bytes)?;
				if self.mode == Mode::Size {
					return Ok(bv);
				}
				let idx_num = self.emit_js_number(index)?;
				let val_num = self.emit_js_number(val)?;
				Ok(Val {
					tokens: quote! {
						((__b: Uint8Array, __i: number, __v: number) => {
							const __c = __b.slice();
							__c[__i] = __v & 0xff;
							return __c;
						})($(bv.tokens), $idx_num, $val_num)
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
						(((__a: Uint8Array, __b: Uint8Array) => {
							const __n = Math.min(__a.length, __b.length);
							for (let __i = 0; __i < __n; __i++) {
								if (__a[__i] !== __b[__i]) return __a[__i] - __b[__i];
							}
							return __a.length - __b.length;
						})($(a.tokens), $(b.tokens)) $sym 0)
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::ZeroBytes(len) => {
				let l_num = self.emit_js_number(len)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: l_num,
						ty: IrType::Bytes,
					});
				}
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
					tokens: quote!($(js_atom(lv.tokens)).some((__x) => $eq(__x, $(iv.tokens)))),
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
					tokens: quote!($(js_atom(v.tokens)) !== null),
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
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($enc($(v.tokens)).length),
						ty: IrType::Bytes,
					});
				}
				Ok(Val {
					tokens: quote!($enc($(v.tokens))),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BitsToBytes(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(Math.ceil(($(v.tokens)) / 8)),
						ty: IrType::Bytes,
					});
				}
				Ok(Val {
					tokens: quote!(($(v.tokens)).bytes),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BytesToBits(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(($(v.tokens)) * 8),
						ty: IrType::Bits,
					});
				}
				Ok(Val {
					tokens: quote!(((__bs: Uint8Array) => ({ bytes: __bs, len: __bs.length * 8 }))($(v.tokens))),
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
						parts.push(quote!($rf: $val_tok));
					}
					quote!({ $(for p in parts join(, ) => $p) })
				}
			}
			ConstructKind::SparseRecord(entries) => {
				let ty_name = self.ctx.core.names.ty(resolved);
				let msg = self.fresh("msg");
				let msg_ref = &msg;
				let mut stmts = Vec::with_capacity(entries.len() + 2);
				stmts.push(quote!(const $msg_ref: Partial<$(&ty_name)> = {};));
				for (fname, fexpr) in entries {
					let Some(fshape) = sir.ty.find_sparse_field(fname) else {
						bail!(
							"sparse field {fname:?} not found on {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let v = self.emit_expr(fexpr)?;
					let vt = v.tokens;
					match fshape {
						SparseField::Direct {
							ty: fty,
							default: Some(def),
						} => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							let default_variant = match def {
								FieldDefault::Variant(v) => Some(v),
								FieldDefault::Zero => None,
							};
							let zero = self.ts_zero_default(fty, default_variant);
							stmts.push(quote! {
								{
									const __v = $vt;
									$msg_ref.$rf = __v !== null ? __v : $zero;
								}
							});
						}
						SparseField::Direct { default: None, .. }
						| SparseField::Optional { .. }
						| SparseField::Repeated { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							stmts.push(quote! {
								{
									const __v = $vt;
									if (__v !== null) {
										$msg_ref.$rf = __v;
									}
								}
							});
						}
						SparseField::Oneof { group, .. } => {
							let gf = self.ctx.core.names.field(resolved, group.as_str());
							let vname = self.ctx.core.names.variant(resolved, fname.as_str());
							stmts.push(quote! {
								{
									const __v = $vt;
									if (__v !== null) {
										$msg_ref.$gf = { kind: $(quoted(vname)), value: __v };
									}
								}
							});
						}
					}
				}
				stmts.push(quote!(return $msg_ref as $ty_name;));
				quote! {
					(() => {
						$(for s in stmts join($['\r']) => $s)
					})()
				}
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
							parts.push(quote!($fname: $tok));
						}
						quote!({ $(for p in parts join(, ) => $p) })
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
				self.finish_list_construct(&sir, v.tokens)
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

	fn ts_zero_default(&self, ty: TypeId, default_variant: Option<&Ident>) -> js::Tokens {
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
				Ok(quote!($(js_atom(v.tokens)) === null))
			}
			IrExpr::And(a, b) => {
				match (
					self.range_env
						.eval_bool(a, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(b, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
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
			_ => {
				let c = self.emit_expr(expr)?;
				Ok(quote!(!$(js_atom(c.tokens))))
			}
		}
	}

	pub(super) fn bytes_len_in_size(&self, v: Val) -> js::Tokens {
		match &v.ty {
			IrType::Bytes | IrType::Bits => v.tokens,
			_ => quote!($(js_atom(v.tokens)).length),
		}
	}
}
