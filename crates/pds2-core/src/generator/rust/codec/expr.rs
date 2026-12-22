use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::{BinOp, Ident};
use crate::codec::{
	Block, ConstructKind, FloatTy, IntBinOp, IntRange, IrConst, IrExpr, IrPattern, IrType,
	can_negate_cleanly, const_int_of, is_logic_operand, negate_cmp,
};
use crate::generator::common::{resolve_alias, scalar_of};
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::Scalar;
use crate::struct_ir::{SparseField, StructIr, SumRepr, Type as StructType};

use super::{Mode, RustEmitter, RustInt, Val, VarInfo, cmp_sym, rust_atom, rust_bin, rust_block, rust_recv};

impl<'c, 'a> RustEmitter<'c, 'a> {
	pub(super) fn emit_const(&self, c: &IrConst) -> Result<Val> {
		Ok(match c {
			IrConst::Int(n) => {
				let ri = RustInt::from_range(IntRange::exact(*n));
				Val {
					tokens: Self::emit_int_lit(*n, ri, false),
					ty: IrType::Int(ri.range()),
					is_ref: false,
				}
			}
			IrConst::Float(f) => Val {
				tokens: quote!($(format!("{f:?}f64"))),
				ty: IrType::Float(FloatTy::F64),
				is_ref: false,
			},
			IrConst::Bool(b) => Val {
				tokens: quote!($(b.to_string())),
				ty: IrType::Bool,
				is_ref: false,
			},
			IrConst::Bytes(bs) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bs.len().to_string())usize),
						ty: IrType::Bytes,
						is_ref: false,
					}
				} else {
					let elems: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
					Val {
						tokens: quote!(vec![$(for e in elems join(, ) => $e)]),
						ty: IrType::Bytes,
						is_ref: false,
					}
				}
			}
			IrConst::Bits(bits) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bits.len().to_string())usize),
						ty: IrType::Bits,
						is_ref: false,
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
						bytes.push(format!("{b}u8"));
					}
					Val {
						tokens: quote!((vec![$(for e in bytes join(, ) => $e)], $(bits.len().to_string())usize)),
						ty: IrType::Bits,
						is_ref: false,
					}
				}
			}
			IrConst::String(s) => Val {
				tokens: quote!(String::from($(quoted(s.as_str())))),
				ty: IrType::String,
				is_ref: false,
			},
			IrConst::Discriminant(n) => Val {
				tokens: quote!($(quoted(n.as_str()))),
				ty: IrType::String,
				is_ref: false,
			},
			IrConst::None(t) => Val {
				tokens: quote!(None::<$(self.rust_ty(t))>),
				ty: IrType::Option(Box::new(t.clone())),
				is_ref: false,
			},
			IrConst::EmptyList(t) => Val {
				tokens: quote!(Vec::<$(self.rust_ty(t))>::new()),
				ty: IrType::List(Box::new(t.clone())),
				is_ref: false,
			},
			IrConst::Unit => Val {
				tokens: quote!(()),
				ty: IrType::Unit,
				is_ref: false,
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
					is_ref: false,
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
				if !info.is_ref
					&& !self.tuple_of_refs.contains(v)
					&& self.multi_use_vars.contains(v)
					&& (!self.is_copy_ir(&info.ty) || self.real_bytes_vars.contains(v))
				{
					return Ok(Val {
						tokens: quote!(&$(info.ident.as_str())),
						ty: info.ty.clone(),
						is_ref: true,
					});
				}
				Ok(Val {
					tokens: quote!($(info.ident.as_str())),
					ty: info.ty.clone(),
					is_ref: info.is_ref,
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
				let ty = if param_ty.is_valid() {
					IrType::Pds(param_ty)
				} else {
					IrType::Int(IntRange::U63)
				};
				if !param_ty.is_valid() {
					return Ok(Val {
						tokens: quote!((*args.$arg_ident as u64)),
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!(args.$arg_ident),
					ty,
					is_ref: true,
				})
			}
			IrExpr::SelfVal => Ok(Val {
				tokens: quote!(_0),
				ty: IrType::Pds(self.ctx.core.id),
				is_ref: true,
			}),
			IrExpr::Const(c) => self.emit_const(c),
			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind),
			IrExpr::Number { ty, val } => {
				if !ty.is_valid() {
					let v = self.emit_expr(val)?;
					let v_ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty: v_ty,
						is_ref: false,
					});
				}
				let resolved = self.unwrap_transparent(*ty);
				let inner = match self.struct_ir(resolved).ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(val)?;
						let owned = rust_bin(self.as_owned(v)?);
						quote!($owned != 0)
					}
					Some(s) if RustInt::from_scalar(s).is_some() => {
						let target = RustInt::from_scalar(s).unwrap();
						self.emit_int_as(val, target, false)?
					}
					_ => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						let rty = self.ctx.core.names.ty(resolved);
						quote!($owned as $rty)
					}
				};
				let tokens = self.wrap_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::FloatVal { ty, val } => {
				let resolved = self.unwrap_transparent(*ty);
				let inner = match scalar_of(self.ctx.core.types, resolved) {
					Some(Scalar::F32) => self.emit_float_as(val, FloatTy::F32)?,
					Some(Scalar::F64) => self.emit_float_as(val, FloatTy::F64)?,
					_ => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						let rty = self.ctx.core.names.ty(resolved);
						quote!($owned as $rty)
					}
				};
				let tokens = self.wrap_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::StringVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::BytesVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::BoolVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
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
				let boxed = self.ctx.core.names.boxed(resolved, field);
				let bt = rust_atom(bv.tokens);
				if bv.is_ref {
					if !boxed && self.is_copy_ir(&IrType::Pds(fty)) {
						Ok(Val {
							tokens: quote!($bt.$fname),
							ty: IrType::Pds(fty),
							is_ref: false,
						})
					} else {
						let tok = if boxed {
							quote!(&*$bt.$fname)
						} else {
							quote!(&$bt.$fname)
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Pds(fty),
							is_ref: true,
						})
					}
				} else {
					let tok = if boxed {
						quote!(*$bt.$fname)
					} else {
						quote!($bt.$fname)
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::Pds(fty),
						is_ref: false,
					})
				}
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
				let bt = rust_recv(bv.tokens);
				let boxed = self.ctx.core.names.boxed(resolved, field);
				match fshape {
					SparseField::Direct { ty: fty, .. } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						let tok = if boxed {
							quote!(Some(&*$bt.$rf))
						} else {
							quote!(Some(&$bt.$rf))
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
							is_ref: true,
						})
					}
					SparseField::Optional { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						let tok = if boxed {
							quote!($bt.$rf.as_deref())
						} else {
							quote!($bt.$rf.as_ref())
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
							is_ref: true,
						})
					}
					SparseField::Repeated { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!(Some(&$bt.$rf)),
							ty: IrType::Option(Box::new(IrType::List(Box::new(IrType::Pds(
								fty,
							))))),
							is_ref: true,
						})
					}
					SparseField::Oneof { group, ty: fty } => {
						let gf = self.ctx.core.names.field(resolved, group.as_str());
						let gty = self.ctx.core.names.item(
							resolved,
							&self.ctx.core.names.member_type(resolved, group.as_str()),
						);
						let vname = self.ctx.core.names.variant(resolved, field.as_str());
						let inner = if boxed { quote!(&**__v) } else { quote!(__v) };
						Ok(Val {
							tokens: quote!(match &$bt.$gf { Some($gty::$vname(__v)) => Some($inner), _ => None }),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
							is_ref: true,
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
				// Prefer calling the declared `virtual_<name>(&base)` helper when present (clean & fast),
				// falling back to lowering `body` directly.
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
					let b_ref = self.as_ref(bv);
					let vfn = self
						.ctx
						.core
						.names
						.item(resolved, &format!("virtual_{}", name.as_str()));
					return Ok(Val {
						tokens: quote!($vfn($b_ref)),
						ty: IrType::Pds(vty),
						is_ref: false,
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
					is_ref: v.is_ref,
				})
			}
			IrExpr::AsInt(e) => {
				let v = self.emit_expr(e)?;
				if matches!(v.ty, IrType::Int(_)) {
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				if matches!(v.ty, IrType::Bool) {
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: quote!(($owned) as u8),
						ty: IrType::Int(IntRange::U8),
						is_ref: false,
					});
				}
				let inner = self.unwrap_nominal_val(v);
				let scalar = match inner.ty {
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(id);
						self.struct_ir(unwrapped)
							.ty
							.as_scalar()
							.or_else(|| scalar_of(self.ctx.core.types, unwrapped))
					}
					_ => None,
				};
				let owned = self.as_owned(inner)?;
				match scalar {
					Some(Scalar::Bool) => Ok(Val {
						tokens: quote!(($owned) as u8),
						ty: IrType::Int(IntRange::U8),
						is_ref: false,
					}),
					Some(s) if RustInt::from_scalar(s).is_some() => {
						let ri = RustInt::from_scalar(s).unwrap();
						Ok(Val {
							tokens: owned,
							ty: IrType::Int(ri.range()),
							is_ref: false,
						})
					}
					_ => Ok(Val {
						tokens: quote!(($owned) as i128),
						ty: IrType::INT,
						is_ref: false,
					}),
				}
			}
			IrExpr::AsFloat(e) => {
				let v = self.emit_expr(e)?;
				if matches!(v.ty, IrType::Float(_)) {
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				let inner = self.unwrap_nominal_val(v);
				let scalar = match inner.ty {
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(id);
						self.struct_ir(unwrapped)
							.ty
							.as_scalar()
							.or_else(|| scalar_of(self.ctx.core.types, unwrapped))
					}
					_ => None,
				};
				let owned = self.as_owned(inner)?;
				match scalar {
					Some(Scalar::F32) => Ok(Val {
						tokens: owned,
						ty: IrType::Float(FloatTy::F32),
						is_ref: false,
					}),
					Some(Scalar::F64) => Ok(Val {
						tokens: owned,
						ty: IrType::Float(FloatTy::F64),
						is_ref: false,
					}),
					_ => Ok(Val {
						tokens: quote!(($owned) as f64),
						ty: IrType::Float(FloatTy::F64),
						is_ref: false,
					}),
				}
			}
			IrExpr::AsBool(e) => {
				let v = self.emit_expr(e)?;
				let inner = self.unwrap_nominal_val(v);
				let owned = self.as_owned(inner)?;
				Ok(Val {
					tokens: owned,
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AsBytes(e) => {
				let is_real = self.is_real_bytes(e);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size && !is_real {
					let len = self.bytes_len_in_size(v)?;
					return Ok(Val {
						tokens: len,
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				match &v.ty {
					IrType::Bytes => Ok(v),
					IrType::String => {
						let r = self.as_ref(v);
						Ok(Val {
							tokens: quote!(($r).as_bytes().to_vec()),
							ty: IrType::Bytes,
							is_ref: false,
						})
					}
					IrType::Pds(id) if id.is_valid() => {
						let id = *id;
						let inner = self.unwrap_nominal_val(v);
						match self
							.struct_ir(resolve_alias(self.ctx.core.types, id))
							.ty
							.as_scalar()
						{
							Some(Scalar::String) => {
								let r = self.as_ref(inner);
								Ok(Val {
									tokens: quote!(($r).as_bytes().to_vec()),
									ty: IrType::Bytes,
									is_ref: false,
								})
							}
							_ => Ok(Val {
								tokens: inner.tokens,
								ty: IrType::Bytes,
								is_ref: inner.is_ref,
							}),
						}
					}
					_ => Ok(v),
				}
			}
			IrExpr::AsString(e) => {
				let v = self.emit_expr(e)?;
				let inner = self.unwrap_nominal_val(v);
				Ok(Val {
					tokens: inner.tokens,
					ty: IrType::String,
					is_ref: inner.is_ref,
				})
			}
			IrExpr::AsList(e) => {
				let v = self.emit_expr(e)?;
				Ok(v)
			}
			IrExpr::WrapScalar { val, scalar } => {
				let target = RustInt::from_scalar(*scalar).unwrap_or(RustInt::U8);
				if let IrExpr::IntBin {
					op: op @ (IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul),
					lhs,
					rhs,
				} = val.as_ref()
				{
					let ao = rust_atom(self.emit_int_as(lhs, target, false)?);
					let bo = self.emit_int_as(rhs, target, true)?;
					let tok = match op {
						IntBinOp::Add => quote!($ao.wrapping_add($bo)),
						IntBinOp::Sub => quote!($ao.wrapping_sub($bo)),
						IntBinOp::Mul => quote!($ao.wrapping_mul($bo)),
						_ => unreachable!(),
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let tok = self.emit_int_as(val, target, false)?;
				Ok(Val {
					tokens: tok,
					ty: IrType::Int(target.range()),
					is_ref: false,
				})
			}
			IrExpr::Coerce { val, ty } => {
				if ty.is_valid()
					&& let Some(n) = const_int_of(val)
					&& let Some(ds) = scalar_of(self.ctx.core.types, self.unwrap_transparent(*ty))
					&& let Some(dst_ri) = RustInt::from_scalar(ds)
					&& dst_ri.range().contains(n)
				{
					let lit = Self::emit_int_lit(n, dst_ri, false);
					return Ok(Val {
						tokens: self.wrap_nominal(*ty, lit),
						ty: IrType::Pds(*ty),
						is_ref: false,
					});
				}
				let v = self.emit_expr(val)?;
				self.coerce_rust_val(v, *ty)
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ft = match (&a.ty, &b.ty) {
					(IrType::Float(FloatTy::F32), IrType::Float(FloatTy::F32)) => FloatTy::F32,
					_ => FloatTy::F64,
				};
				let ao = if a.ty == IrType::Float(ft) {
					self.as_owned(a)?
				} else {
					let o = self.as_owned(a)?;
					quote!(($o) as f64)
				};
				let bo = if b.ty == IrType::Float(ft) {
					self.as_owned(b)?
				} else {
					let o = self.as_owned(b)?;
					quote!(($o) as f64)
				};
				let sym = match op {
					BinOp::Add => "+",
					BinOp::Sub => "-",
					BinOp::Mul => "*",
					BinOp::Div => "/",
					BinOp::Rem => "%",
					_ => bail!("unsupported float binop {op:?}"),
				};
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Float(ft),
					is_ref: false,
				})
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ft = match (&a.ty, &b.ty) {
					(IrType::Float(FloatTy::F32), IrType::Float(FloatTy::F32)) => FloatTy::F32,
					_ => FloatTy::F64,
				};
				let ao = if a.ty == IrType::Float(ft) {
					self.as_owned(a)?
				} else {
					let o = self.as_owned(a)?;
					quote!($(rust_atom(o)) as f64)
				};
				let bo = if b.ty == IrType::Float(ft) {
					self.as_owned(b)?
				} else {
					let o = self.as_owned(b)?;
					quote!($(rust_atom(o)) as f64)
				};
				let sym = cmp_sym(*op);
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::FloatToInt(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!($(rust_atom(owned)).trunc() as i128),
					ty: IrType::INT,
					is_ref: false,
				})
			}
			IrExpr::IntToFloat(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!($(rust_atom(owned)) as f64),
					ty: IrType::Float(FloatTy::F64),
					is_ref: false,
				})
			}
			IrExpr::IntBin { op, lhs, rhs } => {
				let lr = self.expr_range(lhs);
				let rr = self.expr_range(rhs);
				let res_r = self.expr_range(expr);
				match op {
					IntBinOp::NextMultipleOf | IntBinOp::DivCeil => {
						let method = match op {
							IntBinOp::NextMultipleOf => "next_multiple_of",
							IntBinOp::DivCeil => "div_ceil",
							_ => unreachable!(),
						};
						let combined = lr.union(rr).union(res_r);
						if combined.min >= 0
							&& let Some(op_ty) = RustInt::from_unsigned_range(combined)
						{
							let ao = rust_atom(self.emit_int_as(lhs, op_ty, false)?);
							let bo = self.emit_int_as(rhs, op_ty, true)?;
							Ok(Val {
								tokens: quote!($ao.$method($bo)),
								ty: IrType::Int(op_ty.range()),
								is_ref: false,
							})
						} else {
							let ao = rust_atom(self.emit_int_as(lhs, RustInt::I128, false)?);
							let bo = rust_atom(self.emit_int_as(rhs, RustInt::I128, false)?);
							Ok(Val {
								tokens: quote!(($ao as u128).$method($bo as u128) as i128),
								ty: IrType::INT,
								is_ref: false,
							})
						}
					}
					IntBinOp::Shl | IntBinOp::Shr => {
						let base_ty = RustInt::from_range(lr.union(res_r));
						let op_ty = base_ty.widen_for_shift(rr.max.max(0));
						let ao = rust_bin(self.emit_int_as(lhs, op_ty, false)?);
						let bo = if let Some(n) = const_int_of(rhs)
							&& n >= 0
						{
							quote!($(n.to_string()))
						} else {
							let bv = self.emit_expr(rhs)?;
							match Self::val_rust_int(&bv) {
								Some(RustInt::U8 | RustInt::U16 | RustInt::U32) => {
									rust_bin(self.as_owned(bv)?)
								}
								_ => rust_bin(self.cast_val_to_int(bv, RustInt::U32)?),
							}
						};
						let sym = match op {
							IntBinOp::Shl => "<<",
							IntBinOp::Shr => ">>",
							_ => unreachable!(),
						};
						Ok(Val {
							tokens: quote!($ao $sym $bo),
							ty: IrType::Int(op_ty.range()),
							is_ref: false,
						})
					}
					IntBinOp::Add
					| IntBinOp::Sub
					| IntBinOp::Mul
					| IntBinOp::Div
					| IntBinOp::Rem
					| IntBinOp::BitAnd
					| IntBinOp::BitOr
					| IntBinOp::BitXor => {
						let op_ty = RustInt::from_range(lr.union(rr).union(res_r));
						let lhs_const = const_int_of(lhs).is_some();
						let rhs_const = const_int_of(rhs).is_some();
						let use_wrapping = op_ty == RustInt::I128
							&& matches!(op, IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul);
						let (lhs_unsuffixed, rhs_unsuffixed) = if use_wrapping {
							(false, true)
						} else if !lhs_const && rhs_const {
							(false, true)
						} else if lhs_const && !rhs_const {
							(true, false)
						} else {
							(false, true)
						};
						let ao = self.emit_int_as(lhs, op_ty, lhs_unsuffixed)?;
						let bo = self.emit_int_as(rhs, op_ty, rhs_unsuffixed)?;
						let tok = if use_wrapping {
							let ao = rust_atom(ao);
							match op {
								IntBinOp::Add => quote!($ao.wrapping_add($bo)),
								IntBinOp::Sub => quote!($ao.wrapping_sub($bo)),
								IntBinOp::Mul => quote!($ao.wrapping_mul($bo)),
								_ => unreachable!(),
							}
						} else {
							let sym = match op {
								IntBinOp::Add => "+",
								IntBinOp::Sub => "-",
								IntBinOp::Mul => "*",
								IntBinOp::Div => "/",
								IntBinOp::Rem => "%",
								IntBinOp::BitAnd => "&",
								IntBinOp::BitOr => "|",
								IntBinOp::BitXor => "^",
								_ => unreachable!(),
							};
							quote!($(rust_bin(ao)) $sym $(rust_bin(bo)))
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(op_ty.range()),
							is_ref: false,
						})
					}
				}
			}
			IrExpr::IntNeg(e) => {
				let res_r = self.expr_range(expr);
				let op_ty = RustInt::from_range(res_r);
				let owned = rust_atom(self.emit_int_as(e, op_ty, false)?);
				let tok = if op_ty == RustInt::I128 {
					quote!($owned.wrapping_neg())
				} else {
					quote!(-$owned)
				};
				Ok(Val {
					tokens: tok,
					ty: IrType::Int(op_ty.range()),
					is_ref: false,
				})
			}
			IrExpr::SignExtend { val, bits } => {
				let target_r = IntRange::signed_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					let v = self.emit_expr(val)?;
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				let target = RustInt::from_range(target_r);
				if *bits == target.bit_width() {
					let tok = self.emit_int_as(val, target, false)?;
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let owned = rust_bin(self.emit_int_as(val, target, false)?);
				let shift = target.bit_width().saturating_sub(*bits);
				Ok(Val {
					tokens: quote!(($owned << $(shift.to_string())) >> $(shift.to_string())),
					ty: IrType::Int(target.range()),
					is_ref: false,
				})
			}
			IrExpr::MaskBits { val, bits } => {
				let target_r = IntRange::unsigned_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					let v = self.emit_expr(val)?;
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				// Fuse `MaskBits(Shl(lhs, rhs), 64)` when `rhs` is in `0..=63`:
				// Rust `u64 << rhs` naturally truncates bits >= 64 without needing `i128`.
				if *bits == 64
					&& let IrExpr::IntBin {
						op: IntBinOp::Shl,
						lhs,
						rhs,
					} = val.as_ref()
				{
					let rr = self.expr_range(rhs);
					if rr.min >= 0 && rr.max < 64 {
						let ao = rust_bin(self.emit_int_as(lhs, RustInt::U64, false)?);
						let bo = if let Some(n) = const_int_of(rhs) {
							quote!($(n.to_string()))
						} else {
							let bv = self.emit_expr(rhs)?;
							match Self::val_rust_int(&bv) {
								Some(RustInt::U8 | RustInt::U16 | RustInt::U32) => {
									rust_bin(self.as_owned(bv)?)
								}
								_ => rust_bin(self.cast_val_to_int(bv, RustInt::U32)?),
							}
						};
						return Ok(Val {
							tokens: quote!($ao << $bo),
							ty: IrType::Int(IntRange::U64),
							is_ref: false,
						});
					}
				}
				if matches!(*bits, 8 | 16 | 32 | 64) {
					let target = RustInt::from_range(target_r);
					let tok = self.emit_int_as(val, target, false)?;
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				if *bits < 64 {
					let target = RustInt::from_range(target_r);
					let owned = rust_bin(self.emit_int_as(val, target, false)?);
					let mask = (1u64 << *bits) - 1;
					return Ok(Val {
						tokens: quote!($owned & $(format!("{mask:#x}"))),
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let v = self.emit_expr(val)?;
				let owned = rust_atom(self.as_owned(v)?);
				let mask = if *bits >= 128 {
					u128::MAX
				} else {
					(1u128 << *bits) - 1
				};
				Ok(Val {
					tokens: quote!((($owned as u128) & $(format!("{mask:#x}u128"))) as i128),
					ty: IrType::INT,
					is_ref: false,
				})
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let sym = cmp_sym(*op);
				let (ao, bo) = match (const_int_of(lhs), const_int_of(rhs)) {
					(None, Some(rc)) => {
						let a = self.emit_expr(lhs)?;
						let a_ri = Self::val_rust_int(&a).unwrap_or(RustInt::I128);
						if a_ri.range().contains(rc) {
							(self.as_owned(a)?, Self::emit_int_lit(rc, a_ri, true))
						} else {
							let common =
								RustInt::common(a_ri, RustInt::from_range(IntRange::exact(rc)));
							(
								self.cast_val_to_int(a, common)?,
								Self::emit_int_lit(rc, common, true),
							)
						}
					}
					(Some(lc), None) => {
						let b = self.emit_expr(rhs)?;
						let b_ri = Self::val_rust_int(&b).unwrap_or(RustInt::I128);
						if b_ri.range().contains(lc) {
							(Self::emit_int_lit(lc, b_ri, true), self.as_owned(b)?)
						} else {
							let common =
								RustInt::common(RustInt::from_range(IntRange::exact(lc)), b_ri);
							(
								Self::emit_int_lit(lc, common, true),
								self.cast_val_to_int(b, common)?,
							)
						}
					}
					_ => {
						let a = self.emit_expr(lhs)?;
						let b = self.emit_expr(rhs)?;
						let a_ri = Self::val_rust_int(&a).unwrap_or(RustInt::I128);
						let b_ri = Self::val_rust_int(&b).unwrap_or(RustInt::I128);
						let common = RustInt::common(a_ri, b_ri);
						(
							self.cast_val_to_int(a, common)?,
							self.cast_val_to_int(b, common)?,
						)
					}
				};
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Eq(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ar = self.as_ref(a);
				let br = self.as_ref(b);
				Ok(Val {
					tokens: quote!($ar == $br),
					ty: IrType::Bool,
					is_ref: false,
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
				let ao = self.as_owned(a)?;
				let bo = self.as_owned(b)?;
				let ao = if is_logic_operand(lhs) {
					ao
				} else {
					rust_bin(ao)
				};
				let bo = if is_logic_operand(rhs) {
					bo
				} else {
					rust_bin(bo)
				};
				Ok(Val {
					tokens: quote!($ao && $bo),
					ty: IrType::Bool,
					is_ref: false,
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
				let ao = self.as_owned(a)?;
				let bo = self.as_owned(b)?;
				let ao = if is_logic_operand(lhs) {
					ao
				} else {
					rust_bin(ao)
				};
				let bo = if is_logic_operand(rhs) {
					bo
				} else {
					rust_bin(bo)
				};
				Ok(Val {
					tokens: quote!($ao || $bo),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Not(e) => {
				let v = self.emit_expr(e)?;
				let owned = rust_atom(self.as_owned(v)?);
				Ok(Val {
					tokens: quote!(!$owned),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				let c = self.emit_expr(cond)?;
				let co = self.as_owned(c)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let t = self.emit_expr(then_val)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let e = self.emit_expr(else_val)?;
				self.range_env = saved_env;
				let (ty, to, eo) = match (Self::val_rust_int(&t), Self::val_rust_int(&e)) {
					(Some(ti), Some(ei)) => {
						let target = RustInt::common(ti, ei);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(t, target)?,
							self.cast_val_to_int(e, target)?,
						)
					}
					_ => (t.ty.clone(), self.as_owned(t)?, self.as_owned(e)?),
				};
				Ok(Val {
					tokens: quote!(if $co { $to } else { $eo }),
					ty,
					is_ref: false,
				})
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let blk_arms: Vec<(IrPattern, Block)> = arms
					.iter()
					.map(|(p, e)| (p.clone(), Block::ret(e.clone())))
					.collect();
				self.emit_match_expr(scrutinee, &blk_arms, None)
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
				let is_ref = v.is_ref;
				let actual_ty = if matches!(v.ty, IrType::Int(_) | IrType::Float(_)) {
					v.ty.clone()
				} else {
					ty.clone()
				};
				let vt = v.tokens;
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
						is_ref,
					},
				);
				let b = self.emit_expr(body)?;
				let b_ty = b.ty.clone();
				let bo = self.as_owned(b)?;
				self.vars = prev;
				self.range_env = saved_env;
				Ok(Val {
					tokens: rust_block(quote! {
						let $ident = $vt;
						$bo
					}),
					ty: b_ty,
					is_ref: false,
				})
			}
			IrExpr::Len(e) => {
				let is_real = self.is_real_bytes(e);
				let len_r = self.expr_range(expr);
				let ri = RustInt::from_range(len_r);
				let rname = ri.name();
				let (recv, v_ty) = self.emit_recv(e)?;
				if self.mode == Mode::Size
					&& !is_real
					&& matches!(v_ty, IrType::Bytes | IrType::Bits)
				{
					return Ok(Val {
						tokens: quote!($recv as $rname),
						ty: IrType::Int(ri.range()),
						is_ref: false,
					});
				}
				if matches!(v_ty, IrType::Bits) {
					return Ok(Val {
						tokens: quote!($recv.1 as $rname),
						ty: IrType::Int(ri.range()),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($recv.len() as $rname),
					ty: IrType::Int(ri.range()),
					is_ref: false,
				})
			}
			IrExpr::Index { target, index } => {
				let (recv, tv_ty) = self.emit_recv(target)?;
				let idx_usize = self.emit_usize_len(index, false)?;
				if self.mode == Mode::Size && matches!(tv_ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(0u8),
						ty: IrType::U8,
						is_ref: false,
					});
				}
				match &tv_ty {
					IrType::Bytes => Ok(Val {
						tokens: quote!($recv[$idx_usize]),
						ty: IrType::U8,
						is_ref: false,
					}),
					IrType::List(inner) => {
						let elem_ty = (**inner).clone();
						Ok(Val {
							tokens: quote!(&$recv[$idx_usize]),
							ty: elem_ty,
							is_ref: true,
						})
					}
					_ => Ok(Val {
						tokens: quote!(&$recv[$idx_usize]),
						ty: IrType::Unit,
						is_ref: true,
					}),
				}
			}
			IrExpr::Slice { target, start, end } => {
				let tv = self.emit_expr(target)?;
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					let sv = self.emit_expr(start)?;
					let ev = self.emit_expr(end)?;
					let common = RustInt::common(
						Self::val_rust_int(&sv).unwrap_or(RustInt::U64),
						Self::val_rust_int(&ev).unwrap_or(RustInt::U64),
					);
					let so = self.cast_val_to_int(sv, common)?;
					let eo = rust_atom(self.cast_val_to_int(ev, common)?);
					let tok = if common.is_signed() {
						quote!($eo.saturating_sub($so).max(0) as usize)
					} else {
						quote!($eo.saturating_sub($so) as usize)
					};
					return Ok(Val {
						tokens: tok,
						ty: tv.ty,
						is_ref: false,
					});
				}
				let s_usize = self.emit_usize_len(start, false)?;
				let e_usize = self.emit_usize_len(end, false)?;
				let ty = tv.ty.clone();
				let r = rust_atom(tv.tokens);
				Ok(Val {
					tokens: quote!($r[$s_usize..$e_usize].to_vec()),
					ty,
					is_ref: false,
				})
			}
			IrExpr::Concat(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				if self.mode == Mode::Size && matches!(a.ty, IrType::Bytes | IrType::Bits) {
					let ao = self.as_owned(a)?;
					let bo = self.as_owned(b)?;
					return Ok(Val {
						tokens: quote!(($ao + $bo)),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				let ty = a.ty.clone();
				let ao = self.as_owned(a)?;
				let br = self.as_ref(b);
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __c = $ao;
						__c.extend_from_slice($br);
						__c
					}),
					ty,
					is_ref: false,
				})
			}
			IrExpr::StartsWith { bytes, prefix } => {
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				let pv = self.emit_expr(prefix)?;
				let pr = self.as_ref(pv);
				Ok(Val {
					tokens: quote!($br.starts_with($pr)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AnyNonZero(bytes) => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				Ok(Val {
					tokens: quote!($br.iter().any(|&__b| __b != 0)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				let m = format!("{mask:#x}u8");
				Ok(Val {
					tokens: quote!($br.iter().any(|&__b| (__b & $m) != 0)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let bv = self.emit_expr(bytes)?;
				if self.mode == Mode::Size {
					return Ok(bv);
				}
				let bo = self.as_owned(bv)?;
				let idx_usize = self.emit_usize_len(index, false)?;
				let vo = self.emit_int_as(val, RustInt::U8, false)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __b = $bo;
						__b[$idx_usize] = $vo;
						__b
					}),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let (ar, _) = self.emit_recv(lhs)?;
				let (br, _) = self.emit_recv(rhs)?;
				let sym = cmp_sym(*op);
				Ok(Val {
					tokens: quote!($ar.as_slice() $sym $br.as_slice()),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::ZeroBytes(len) => {
				if self.mode == Mode::Size {
					let l_usize = self.emit_usize_len(len, false)?;
					return Ok(Val {
						tokens: l_usize,
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				let l_usize = self.emit_usize_len(len, true)?;
				Ok(Val {
					tokens: quote!(vec![0u8; $l_usize]),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::MakeList { elem_ty, items } => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					toks.push(self.as_owned(iv)?);
				}
				Ok(Val {
					tokens: quote!(vec![$(for t in toks join(, ) => $t)]),
					ty: IrType::List(Box::new(elem_ty.clone())),
					is_ref: false,
				})
			}
			IrExpr::ListPush { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let ty = lv.ty.clone();
				let lo = self.as_owned(lv)?;
				let io = self.as_owned(iv)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __l = $lo;
						__l.push($io);
						__l
					}),
					ty,
					is_ref: false,
				})
			}
			IrExpr::ListContains { list, item } => {
				let (lr, _) = self.emit_recv(list)?;
				let iv = self.emit_expr(item)?;
				let ir = self.as_ref(iv);
				Ok(Val {
					tokens: quote!($lr.contains($ir)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Tuple(items) => {
				let mut toks = Vec::with_capacity(items.len());
				let mut tys = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					tys.push(iv.ty.clone());
					toks.push(self.as_owned(iv)?);
				}
				let tokens = match toks.len() {
					0 => quote!(()),
					1 => quote!(($(toks.into_iter().next().unwrap()),)),
					_ => quote!(($(for t in toks join(, ) => $t))),
				};
				Ok(Val {
					tokens,
					ty: IrType::Tuple(tys),
					is_ref: false,
				})
			}
			IrExpr::TupleGet { tuple, index } => {
				let is_tor =
					matches!(tuple.as_ref(), IrExpr::Var(v) if self.tuple_of_refs.contains(v));
				let tv = self.emit_expr(tuple)?;
				let elem_ty = match &tv.ty {
					IrType::Tuple(ts) => ts.get(*index).cloned().unwrap_or(IrType::Unit),
					_ => IrType::Unit,
				};
				let tt = rust_recv(tv.tokens);
				let idx = index.to_string();
				if is_tor {
					Ok(Val {
						tokens: quote!($tt.$idx),
						ty: elem_ty,
						is_ref: true,
					})
				} else if tv.is_ref {
					if self.is_copy_ir(&elem_ty) {
						Ok(Val {
							tokens: quote!($tt.$idx),
							ty: elem_ty,
							is_ref: false,
						})
					} else {
						Ok(Val {
							tokens: quote!(&$tt.$idx),
							ty: elem_ty,
							is_ref: true,
						})
					}
				} else {
					Ok(Val {
						tokens: quote!($tt.$idx),
						ty: elem_ty,
						is_ref: false,
					})
				}
			}
			IrExpr::Some(e) => {
				let v = self.emit_expr(e)?;
				let ty = IrType::Option(Box::new(v.ty.clone()));
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!(Some($owned)),
					ty,
					is_ref: false,
				})
			}
			IrExpr::IsSome(e) => {
				let (r, _) = self.emit_recv(e)?;
				Ok(Val {
					tokens: quote!($r.is_some()),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::UnwrapOr { opt, default } => {
				let ov = self.emit_expr(opt)?;
				let dv = self.emit_expr(default)?;
				let ty = dv.ty.clone();
				let oo = rust_atom(self.as_owned(ov)?);
				let do_ = self.as_owned(dv)?;
				Ok(Val {
					tokens: quote!($oo.unwrap_or_else(|| $do_)),
					ty,
					is_ref: false,
				})
			}
			IrExpr::Utf8Encode(e) => {
				let (r, _) = self.emit_recv(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($r.len()),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($r.as_bytes().to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BitsToBytes(e) => {
				let v = self.emit_expr(e)?;
				let o = rust_atom(self.as_owned(v)?);
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($o.div_ceil(8)),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($o.0),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BytesToBits(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let o = rust_bin(self.as_owned(v)?);
					return Ok(Val {
						tokens: quote!($o * 8),
						ty: IrType::Bits,
						is_ref: false,
					});
				}
				let o = self.as_owned(v)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let __bs = $o;
						let __blen = __bs.len() * 8;
						(__bs, __blen)
					}),
					ty: IrType::Bits,
					is_ref: false,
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
					let v = self.emit_expr(e)?;
					let v_ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty: v_ty,
						is_ref: false,
					});
				}
				match sir.ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(e)?;
						let owned = rust_bin(self.as_owned(v)?);
						quote!($owned != 0)
					}
					Some(s) if RustInt::from_scalar(s).is_some() => {
						let target = RustInt::from_scalar(s).unwrap();
						self.emit_int_as(e, target, false)?
					}
					Some(Scalar::F32) => self.emit_float_as(e, FloatTy::F32)?,
					Some(Scalar::F64) => self.emit_float_as(e, FloatTy::F64)?,
					_ => {
						let v = self.emit_expr(e)?;
						self.as_owned(v)?
					}
				}
			}
			ConstructKind::Wrap(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				if let Some((_, slot)) = sir.ty.as_option_ref() {
					let slot_ident = Ident::new(slot);
					let wrapped = self.ctx.core.names.slot_new(resolved, &slot_ident, owned);
					quote!(Some($wrapped))
				} else {
					owned
				}
			}
			ConstructKind::Record(fields) => {
				if sir.is_unit() {
					quote!(())
				} else {
					let ty_path = self.ctx.core.names.item(resolved, "Ty");
					let mut parts = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						let owned = self.as_owned(v)?;
						let val_tok = self.ctx.core.names.slot_new(resolved, fname, owned);
						let rf = self.ctx.core.names.field(resolved, fname.as_str());
						parts.push(quote!($rf: $val_tok));
					}
					quote!($ty_path { $(for p in parts join(, ) => $p) })
				}
			}
			ConstructKind::SparseRecord(entries) => {
				let ty_path = self.ctx.core.names.item(resolved, "Ty");
				let msg = self.fresh("msg");
				let msg_ref = &msg;
				let mut stmts = Vec::with_capacity(entries.len() + 2);
				stmts.push(quote!(let mut $msg_ref = $ty_path::default();));
				for (fname, fexpr) in entries {
					let Some(fshape) = sir.ty.find_sparse_field(fname) else {
						bail!(
							"sparse field {fname:?} not found on {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let v = self.emit_expr(fexpr)?;
					let opt_owned = self.as_owned(v)?;
					match fshape {
						SparseField::Direct { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							let val = self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$rf = $val;
								}
							});
						}
						SparseField::Optional { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							if self.ctx.core.names.boxed(resolved, fname) {
								let val =
									self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
								stmts.push(quote!($msg_ref.$rf = $(rust_atom(opt_owned)).map(|__v| $val);));
							} else {
								stmts.push(quote!($msg_ref.$rf = $opt_owned;));
							}
						}
						SparseField::Repeated { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$rf = __v;
								}
							});
						}
						SparseField::Oneof { group, .. } => {
							let gf = self.ctx.core.names.field(resolved, group.as_str());
							let gty = self.ctx.core.names.item(
								resolved,
								&self.ctx.core.names.member_type(resolved, group.as_str()),
							);
							let vname = self.ctx.core.names.variant(resolved, fname.as_str());
							let val = self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$gf = Some($gty::$vname($val));
								}
							});
						}
					}
				}
				stmts.push(quote!($msg_ref));
				rust_block(quote!($(for s in stmts join($['\r']) => $s)))
			}
			ConstructKind::Variant(name, payloads) => match &sir.ty {
				StructType::Sum {
					repr: SumRepr::Option,
					..
				} if name.as_str() == "none" => quote!(None),
				StructType::Sum { variants, .. } if variants.is_empty() => {
					let mut never_tok = None;
					for p in payloads {
						let pv = self.emit_expr(p)?;
						if self.is_never_type(&pv.ty) {
							never_tok = Some(self.as_owned(pv)?);
						}
					}
					if let Some(nt) = never_tok {
						quote!(match $nt {})
					} else {
						quote!(unreachable!())
					}
				}
				StructType::Sum {
					variants,
					repr: SumRepr::Tagged | SumRepr::UntaggedTs,
					..
				} => {
					let Some(variant) = variants.iter().find(|v| v.name == *name) else {
						for p in payloads {
							let pv = self.emit_expr(p)?;
							if self.is_never_type(&pv.ty) {
								let nt = self.as_owned(pv)?;
								return Ok(Val {
									tokens: quote!(match $nt {}),
									ty: IrType::Pds(ty),
									is_ref: false,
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
					let vname = self.ctx.core.names.variant(resolved, variant.name.as_str());
					let ty_path = self.ctx.core.names.item(resolved, "Ty");
					if payloads.is_empty() {
						quote!($ty_path::$vname)
					} else {
						let last_idx = payloads.len() - 1;
						let mut p_toks = Vec::with_capacity(payloads.len());
						for (i, p) in payloads.iter().enumerate() {
							let pv = self.emit_expr(p)?;
							let owned = self.as_owned(pv)?;
							let tok = if i == last_idx
								&& let Some(slot) = vinfo.slot
							{
								self.ctx.core.names.slot_new(resolved, slot, owned)
							} else {
								owned
							};
							p_toks.push(tok);
						}
						quote!($ty_path::$vname($(for p in p_toks join(, ) => $p)))
					}
				}
				other => bail!("ConstructKind::Variant on {other:?}"),
			},
			ConstructKind::List(items) => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					toks.push(self.as_owned(iv)?);
				}
				self.finish_list_construct(&sir, quote!(vec![$(for t in toks join(, ) => $t)]))
			}
			ConstructKind::ListExpr(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				self.finish_list_construct(&sir, owned)
			}
		};
		let tokens = self.wrap_nominal(ty, inner);
		Ok(Val {
			tokens,
			ty: IrType::Pds(ty),
			is_ref: false,
		})
	}

	fn finish_list_construct(&self, sir: &StructIr, vec_tok: rust::Tokens) -> rust::Tokens {
		if let Some((_, len, boxed)) = sir.ty.as_fixed_array() {
			if boxed {
				quote!(($vec_tok).into_boxed_slice().try_into().ok().expect("exact length"))
			} else {
				quote!(<[_; $(len.to_string())]>::try_from($vec_tok).ok().expect("exact length"))
			}
		} else if sir.ty.as_map().is_some() {
			let btree = rust::import("std::collections", "BTreeMap");
			quote!(($vec_tok).into_iter().collect::<$btree<_, _>>())
		} else {
			vec_tok
		}
	}

	pub(super) fn wrap_nominal(&self, ty: TypeId, inner: rust::Tokens) -> rust::Tokens {
		if ty.is_valid() && self.ctx.core.types[ty].nominal {
			let nty = self.ctx.core.names.ty(ty);
			quote!($nty($inner))
		} else {
			inner
		}
	}

	fn unwrap_nominal_val(&self, v: Val) -> Val {
		let IrType::Pds(id) = v.ty else {
			return v;
		};
		if !id.is_valid() || !self.ctx.core.types[id].nominal {
			return v;
		}
		let TypeKind::Alias(target) = &self.ctx.core.types[id].kind else {
			return v;
		};
		let t = rust_recv(v.tokens);
		let next = Val {
			tokens: if v.is_ref {
				quote!(&$t.0)
			} else {
				quote!($t.0)
			},
			ty: IrType::Pds(target.target),
			is_ref: v.is_ref,
		};
		self.unwrap_nominal_val(next)
	}

	pub(super) fn coerce_rust_val(&self, v: Val, target_ty: TypeId) -> Result<Val> {
		if !target_ty.is_valid() {
			return Ok(v);
		}
		if let IrType::Pds(src_ty) = v.ty
			&& src_ty == target_ty
		{
			return Ok(v);
		}
		let src_is_nom =
			matches!(v.ty, IrType::Pds(s) if s.is_valid() && self.ctx.core.types[s].nominal);
		let dst_is_nom = self.ctx.core.types[target_ty].nominal;
		if src_is_nom && !dst_is_nom {
			return self.coerce_rust_val(self.unwrap_nominal_val(v), target_ty);
		}
		if !src_is_nom && dst_is_nom {
			let TypeKind::Alias(inner) = &self.ctx.core.types[target_ty].kind else {
				return Ok(v);
			};
			let coerced = self.coerce_rust_val(v, inner.target)?;
			let owned = self.as_owned(coerced)?;
			let nty = self.ctx.core.names.ty(target_ty);
			return Ok(Val {
				tokens: quote!($nty($owned)),
				ty: IrType::Pds(target_ty),
				is_ref: false,
			});
		}
		// Scalar cast if integer/float width differs (e.g. `u8` passed to `u16` arg).
		let dst_scalar = scalar_of(self.ctx.core.types, self.unwrap_transparent(target_ty));
		if let Some(ds) = dst_scalar
			&& ds.is_number()
		{
			if let Some(dst_ri) = RustInt::from_scalar(ds)
				&& Self::val_rust_int(&v).is_some()
			{
				let tok = self.cast_val_to_int(v, dst_ri)?;
				return Ok(Val {
					tokens: tok,
					ty: IrType::Pds(target_ty),
					is_ref: false,
				});
			}
			let src_scalar = match v.ty {
				IrType::Pds(s) if s.is_valid() => {
					scalar_of(self.ctx.core.types, self.unwrap_transparent(s))
				}
				IrType::Int(_) => Some(Scalar::I64),
				IrType::Float(FloatTy::F32) => Some(Scalar::F32),
				IrType::Float(FloatTy::F64) => Some(Scalar::F64),
				_ => None,
			};
			if let Some(ss) = src_scalar
				&& ss.is_number()
				&& ds != ss
			{
				let owned = rust_atom(self.as_owned(v)?);
				let rty = self.ctx.core.names.ty(target_ty);
				return Ok(Val {
					tokens: quote!($owned as $rty),
					ty: IrType::Pds(target_ty),
					is_ref: false,
				});
			}
		}
		Ok(v)
	}

	pub(super) fn emit_negated_bool(&mut self, expr: &IrExpr) -> Result<rust::Tokens> {
		match expr {
			IrExpr::Not(inner) => {
				let c = self.emit_expr(inner)?;
				self.as_owned(c)
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let neg = IrExpr::IntCmp {
					op: negate_cmp(*op),
					lhs: lhs.clone(),
					rhs: rhs.clone(),
				};
				let c = self.emit_expr(&neg)?;
				self.as_owned(c)
			}
			IrExpr::IsSome(inner) => {
				let (r, _) = self.emit_recv(inner)?;
				Ok(quote!($r.is_none()))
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
					let cb = self.as_owned(c)?;
					Ok(quote!(!$(rust_atom(cb))))
				}
			}
			_ => {
				let c = self.emit_expr(expr)?;
				let cb = self.as_owned(c)?;
				Ok(quote!(!$(rust_atom(cb))))
			}
		}
	}

	pub(super) fn bytes_len_in_size(&self, v: Val) -> Result<rust::Tokens> {
		match &v.ty {
			IrType::Bytes | IrType::Bits => self.as_owned(v),
			_ => {
				let r = rust_recv(v.tokens);
				Ok(quote!($r.len()))
			}
		}
	}
}
