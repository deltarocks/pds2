use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::opt::is_pure_expr;
use crate::codec::{
	Block, Endian, FloatTy, IntRange, IrConst, IrExpr, IrType, Op, Stmt, block_is_fail,
	collect_pattern_vars, expr_uses_param, match_len_encode_stmt, repeat_decode_min_size,
	scalar_byte_width, var_used_in_size_stmts, var_used_in_stmts_or_expr,
};
use crate::generator::common::{is_atomic_expr, resolve_alias};
use crate::hir::TypeId;
use crate::specializer::{CodecCx, EncodeCheck, Scalar, Wire};

use super::{
	Mode, RustEmitter, RustInt, Val, VarInfo, WireTarget, rust_atom, rust_bit_pattern_literal,
	rust_block,
};

impl<'c, 'a> RustEmitter<'c, 'a> {
	pub(super) fn emit_block_stmts(&mut self, blk: &Block) -> Result<rust::Tokens> {
		let mut out = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
			// Optimize length-delimited `CaptureEncode(Bytes)` in `Mode::Encode` to compute size
			// via `size_of` (using `output.sink_mut()`) and write directly into `output` without
			// allocating a temporary `Output::new()`.
			if self.mode == Mode::Encode
				&& self.target == WireTarget::Outer(Wire::Bytes)
				&& let Stmt::Let {
					var: b,
					op: Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					},
					..
				} = &blk.stmts[i]
			{
				let matched = if i + 2 < blk.stmts.len()
					&& let Some((len_ty, len_codec)) =
						match_len_encode_stmt(&blk.stmts[i + 1], *b)
					&& matches!(
						&blk.stmts[i + 2],
						Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if *v == *b
					)
					&& !var_used_in_stmts_or_expr(*b, &blk.stmts[i + 3..], &blk.ret)
				{
					Some((None, len_ty, len_codec, 3usize))
				} else if i + 3 < blk.stmts.len()
					&& matches!(&blk.stmts[i + 1], Stmt::Do(Op::CallEncode { .. }))
					&& !var_used_in_stmts_or_expr(
						*b,
						&blk.stmts[i + 1..i + 2],
						&IrExpr::Const(IrConst::Unit),
					)
					&& let Some((len_ty, len_codec)) =
						match_len_encode_stmt(&blk.stmts[i + 2], *b)
					&& matches!(
						&blk.stmts[i + 3],
						Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if *v == *b
					)
					&& !var_used_in_stmts_or_expr(*b, &blk.stmts[i + 4..], &blk.ret)
				{
					Some((Some(&blk.stmts[i + 1]), len_ty, len_codec, 4usize))
				} else {
					None
				};
				if let Some((prefix_stmt, len_ty, len_codec, step)) = matched {
					if let Some(ps) = prefix_stmt {
						let tok = self.emit_stmt(ps)?;
						if !tok.is_empty() {
							out.push(tok);
						}
					}
					let sz_ident = self.fresh("len");
					let sink = if self.io_ident == "output" {
						self.ctx.sink()
					} else {
						let io = &self.io_ident;
						quote!($io.sink_mut())
					};
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Size);
					let prev_ctx = self.size_ctx.replace(sink);
					let sz_body = self.emit_block_stmts(body)?;
					self.size_ctx = prev_ctx;
					self.mode = prev_mode;
					self.io_ident = prev_io;
					let len_rty = self
						.ctx
						.core
						.names
						.ty(resolve_alias(self.ctx.core.types, len_ty));
					let len_val = self.wrap_nominal(len_ty, quote!($(&sz_ident) as $len_rty));
					let len_ser = if len_codec == self.ctx.codec() {
						self.ctx.core.names.serialize(len_ty)
					} else {
						self.ctx
							.core
							.names
							.codec_fn(len_ty, "serialize", Some(len_codec))
					};
					let io = &self.io_ident;
					let sz_ident_ref = &sz_ident;
					out.push(quote! {
						let mut $sz_ident_ref: usize = 0;
						$sz_body
						$len_ser(&($len_val), $io)?;
					});
					let enc_body = self.emit_block_stmts(body)?;
					if !enc_body.is_empty() {
						out.push(enc_body);
					}
					i += step;
					continue;
				}
			}
			if self.mode == Mode::Size
				&& let Stmt::Let {
					var,
					op: Op::Eval(e),
					..
				} = &blk.stmts[i]
				&& is_pure_expr(e)
				&& !var_used_in_size_stmts(*var, &blk.stmts[i + 1..], &blk.ret)
			{
				i += 1;
				continue;
			}
			if let Stmt::Let { ty, op, .. } = &blk.stmts[i] {
				if self.is_never_type(ty) {
					let val = self.emit_op(op, Some(ty))?;
					let owned = self.as_owned(val)?;
					out.push(quote!(match $owned {}));
					break;
				}
				if self.op_diverges(op) {
					let tok = self.emit_stmt(&Stmt::Do(op.clone()))?;
					if !tok.is_empty() {
						out.push(tok);
					}
					break;
				}
			}
			let tok = self.emit_stmt(&blk.stmts[i])?;
			if !tok.is_empty() {
				out.push(tok);
			}
			i += 1;
		}
		Ok(quote!($(for s in out join($['\r']) => $s)))
	}

	pub(super) fn is_never_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, *pid)).is_never())
	}

	fn op_diverges(&self, op: &Op) -> bool {
		match op {
			Op::Fail(_) => true,
			Op::If {
				then_blk, else_blk, ..
			} => self.block_diverges(then_blk) && self.block_diverges(else_blk),
			Op::Match { arms, .. } => {
				!arms.is_empty() && arms.iter().all(|(_, b)| self.block_diverges(b))
			}
			_ => false,
		}
	}

	pub(super) fn block_diverges(&self, blk: &Block) -> bool {
		blk.stmts.iter().any(|s| match s {
			Stmt::Break(_) | Stmt::Continue => true,
			Stmt::Do(op) => self.op_diverges(op),
			Stmt::Let { ty, op, .. } => self.is_never_type(ty) || self.op_diverges(op),
			_ => false,
		})
	}

	pub(super) fn emit_block_parts(&mut self, blk: &Block) -> Result<(rust::Tokens, Val)> {
		let stmts = self.emit_block_stmts(blk)?;
		let ret = self.emit_expr(&blk.ret)?;
		Ok((stmts, ret))
	}

	pub(super) fn emit_block_expr(&mut self, blk: &Block) -> Result<Val> {
		if self.block_diverges(blk) {
			let stmts = self.emit_block_stmts(blk)?;
			return Ok(Val {
				tokens: rust_block(stmts),
				ty: IrType::Unit,
				is_ref: false,
			});
		}
		let (stmts, ret) = self.emit_block_parts(blk)?;
		if stmts.is_empty() {
			return Ok(ret);
		}
		let ty = ret.ty.clone();
		let is_ref = ret.is_ref;
		let ret_tok = ret.tokens;
		Ok(Val {
			tokens: rust_block(quote! {
				$stmts
				$ret_tok
			}),
			ty,
			is_ref,
		})
	}

	fn emit_stmt(&mut self, stmt: &Stmt) -> Result<rust::Tokens> {
		match stmt {
			Stmt::Let { var, name, ty, op } => {
				// In Encode/Size mode (no `args`), if `op` is a pure eval referencing params,
				// mark `var` as param-derived and skip emitting it.
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(quote!());
				}
				let ident = Self::var_ident(*var, name);
				// In `Mode::Size`, if this `CaptureEncode(Bytes)` variable's byte contents are
				// inspected (e.g. protobuf implicit scalar zero-checks including `-0.0`), capture
				// real bytes into a local `Output::new()` so the check is exact.
				if self.mode == Mode::Size
					&& self.byte_inspected_vars.contains(var)
					&& let Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					} = op
				{
					let cap_buf = self.fresh("cap_buf");
					let cap_ident = self.fresh("cap");
					let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Encode);
					let prev_target =
						std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.mode = prev_mode;
					self.target = prev_target;
					let presult = self.ctx.core.names.result();
					let cap_buf = &cap_buf;
					let cap_ident = &cap_ident;
					let val_tok = rust_block(quote! {
						let mut $cap_buf = crate::pds::Output::new();
						let _ = (|| -> $presult<()> {
							let $cap_ident = &mut $cap_buf;
							$body_tok
							Ok(())
						})();
						$cap_buf.into_inner()
					});
					self.real_bytes_vars.insert(*var);
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: IrType::Bytes,
							is_ref: false,
						},
					);
					return Ok(quote!(let $ident = $val_tok;));
				}
				let val = self.emit_op(op, Some(ty))?;
				// Preserve `is_ref` for borrowed views (e.g. `AsList(SelfVal)` / `AsBytes(SelfVal)` / `RecordField`),
				// so we avoid cloning entire collections or structs during `serialize` / `size_of`.
				// For `Int` / `Float` / `Tuple`, keep `val.ty` so `VarInfo` reflects the actual emitted Rust type.
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid()) {
					val.ty.clone()
				} else if self.is_map_type(&val.ty) && matches!(ty, IrType::List(_)) {
					val.ty.clone()
				} else if matches!(
					val.ty,
					IrType::Int(_) | IrType::Float(_) | IrType::Tuple(_)
				) {
					val.ty.clone()
				} else {
					ty.clone()
				};
				if let IrType::Int(decl_r) = ty {
					let inferred = self.op_range(op);
					let range = inferred.intersect(*decl_r).unwrap_or(inferred);
					self.range_env.set_var(*var, range);
				} else if let IrType::Pds(id) = &actual_ty {
					self.range_env.set_pds_var(*var, *id);
				}
				let is_ref = val.is_ref;
				let val_tok = val.tokens;
				if matches!(op, Op::Eval(_)) && (is_ref || self.is_copy_ir(&actual_ty)) {
					let val_str = val_tok.to_string().unwrap_or_default();
					let trimmed = val_str.trim();
					if self.immut_idents.contains(trimmed) {
						self.vars.insert(
							*var,
							VarInfo {
								ident: trimmed.to_owned(),
								ty: actual_ty,
								is_ref,
							},
						);
						return Ok(quote!());
					}
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref,
					},
				);
				Ok(quote!(let $ident = $val_tok;))
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let ident = Self::var_ident(*var, name);
				let (owned, stored_ty) = match ty {
					IrType::Int(r) => {
						let target = RustInt::from_range(*r);
						let init_tok = self.emit_int_as(init, target, true)?;
						(init_tok, IrType::Int(target.range()))
					}
					IrType::Float(ft) => {
						let init_tok = self.emit_float_as(init, *ft)?;
						(init_tok, IrType::Float(*ft))
					}
					_ => {
						let val = self.emit_expr(init)?;
						(self.as_owned(val)?, ty.clone())
					}
				};
				let rty = self.rust_ty(&stored_ty);
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: stored_ty,
						is_ref: false,
					},
				);
				Ok(quote!(let mut $ident: $rty = $owned;))
			}
			Stmt::Assign { var, val } => {
				let info = self
					.vars
					.get(var)
					.cloned()
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				// Optimize `x = ListPush { list: Var(x), item }` to `x.push(item);`
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
				{
					let item_v = self.emit_expr(item)?;
					let item_owned = self.as_owned(item_v)?;
					return Ok(quote!($(info.ident).push($item_owned);));
				}
				let owned = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, RustInt::from_range(r), true)?,
					IrType::Float(ft) => self.emit_float_as(val, ft)?,
					_ => {
						let v = self.emit_expr(val)?;
						self.as_owned(v)?
					}
				};
				Ok(quote!($(info.ident) = $owned;))
			}
			Stmt::Do(op) => {
				let tok = self.emit_op_stmt(op)?;
				Ok(tok)
			}
			Stmt::Break(expr) => {
				let v = self.emit_expr(expr)?;
				if matches!(v.ty, IrType::Unit) {
					Ok(quote!(break;))
				} else {
					let owned = self.as_owned(v)?;
					Ok(quote!(break $owned;))
				}
			}
			Stmt::Continue => Ok(quote!(continue;)),
		}
	}

	pub(super) fn emit_op_stmt(&mut self, op: &Op) -> Result<rust::Tokens> {
		match op {
			Op::Eval(IrExpr::Const(IrConst::Unit)) | Op::NoteSkip(_) => Ok(quote!()),
			Op::Guard { cond, err } => {
				if self.mode == Mode::Size {
					return Ok(quote!());
				}
				if self.mode == Mode::Encode && expr_uses_param(cond, &self.param_vars) {
					return Ok(quote!());
				}
				if self
					.range_env
					.eval_bool(cond, self.ctx.core.types, self.ctx.core.elab.reg)
					== Some(true)
				{
					self.range_env
						.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
					return Ok(quote!());
				}
				let e = self.emit_error(err)?;
				let neg_cond = self.emit_negated_bool(cond)?;
				let guard_stmt = quote! {
					if $neg_cond {
						return Err($e);
					}
				};
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				Ok(guard_stmt)
			}
			Op::Fail(err) => {
				if self.mode == Mode::Size {
					return Ok(quote!(unreachable!();));
				}
				let e = self.emit_error(err)?;
				Ok(quote!(return Err($e);))
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(cond, &self.param_vars)
				{
					// Param-dependent validation branch in Encode/Size mode:
					// if one side is Fail, emit the other; if both fail, skip.
					if block_is_fail(else_blk) {
						return self.emit_block_stmts(then_blk);
					}
					if block_is_fail(then_blk) {
						return self.emit_block_stmts(else_blk);
					}
					return Ok(quote!());
				}
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					return self.emit_block_stmts(then_blk);
				}
				let c = self.emit_expr(cond)?;
				let cb = self.as_owned(c)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let tb = self.emit_block_stmts(then_blk)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let eb = self.emit_block_stmts(else_blk)?;
				self.range_env = saved_env;
				if eb.is_empty() {
					Ok(quote! {
						if $cb {
							$tb
						}
					})
				} else {
					Ok(quote! {
						if $cb {
							$tb
						} else {
							$eb
						}
					})
				}
			}
			Op::Match { scrutinee, arms } => {
				// In Encode/Size mode, if scrutinee references a Param (e.g. Union::external tag pattern match),
				// enter the single non-failing arm directly with its pattern vars marked param-derived.
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(scrutinee, &self.param_vars)
				{
					let non_fail: Vec<_> = arms
						.iter()
						.filter(|(_, blk)| !block_is_fail(blk))
						.collect();
					if let [(pat, blk)] = non_fail.as_slice() {
						let mut added = BTreeSet::new();
						collect_pattern_vars(pat, &mut added);
						let prev = self.param_vars.clone();
						self.param_vars.extend(added);
						let out = self.emit_block_stmts(blk)?;
						self.param_vars = prev;
						return Ok(out);
					}
					return Ok(quote!());
				}
				self.emit_match_stmt(scrutinee, arms)
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				index,
				body,
			} => {
				let (list_recv, lv_ty) = self.emit_recv(list)?;
				let is_map = self.is_map_type(&lv_ty);
				let idx_ident = Self::var_ident(*index, "idx");
				let item_ident = Self::var_ident(*item, item_name);
				let len_r = self.expr_range(&IrExpr::Len(Box::new(list.clone())));
				let idx_r = IntRange::new(0, len_r.max.saturating_sub(1).max(0));
				let idx_ri = RustInt::from_range(idx_r);
				let idx_rty = idx_ri.name();
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				if let IrType::Pds(id) = item_ty {
					self.range_env.set_pds_var(*item, *id);
				}
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(idx_ri.range()),
							is_ref: false,
						},
					);
				}
				let (loop_pat, item_binding) = if is_map {
					self.vars.insert(
						*item,
						VarInfo {
							ident: item_ident.clone(),
							ty: item_ty.clone(),
							is_ref: false,
						},
					);
					self.tuple_of_refs.insert(*item);
					(quote!((__k, __v)), quote!(let $item_ident = (__k, __v);))
				} else {
					self.immut_idents.insert(item_ident.clone());
					self.vars.insert(
						*item,
						VarInfo {
							ident: item_ident.clone(),
							ty: item_ty.clone(),
							is_ref: true,
						},
					);
					(quote!($item_ident), quote!())
				};
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					Ok(quote! {
						for (__idx_raw, $loop_pat) in $list_recv.iter().enumerate() {
							let $idx_ident: $idx_rty = __idx_raw as $idx_rty;
							$item_binding
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						for $loop_pat in $list_recv.iter() {
							$item_binding
							$body_tok
						}
					})
				}
			}
			Op::Repeat { count, index, body } => {
				let count_r = self.expr_range(count);
				let lim_val = self.emit_usize_len(count, self.mode != Mode::Size)?;
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let needs_expect = self.mode == Mode::Decode
					&& self.target == WireTarget::Outer(Wire::Bytes)
					&& repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body) > 0;
				let lim_str = lim_val.to_string().unwrap_or_default();
				let inline_lim = !needs_expect && is_atomic_expr(&lim_str, true);
				let lim_binding;
				let lim_ref;
				let expect;
				if inline_lim {
					lim_binding = quote!();
					lim_ref = lim_val;
					expect = quote!();
				} else {
					let lim = self.fresh("lim");
					let per = if needs_expect {
						repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body)
					} else {
						0
					};
					expect = if per > 0 {
						let io = &self.io_ident;
						quote!($io.expect($(&lim).saturating_mul($(per.to_string())))?;)
					} else {
						quote!()
					};
					lim_binding = quote!(let $(&lim): usize = $lim_val;);
					lim_ref = quote!($lim);
				}
				let idx_ident = Self::var_ident(*index, "i");
				let idx_r = IntRange::new(0, count_r.max.saturating_sub(1).max(0));
				let idx_ri = RustInt::from_range(idx_r);
				let idx_rty = idx_ri.name();
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(idx_ri.range()),
							is_ref: false,
						},
					);
				}
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					Ok(quote! {
						$lim_binding
						$expect
						for __i_raw in 0usize..$lim_ref {
							let $idx_ident: $idx_rty = __i_raw as $idx_rty;
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						$lim_binding
						$expect
						for _ in 0usize..$lim_ref {
							$body_tok
						}
					})
				}
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let c = self.emit_expr(cond)?;
				let cb = self.as_owned(c)?;
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					while $cb {
						$body_tok
					}
				})
			}
			Op::Loop { body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					loop {
						$body_tok
					}
				})
			}
			Op::WithContext { body, .. } => self.emit_block_stmts(body),
			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => self.emit_call_encode(*ty, codec, val, args),
			Op::WriteBytes(e) => {
				let is_real = self.is_real_bytes(e);
				if self.mode == Mode::Size && is_real {
					let (recv, _) = self.emit_recv(e)?;
					return Ok(quote!($(&self.io_ident) += $recv.len();));
				}
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let len = self.bytes_len_in_size(v)?;
					return Ok(quote!($(&self.io_ident) += $len;));
				}
				let r = self.as_ref(v);
				Ok(quote!($(&self.io_ident).write($r);))
			}
			Op::WriteFixed { scalar, endian, val } => {
				let size = scalar_byte_width(*scalar)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(size.to_string());));
				}
				let cast_val = match scalar {
					Scalar::F32 => self.emit_float_as(val, FloatTy::F32)?,
					Scalar::F64 => self.emit_float_as(val, FloatTy::F64)?,
					Scalar::Bool => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						quote!($owned as u8)
					}
					s => {
						let ri = RustInt::from_scalar(*s)
							.ok_or_else(|| anyhow!("non-numeric scalar {s:?}"))?;
						self.emit_int_as(val, ri, false)?
					}
				};
				let method = match endian {
					Endian::Be => "to_be_bytes",
					Endian::Le => "to_le_bytes",
				};
				Ok(quote!($(&self.io_ident).write(&$(rust_atom(cast_val)).$method());))
			}
			Op::WriteBits { val, count } => {
				if self.mode == Mode::Size {
					let c_usize = self.emit_usize_len(count, false)?;
					return Ok(quote!($(&self.io_ident) += $c_usize;));
				}
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let v_u64 = self.emit_int_as(val, RustInt::U64, false)?;
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						Ok(quote!($(&self.io_ident).write($v_u64, $c_u32);))
					}
					WireTarget::InlineBits => {
						let buf = &format!("{}_buf", self.io_ident);
						let len = &format!("{}_len", self.io_ident);
						Ok(quote! {
							{
								let __v: u64 = $v_u64;
								let mut __left: u32 = $c_u32;
								while __left > 0 {
									let __used = ($len % 8) as u32;
									if __used == 0 {
										$buf.push(0);
									}
									let __free = 8 - __used;
									let __take = __free.min(__left);
									let __bits = ((__v >> (__left - __take)) & ((1u64 << __take) - 1)) as u8;
									*$buf.last_mut().unwrap() |= __bits << (__free - __take);
									$len += __take as usize;
									__left -= __take;
								}
							}
						})
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("WriteBits on Bytes wire outside CaptureEncode(Bits)")
					}
				}
			}
			Op::WriteZeroBits(count) => {
				let c_usize = self.emit_usize_len(count, self.mode != Mode::Size)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_usize;));
				}
				let wz = rust::import("crate::pds::bits::csn1", "write_zeros");
				Ok(quote!($wz($(&self.io_ident), $c_usize);))
			}
			Op::SkipBits(count) => {
				let c_usize = self.emit_usize_len(count, self.mode != Mode::Size)?;
				Ok(quote!($(&self.io_ident).skip($c_usize)?;))
			}
			Op::WriteBitPattern(pat) => {
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(pat.len().to_string());));
				}
				let writer = rust::import(
					"crate::pds::bits::csn1",
					if pat.lh { "write_lh" } else { "write_bits" },
				);
				let lit = rust_bit_pattern_literal(pat);
				Ok(quote!($writer($(&self.io_ident), $lit);))
			}
			Op::WriteCsn1Padding { extra_bits } => {
				if self.mode == Mode::Size {
					return match extra_bits {
						None => {
							Ok(quote!($(&self.io_ident) = $(&self.io_ident).next_multiple_of(8);))
						}
						Some(extra) => {
							let e_usize = self.emit_usize_len(extra, false)?;
							Ok(quote!($(&self.io_ident) += $e_usize;))
						}
					};
				}
				match extra_bits {
					None => {
						let wp = rust::import("crate::pds::bits::csn1", "write_padding");
						Ok(quote!($wp($(&self.io_ident));))
					}
					Some(extra) => {
						let e_usize = self.emit_usize_len(extra, true)?;
						let wpt = rust::import("crate::pds::bits::csn1", "write_padding_to");
						Ok(quote!($wpt($(&self.io_ident), $(&self.io_ident).len() + $e_usize);))
					}
				}
			}
			_ => {
				let v = self.emit_op(op, None)?;
				let t = v.tokens;
				Ok(quote!(let _ = $t;))
			}
		}
	}

	fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<rust::Tokens> {
		// Unwrap Coerce if it points to a nominal alias so we call the nominal wrapper's codec directly.
		let (call_ty, actual_val) = match val {
			IrExpr::Coerce { val: inner, ty: cty }
				if cty.is_valid() && self.ctx.core.types[*cty].nominal =>
			{
				(*cty, inner.as_ref())
			}
			IrExpr::Coerce { val: inner, .. } => (ty, inner.as_ref()),
			_ => (ty, val),
		};
		if self.ctx.core.types.is_void(call_ty) {
			return Ok(quote!());
		}

		let v = self.emit_expr(actual_val)?;
		// If `v` is a nominal alias type whose target is `call_ty`, unwrap `.0` as needed.
		let v = self.coerce_rust_val(v, call_ty)?;
		let v_ref = self.as_ref(v);

		if self.mode == Mode::Size {
			let sz = if codec == self.ctx.codec() {
				match &self.size_ctx {
					Some(ctx_tok) => self
						.ctx
						.core
						.names
						.sized_from(call_ty, v_ref, ctx_tok.clone()),
					None => self.ctx.core.names.sized(call_ty, v_ref),
				}
			} else {
				let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
				quote!($f($v_ref))
			};
			return Ok(quote!($(&self.io_ident) += $sz;));
		}

		// Emit caller-side encode check (`check_count` / `debug_assert_tag`) when args are available
		// and don't depend on unavailable `Param`s.
		let mut prefix = Vec::new();
		let encode_check = self.struct_ir(call_ty).encode_check;
		if let Some(check) = encode_check {
			let arg_name = match &check {
				EncodeCheck::CheckCount { arg } | EncodeCheck::AssertTag { arg } => arg,
			};
			if let Some((_, arg_expr)) = args.iter().find(|(n, _)| n == arg_name)
				&& !expr_uses_param(arg_expr, &self.param_vars)
			{
				let av = self.emit_expr(arg_expr)?;
				let expected_ty = self.ctx.core.types[call_ty]
					.params
					.iter()
					.find(|(n, _)| n == arg_name)
					.map(|(_, t)| *t)
					.unwrap_or_default();
				let av = if expected_ty.is_valid() {
					self.coerce_rust_val(av, expected_ty)?
				} else {
					let owned = self.emit_usize_len(arg_expr, true)?;
					Val {
						tokens: owned,
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					}
				};
				let av_ref = self.as_ref(av);
				match check {
					EncodeCheck::CheckCount { .. } => {
						let f = self.ctx.core.names.item(call_ty, "check_count");
						prefix.push(quote!($f($(&v_ref), $av_ref)?;));
					}
					EncodeCheck::AssertTag { .. } => {
						let f = self.ctx.core.names.item(call_ty, "debug_assert_tag");
						prefix.push(quote!($f($(&v_ref), $av_ref);));
					}
				}
			}
		}

		let ser_fn = if codec == self.ctx.codec() {
			self.ctx.core.names.serialize(call_ty)
		} else {
			let name = if self.ctx.core.names.guarded(call_ty) {
				"serialize_guarded"
			} else {
				"serialize"
			};
			self.ctx.core.names.codec_fn(call_ty, name, Some(codec))
		};
		let io = &self.io_ident;
		Ok(quote! {
			$(for p in prefix join($['\r']) => $p)
			$ser_fn($v_ref, $io)?;
		})
	}
}
