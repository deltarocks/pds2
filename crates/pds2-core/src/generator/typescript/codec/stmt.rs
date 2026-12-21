use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::opt::is_pure_expr;
use crate::codec::{
	Block, Endian, IntRange, IrConst, IrExpr, IrType, Op, Stmt, block_is_fail,
	collect_pattern_vars, expr_uses_param, match_len_encode_stmt, repeat_decode_min_size,
	scalar_byte_width, var_used_in_size_stmts, var_used_in_stmts_or_expr,
};
use crate::generator::common::{is_atomic_expr, resolve_alias, scalar_of};
use crate::hir::TypeId;
use crate::lang::js;
use crate::specializer::{CodecCx, EncodeCheck, Scalar, Wire};

use super::{Mode, TsEmitter, TsInt, Val, VarInfo, WireTarget, js_atom, ts_bit_pattern_literal};

impl<'c, 'a> TsEmitter<'c, 'a> {
	pub(super) fn emit_block_stmts(&mut self, blk: &Block) -> Result<js::Tokens> {
		let mut out = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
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
						quote!($io)
					};
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Size);
					let prev_ctx = self.size_ctx.replace(sink);
					let sz_body = self.emit_block_stmts(body)?;
					self.size_ctx = prev_ctx;
					self.mode = prev_mode;
					self.io_ident = prev_io;
					let len_val = if matches!(
						scalar_of(
							self.ctx.core.types,
							resolve_alias(self.ctx.core.types, len_ty)
						),
						Some(Scalar::I64 | Scalar::U64)
					) {
						quote!(BigInt($(&sz_ident)))
					} else {
						quote!($(&sz_ident))
					};
					let len_val = self.brand_nominal(len_ty, len_val);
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
						let $sz_ident_ref = 0;
						$sz_body
						$len_ser($len_val, $io);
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
			let tok = self.emit_stmt(&blk.stmts[i])?;
			if !tok.is_empty() {
				out.push(tok);
			}
			i += 1;
		}
		Ok(quote!($(for s in out join($['\r']) => $s)))
	}

	pub(super) fn emit_block_parts(&mut self, blk: &Block) -> Result<(js::Tokens, Val)> {
		let stmts = self.emit_block_stmts(blk)?;
		let ret = self.emit_expr(&blk.ret)?;
		Ok((stmts, ret))
	}

	fn emit_stmt(&mut self, stmt: &Stmt) -> Result<js::Tokens> {
		match stmt {
			Stmt::Let { var, name, ty, op } => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(quote!());
				}
				let ident = Self::var_ident(*var, name);
				if self.mode == Mode::Size
					&& self.byte_inspected_vars.contains(var)
					&& let Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					} = op
				{
					let cap = self.fresh("cap");
					let out_ty = self.ctx.core.runtime("Output");
					let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Encode);
					let prev_target =
						std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.mode = prev_mode;
					self.target = prev_target;
					self.real_bytes_vars.insert(*var);
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: IrType::Bytes,
						},
					);
					let cap = &cap;
					return Ok(quote! {
						const $cap = new $out_ty();
						$body_tok
						const $ident = $cap.into_inner();
					});
				}
				let (setup, val) = self.emit_op_value(op, Some(ty))?;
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
				let vt = val.tokens;
				let val_str = vt.to_string().unwrap_or_default();
				let trimmed = val_str.trim();
				if self.immut_idents.contains(trimmed) {
					self.vars.insert(
						*var,
						VarInfo {
							ident: trimmed.to_owned(),
							ty: actual_ty,
						},
					);
					return Ok(setup);
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
					},
				);
				if setup.is_empty() {
					Ok(quote!(const $ident = $vt;))
				} else {
					Ok(quote! {
						$setup
						const $ident = $vt;
					})
				}
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let ident = Self::var_ident(*var, name);
				let (init_tok, stored_ty) = match ty {
					IrType::Int(r) => {
						let target = TsInt::from_range(*r);
						(self.emit_int_as(init, target)?, IrType::Int(target.range()))
					}
					_ => (self.emit_expr(init)?.tokens, ty.clone()),
				};
				let ts_ty = self.ts_ty(&stored_ty);
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: stored_ty,
					},
				);
				Ok(quote!(let $ident: $ts_ty = $init_tok;))
			}
			Stmt::Assign { var, val } => {
				let info = self
					.vars
					.get(var)
					.cloned()
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
				{
					let item_v = self.emit_expr(item)?;
					return Ok(quote!($(info.ident).push($(item_v.tokens));));
				}
				let tok = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, TsInt::from_range(r))?,
					_ => self.emit_expr(val)?.tokens,
				};
				Ok(quote!($(info.ident) = $tok;))
			}
			Stmt::Do(op) => self.emit_op_stmt(op),
			Stmt::Break(_) => Ok(quote!(break;)),
			Stmt::Continue => Ok(quote!(continue;)),
		}
	}

	pub(super) fn emit_op_stmt(&mut self, op: &Op) -> Result<js::Tokens> {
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
					if ($neg_cond) {
						throw $e;
					}
				};
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				Ok(guard_stmt)
			}
			Op::Fail(err) => {
				if self.mode == Mode::Size {
					return Ok(quote!(throw new Error("unreachable");));
				}
				let e = self.emit_error(err)?;
				Ok(quote!(throw $e;))
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(cond, &self.param_vars)
				{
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
						if ($(c.tokens)) {
							$tb
						}
					})
				} else {
					Ok(quote! {
						if ($(c.tokens)) {
							$tb
						} else {
							$eb
						}
					})
				}
			}
			Op::Match { scrutinee, arms } => {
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
				self.emit_match_stmt(scrutinee, arms, None)
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				index,
				body,
			} => {
				let lv = self.emit_expr(list)?;
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let idx_ident = Self::var_ident(*index, "idx");
				let item_ident = Self::var_ident(*item, item_name);
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, TsInt::JS_LEN);
				if let IrType::Pds(id) = item_ty {
					self.range_env.set_pds_var(*item, *id);
				}
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(TsInt::JS_LEN),
						},
					);
				}
				self.immut_idents.insert(item_ident.clone());
				self.vars.insert(
					*item,
					VarInfo {
						ident: item_ident.clone(),
						ty: item_ty.clone(),
					},
				);
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					let raw_idx = &self.fresh("idx");
					Ok(quote! {
						let $raw_idx = 0;
						for (const $item_ident of $(lv.tokens)) {
							const $idx_ident = $raw_idx++;
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						for (const $item_ident of $(lv.tokens)) {
							$body_tok
						}
					})
				}
			}
			Op::Repeat { count, index, body } => {
				let count_r = self.expr_range(count);
				let lim_val = self.emit_js_number(count)?;
				let idx_ident = Self::var_ident(*index, "i");
				let needs_expect = self.mode == Mode::Decode
					&& self.target == WireTarget::Outer(Wire::Bytes)
					&& repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body) > 0;
				let lim_str = lim_val.to_string().unwrap_or_default();
				let inline_lim = !needs_expect && is_atomic_expr(&lim_str, false);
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
						quote!($io.expect($(&lim) * $(per.to_string()));)
					} else {
						quote!()
					};
					lim_binding = quote!(const $(&lim) = $lim_val;);
					lim_ref = quote!($lim);
				}
				let idx_r =
					IntRange::new(0, count_r.max.saturating_sub(1).clamp(0, TsInt::JS_LEN.max));
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				self.vars.insert(
					*index,
					VarInfo {
						ident: idx_ident.clone(),
						ty: IrType::Int(idx_r),
					},
				);
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				let idx = idx_ident.as_str();
				Ok(quote! {
					$lim_binding
					$expect
					for (let $idx = 0; $idx < $lim_ref; $idx++) {
						$body_tok
					}
				})
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let c = self.emit_expr(cond)?;
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					while ($(c.tokens)) {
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
					while (true) {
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
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let len = if is_real {
						quote!($(js_atom(v.tokens)).length)
					} else {
						self.bytes_len_in_size(v)
					};
					return Ok(quote!($(&self.io_ident) += $len;));
				}
				Ok(quote!($(&self.io_ident).write($(v.tokens));))
			}
			Op::WriteFixed { scalar, endian, val } => {
				let size = scalar_byte_width(*scalar)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(size.to_string());));
				}
				let le = matches!(endian, Endian::Le);
				let io = &self.io_ident.clone();
				let vr = self.expr_range(val);
				let emit = match scalar {
					Scalar::U8 | Scalar::I8 => {
						let vt = self.emit_js_number(val)?;
						if vr.fits(IntRange::U8) {
							quote!($io.write_byte($vt);)
						} else {
							quote!($io.write_byte($(js_atom(vt)) & 0xff);)
						}
					}
					Scalar::U16 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(2);
								new DataView(__b.buffer).setUint16(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I16 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(2);
								new DataView(__b.buffer).setInt16(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::U32 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setUint32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I32 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setInt32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::U64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						let val_tok = if vr.fits(IntRange::U64) {
							vt
						} else {
							quote!(BigInt.asUintN(64, $vt))
						};
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setBigUint64(0, $val_tok, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						let val_tok = if vr.fits(IntRange::I64) {
							vt
						} else {
							quote!(BigInt.asIntN(64, $vt))
						};
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setBigInt64(0, $val_tok, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::F32 => {
						let vt = self.emit_expr(val)?.tokens;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setFloat32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::F64 => {
						let vt = self.emit_expr(val)?.tokens;
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setFloat64(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					other => bail!("unsupported WriteFixed scalar {other:?}"),
				};
				Ok(emit)
			}
			Op::WriteBits { val, count } => {
				let c_num = self.emit_js_number(count)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_num;));
				}
				let v_bi = self.emit_int_as(val, TsInt::BigInt)?;
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						Ok(quote!($(&self.io_ident).write_u64(BigInt.asUintN(64, $v_bi), $c_num);))
					}
					WireTarget::InlineBits => {
						let buf = &format!("{}_buf", self.io_ident);
						let len = &format!("{}_len", self.io_ident);
						Ok(quote! {
							{
								const __v = BigInt.asUintN(64, $v_bi);
								let __left = $c_num;
								while (__left > 0) {
									const __used = $len & 7;
									if (__used === 0) {
										$buf.push(0);
									}
									const __free = 8 - __used;
									const __take = Math.min(__free, __left);
									const __mask = (1n << BigInt(__take)) - 1n;
									const __bits = Number((__v >> BigInt(__left - __take)) & __mask);
									$buf[$buf.length - 1] |= __bits << (__free - __take);
									$len += __take;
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
				let c_num = self.emit_js_number(count)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_num;));
				}
				let bits_mod = self.ctx.core.runtime("bits");
				Ok(quote!($bits_mod.csn1.write_zeros($(&self.io_ident), $c_num);))
			}
			Op::SkipBits(count) => {
				let c_num = self.emit_js_number(count)?;
				Ok(quote!($(&self.io_ident).skip($c_num);))
			}
			Op::WriteBitPattern(pat) => {
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(pat.len().to_string());));
				}
				let bits_mod = self.ctx.core.runtime("bits");
				let f = if pat.lh { "write_lh" } else { "write_bits" };
				let lit = ts_bit_pattern_literal(pat);
				Ok(quote!($bits_mod.csn1.$f($(&self.io_ident), $lit);))
			}
			Op::WriteCsn1Padding { extra_bits } => {
				if self.mode == Mode::Size {
					return match extra_bits {
						None => {
							Ok(quote!($(&self.io_ident) = Math.ceil($(&self.io_ident) / 8) * 8;))
						}
						Some(extra) => {
							let e_num = self.emit_js_number(extra)?;
							Ok(quote!($(&self.io_ident) += $e_num;))
						}
					};
				}
				let bits_mod = self.ctx.core.runtime("bits");
				match extra_bits {
					None => Ok(quote!($bits_mod.csn1.write_padding($(&self.io_ident));)),
					Some(extra) => {
						let e_num = self.emit_js_number(extra)?;
						Ok(quote!($bits_mod.csn1.write_padding_to($(&self.io_ident), $(&self.io_ident).length + $e_num);))
					}
				}
			}
			_ => {
				let (setup, v) = self.emit_op_value(op, None)?;
				Ok(quote! {
					$setup
					void ($(v.tokens));
				})
			}
		}
	}

	fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<js::Tokens> {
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
		let v = self.coerce_ts_val(v, call_ty)?;
		let vt = v.tokens;

		if self.mode == Mode::Size {
			let sz = if codec == self.ctx.codec() {
				match &self.size_ctx {
					Some(ctx_tok) => self
						.ctx
						.core
						.names
						.sized_from(call_ty, vt, ctx_tok.clone()),
					None => self.ctx.core.names.sized(call_ty, vt),
				}
			} else {
				let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
				quote!($f($vt))
			};
			return Ok(quote!($(&self.io_ident) += $sz;));
		}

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
				let av_tok = if expected_ty.is_valid() {
					self.coerce_ts_val(av, expected_ty)?.tokens
				} else if matches!(av.ty, IrType::Int(_)) {
					self.cast_val_to_int(av, TsInt::Number)
				} else {
					av.tokens
				};
				match check {
					EncodeCheck::CheckCount { .. } => {
						let f = self.ctx.core.names.item(call_ty, "check_count");
						prefix.push(quote!($f($(&vt), $av_tok);));
					}
					EncodeCheck::AssertTag { .. } => {
						let f = self.ctx.core.names.item(call_ty, "assert_tag");
						prefix.push(quote!($f($(&vt), $av_tok);));
					}
				}
			}
		}

		let ser_fn = if codec == self.ctx.codec() {
			self.ctx.core.names.serialize(call_ty)
		} else {
			self.ctx
				.core
				.names
				.codec_fn(call_ty, "serialize", Some(codec))
		};
		let io = &self.io_ident;
		Ok(quote! {
			$(for p in prefix join($['\r']) => $p)
			$ser_fn($vt, $io);
		})
	}
}
