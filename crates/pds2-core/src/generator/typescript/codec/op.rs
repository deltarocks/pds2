use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::codec::{
	Endian, FloatTy, IntRange, IrConst, IrExpr, IrType, Op, block_calls_bits_codec, block_diverges,
};
use crate::lang::js;
use crate::specializer::{CodecCx, Direction, Scalar, Wire};

use super::{Mode, TsEmitter, TsInt, Val, VarInfo, WireTarget, ts_bit_pattern_literal};

impl<'c, 'a> TsEmitter<'c, 'a> {
	pub(super) fn emit_op_value(
		&mut self,
		op: &Op,
		expected_ty: Option<&IrType>,
	) -> Result<(js::Tokens, Val)> {
		match op {
			Op::Eval(e) => Ok((quote!(), self.emit_expr(e)?)),
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					let (stmts, ret) = self.emit_block_parts(then_blk)?;
					return Ok((stmts, ret));
				}
				let c = self.emit_expr(cond)?;
				let res = &self.fresh("if");
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let then_part = if block_diverges(then_blk) {
					(self.emit_block_stmts(then_blk)?, None)
				} else {
					let (ts, tr) = self.emit_block_parts(then_blk)?;
					(ts, Some(tr))
				};
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let else_part = if block_diverges(else_blk) {
					(self.emit_block_stmts(else_blk)?, None)
				} else {
					let (es, er) = self.emit_block_parts(else_blk)?;
					(es, Some(er))
				};
				self.range_env = saved_env;
				let unified_int = match (
					then_part.1.as_ref().and_then(Self::val_ts_int),
					else_part.1.as_ref().and_then(Self::val_ts_int),
				) {
					(Some(a), Some(b)) => Some(TsInt::common(a, b)),
					(Some(a), None) if else_part.1.is_none() => Some(a),
					(None, Some(b)) if then_part.1.is_none() => Some(b),
					_ => None,
				};
				let ty = if let Some(ti) = unified_int {
					IrType::Int(ti.range())
				} else {
					then_part
						.1
						.as_ref()
						.map(|v| v.ty.clone())
						.or_else(|| else_part.1.as_ref().map(|v| v.ty.clone()))
						.or_else(|| expected_ty.cloned())
						.unwrap_or(IrType::Unit)
				};
				let then_tok = match then_part {
					(ts, Some(tr)) => {
						let rt = if let Some(ti) = unified_int {
							self.cast_val_to_int(tr, ti)
						} else {
							tr.tokens
						};
						quote! {
							$ts
							$res = $rt;
						}
					}
					(ts, None) => ts,
				};
				let else_tok = match else_part {
					(es, Some(er)) => {
						let rt = if let Some(ti) = unified_int {
							self.cast_val_to_int(er, ti)
						} else {
							er.tokens
						};
						quote! {
							$es
							$res = $rt;
						}
					}
					(es, None) => es,
				};
				let ts_ty = self.ts_ty(&ty);
				let setup = quote! {
					let $res: $ts_ty;
					if ($(c.tokens)) {
						$then_tok
					} else {
						$else_tok
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::Match { scrutinee, arms } => {
				let res = &self.fresh("m");
				let ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let ts_ty = self.ts_ty(&ty);
				let stmt = self.emit_match_stmt(scrutinee, arms, Some(res))?;
				let setup = quote! {
					let $res!: $ts_ty;
					$stmt
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::WithContext { body, .. } => self.emit_block_parts(body),
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => {
				let res = &self.fresh("try");
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ty = if block_diverges(body) {
					expected_ty.cloned().unwrap_or(IrType::Unit)
				} else {
					ret.ty.clone()
				};
				let ts_ty = self.ts_ty(&ty);
				let perror = self.perror();
				let mapped = self.emit_error(new_err)?;
				let setup = quote! {
					let $res: $ts_ty;
					try {
						$stmts
						$res = $(ret.tokens);
					} catch (__e) {
						if (__e instanceof $perror.$(*match_runtime).Error) {
							throw $mapped;
						}
						throw __e;
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			} => {
				let call_ty = nominal.unwrap_or(*ty);
				if self.ctx.core.types.is_void(call_ty) {
					return Ok((
						quote!(),
						Val {
							tokens: quote!(null),
							ty: IrType::Pds(call_ty),
						},
					));
				}
				let de_fn = if *codec == self.ctx.codec() {
					self.ctx.core.names.deserialize(call_ty)
				} else {
					self.ctx
						.core
						.names
						.codec_fn(call_ty, "deserialize", Some(codec))
				};
				let io = self.io_ident.clone();
				let def_params = &self.ctx.core.types[call_ty].params;
				let mut call_args = vec![quote!($io)];
				for (pname, pty) in def_params {
					let (_, arg_expr) = args
						.iter()
						.find(|(n, _)| n == pname)
						.ok_or_else(|| anyhow!("missing arg {pname:?} for TS decode call"))?;
					let av = self.emit_expr(arg_expr)?;
					let tok = if pty.is_valid() {
						self.coerce_ts_val(av, *pty)?.tokens
					} else if matches!(av.ty, IrType::Int(_)) {
						self.cast_val_to_int(av, TsInt::Number)
					} else {
						av.tokens
					};
					call_args.push(tok);
				}
				Ok((
					quote!(),
					Val {
						tokens: quote!($de_fn($(for a in call_args join(, ) => $a))),
						ty: IrType::Pds(call_ty),
					},
				))
			}
			Op::Remaining => {
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.remaining()),
						ty: IrType::Int(TsInt::JS_LEN),
					},
				))
			}
			Op::SubInput { len, body } => {
				self.ctx.own_io(Direction::Input)?;
				let l_num = self.emit_js_number(len)?;
				let sub = self.fresh("sub");
				let outer = &self.io_ident.clone();
				let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.io_ident = prev_io;
				let ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let res = self.fresh("sub_res");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let sub = &sub;
				let setup = quote! {
					const $sub = $outer.take($l_num);
					$stmts
					const $res = $(ret.tokens);
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::CaptureEncode { wire, body } => {
				let ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				if self.mode == Mode::Size {
					let sz = self.fresh("cap_sz");
					let prev_io = std::mem::replace(&mut self.io_ident, sz.clone());
					let prev_target = std::mem::replace(&mut self.target, WireTarget::Outer(*wire));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.target = prev_target;
					self.immut_idents.insert(sz.clone());
					let sz = &sz;
					let setup = quote! {
						let $sz = 0;
						$body_tok
					};
					return Ok((
						setup,
						Val {
							tokens: quote!($sz),
							ty,
						},
					));
				}
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.own_io(Direction::Output)?;
						}
						let cap = self.fresh("cap");
						let out_ty = self.ctx.core.runtime("Output");
						let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let body_tok = self.emit_block_stmts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let cap = &cap;
						let setup = quote! {
							const $cap = new $out_ty();
							$body_tok
						};
						Ok((
							setup,
							Val {
								tokens: quote!($cap.into_inner()),
								ty,
							},
						))
					}
					Wire::Bits => {
						let needs_bits =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits {
							let cap = self.fresh("cap");
							let bits_mod = self.ctx.core.runtime("bits");
							let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let cap_len = &self.fresh("cap_len");
							let cap = &cap;
							let setup = quote! {
								const $cap = new $bits_mod.Output();
								$body_tok
								const $cap_len = $cap.length;
							};
							Ok((
								setup,
								Val {
									tokens: quote!({ bytes: $cap.into_inner(), len: $cap_len }),
									ty,
								},
							))
						} else {
							let cap = self.fresh("bits");
							let buf = &format!("{cap}_buf");
							let len = &format!("{cap}_len");
							let prev_io = std::mem::replace(&mut self.io_ident, cap);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let setup = quote! {
								const $buf: number[] = [];
								let $len = 0;
								$body_tok
							};
							Ok((
								setup,
								Val {
									tokens: quote!({ bytes: new Uint8Array($buf), len: $len }),
									ty,
								},
							))
						}
					}
				}
			}
			Op::DecodeFrom { wire, buf, body } => {
				let bv = self.emit_expr(buf)?;
				let outer_wire = self.target.wire();
				let outer_io = &self.io_ident.clone();
				let inner_ret_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ret_ty = IrType::Tuple(vec![inner_ret_ty, IrType::Int(TsInt::JS_LEN)]);
				let res = self.fresh("dec_res");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let ts_ty = self.ts_ty(&ret_ty);
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.own_io(Direction::Input)?;
						}
						let sub = self.fresh("dec_in");
						let in_ty = self.ctx.core.runtime("Input");
						let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let (stmts, ret) = self.emit_block_parts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let perror = self.perror();
						let sub = &sub;
						let setup = if outer_wire == Wire::Bits {
							quote! {
								const $sub = new $in_ty($(bv.tokens));
								let $res: $ts_ty;
								try {
									$stmts
									$res = [$(ret.tokens), $sub.offset];
								} catch (__e) {
									if (__e instanceof $perror.NotEnoughData.Error) {
										throw $outer_io.short($sub.needed * 8);
									}
									throw __e;
								}
							}
						} else {
							quote! {
								const $sub = new $in_ty($(bv.tokens));
								$stmts
								const $res: $ts_ty = [$(ret.tokens), $sub.offset];
							}
						};
						Ok((
							setup,
							Val {
								tokens: quote!($res),
								ty: ret_ty,
							},
						))
					}
					Wire::Bits => {
						let needs_bits =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits {
							let sub = self.fresh("dec_in");
							let buf_v = &self.fresh("dec_buf");
							let bits_mod = self.ctx.core.runtime("bits");
							let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let (stmts, ret) = self.emit_block_parts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let perror = self.perror();
							let sub = &sub;
							let setup = if outer_wire == Wire::Bytes {
								quote! {
									const $buf_v = $(bv.tokens);
									const $sub = $bits_mod.Input.with_len($buf_v.bytes, $buf_v.len);
									let $res: $ts_ty;
									try {
										$stmts
										$res = [$(ret.tokens), $sub.offset];
									} catch (__e) {
										if (__e instanceof $perror.NotEnoughData.Error) {
											$outer_io.expect(Math.ceil($sub.needed / 8));
										}
										throw __e;
									}
								}
							} else {
								quote! {
									const $buf_v = $(bv.tokens);
									const $sub = $bits_mod.Input.with_len($buf_v.bytes, $buf_v.len);
									$stmts
									const $res: $ts_ty = [$(ret.tokens), $sub.offset];
								}
							};
							Ok((
								setup,
								Val {
									tokens: quote!($res),
									ty: ret_ty,
								},
							))
						} else {
							let dec = self.fresh("bits");
							let data = &format!("{dec}_data");
							let end = &format!("{dec}_end");
							let pos = &format!("{dec}_pos");
							let buf_v = &self.fresh("dec_buf");
							let prev_io = std::mem::replace(&mut self.io_ident, dec);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let (stmts, ret) = self.emit_block_parts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let setup = quote! {
								const $buf_v = $(bv.tokens);
								const $data = $buf_v.bytes;
								const $end = $buf_v.len;
								let $pos = 0;
								$stmts
								const $res: $ts_ty = [$(ret.tokens), $pos];
							};
							Ok((
								setup,
								Val {
									tokens: quote!($res),
									ty: ret_ty,
								},
							))
						}
					}
				}
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.fresh("start");
				let io = &self.io_ident.clone();
				let body_tok = self.emit_block_stmts(body)?;
				if self.mode == Mode::Size {
					let setup = quote! {
						const $start = $io;
						$body_tok
					};
					return Ok((
						setup,
						Val {
							tokens: quote!(($io - $start)),
							ty: IrType::Int(TsInt::JS_LEN),
						},
					));
				}
				let setup = quote! {
					const $start = $io.length;
					$body_tok
				};
				Ok((
					setup,
					Val {
						tokens: quote!(($io.length - $start)),
						ty: IrType::Int(TsInt::JS_LEN),
					},
				))
			}
			Op::MeasureRead { body } => {
				let start = &self.fresh("start");
				let end = &self.fresh("end");
				let consumed = &self.fresh("mcons");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty
					.cloned()
					.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes]));
				let ret_str = ret.tokens.to_string().unwrap_or_default();
				let (val_bind, val_ref) = if self.immut_idents.contains(ret_str.trim()) {
					(quote!(), ret.tokens)
				} else {
					let val = self.fresh("mval");
					let bind = quote!(const $(&val) = $(ret.tokens););
					(bind, quote!($val))
				};
				let setup = match self.target.wire() {
					Wire::Bytes => quote! {
						const $start = $io.offset;
						$stmts
						$val_bind
						const $end = $io.offset;
						$io.rewind($start);
						const $consumed = $io.copy_bytes($end - $start);
					},
					Wire::Bits => {
						let bits_mod = self.ctx.core.runtime("bits");
						quote! {
							const $start = $io.offset;
							$stmts
							$val_bind
							const $end = $io.offset;
							$io.rewind($start);
							const __cout = new $bits_mod.Output();
							let __cleft = $end - $start;
							while (__cleft > 0) {
								const __ctake = Math.min(__cleft, 64);
								__cout.write_u64($io.read_u64(__ctake), __ctake);
								__cleft -= __ctake;
							}
							const $consumed = { bytes: __cout.into_inner(), len: $end - $start };
						}
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!([$val_ref, $consumed] as const),
						ty: ret_ty,
					},
				))
			}
			Op::TryCommit { body } => {
				let at = &self.fresh("at");
				let res = self.fresh("try");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let setup = quote! {
					const $at = $io.offset;
					$stmts
					const $res = $(ret.tokens);
					if (!$res[0]) {
						$io.rewind($at);
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty: ret_ty,
					},
				))
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.fresh("at");
				let res = &self.fresh("peek");
				let io = &self.io_ident.clone();
				let rest_ident = Self::var_ident(*rest_var, "rest");
				let wire = self.target.wire();
				let rest_ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				let prev_vars = self.vars.clone();
				self.vars.insert(
					*rest_var,
					VarInfo {
						ident: rest_ident.clone(),
						ty: rest_ty,
					},
				);
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.vars = prev_vars;
				let ret_ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let rest_ident = &rest_ident;
				let setup = match wire {
					Wire::Bytes => quote! {
						const $at = $io.offset;
						const $rest_ident = $io.copy_bytes($io.remaining());
						$io.rewind($at);
						$stmts
						const $res = $(ret.tokens);
						$io.read_bytes(Number($res[1]));
					},
					Wire::Bits => {
						let bits_mod = self.ctx.core.runtime("bits");
						quote! {
							const $at = $io.offset;
							const __rem = $io.remaining();
							const __pout = new $bits_mod.Output();
							let __pleft = __rem;
							while (__pleft > 0) {
								const __ptake = Math.min(__pleft, 64);
								__pout.write_u64($io.read_u64(__ptake), __ptake);
								__pleft -= __ptake;
							}
							$io.rewind($at);
							const $rest_ident = { bytes: __pout.into_inner(), len: __rem };
							$stmts
							const $res = $(ret.tokens);
							$io.skip(Number($res[1]));
						}
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res[0]),
						ty: ret_ty,
					},
				))
			}
			Op::ReadBytes(len) => {
				let l_num = self.emit_js_number(len)?;
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.copy_bytes($l_num)),
						ty: IrType::Bytes,
					},
				))
			}
			Op::ReadRestBytes => {
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.copy_bytes($io.remaining())),
						ty: IrType::Bytes,
					},
				))
			}
			Op::ReadFixed { scalar, endian } => {
				let io = &self.io_ident;
				let le = matches!(endian, Endian::Le);
				let (ty, tok) = match scalar {
					Scalar::U8 => (IrType::U8, quote!($io.read())),
					Scalar::I8 => (
						IrType::Int(IntRange::I8),
						quote!((($io.read() << 24) >> 24)),
					),
					Scalar::U16 => (
						IrType::U16,
						quote!(new DataView($io.copy_bytes(2).buffer).getUint16(0, $(le.to_string()))),
					),
					Scalar::I16 => (
						IrType::Int(IntRange::I16),
						quote!(new DataView($io.copy_bytes(2).buffer).getInt16(0, $(le.to_string()))),
					),
					Scalar::U32 => (
						IrType::U32,
						quote!(new DataView($io.copy_bytes(4).buffer).getUint32(0, $(le.to_string()))),
					),
					Scalar::I32 => (
						IrType::Int(IntRange::I32),
						quote!(new DataView($io.copy_bytes(4).buffer).getInt32(0, $(le.to_string()))),
					),
					Scalar::U64 => (
						IrType::U64,
						quote!(new DataView($io.copy_bytes(8).buffer).getBigUint64(0, $(le.to_string()))),
					),
					Scalar::I64 => (
						IrType::Int(IntRange::I64),
						quote!(new DataView($io.copy_bytes(8).buffer).getBigInt64(0, $(le.to_string()))),
					),
					Scalar::F32 => (
						IrType::Float(FloatTy::F32),
						quote!(new DataView($io.copy_bytes(4).buffer).getFloat32(0, $(le.to_string()))),
					),
					Scalar::F64 => (
						IrType::Float(FloatTy::F64),
						quote!(new DataView($io.copy_bytes(8).buffer).getFloat64(0, $(le.to_string()))),
					),
					other => bail!("unsupported ReadFixed scalar {other:?}"),
				};
				Ok((quote!(), Val { tokens: tok, ty }))
			}
			Op::Utf8Decode(e) => {
				let v = self.emit_expr(e)?;
				let dec = self.ctx.core.runtime("utf8_decode");
				Ok((
					quote!(),
					Val {
						tokens: quote!($dec($(v.tokens))),
						ty: IrType::String,
					},
				))
			}
			Op::ReadBits(count) => {
				let c_num = self.emit_js_number(count)?;
				let res_r = self.op_range(op);
				let res_ti = TsInt::from_range(res_r);
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						let io = &self.io_ident;
						let tok = match res_ti {
							TsInt::Number => quote!(Number($io.read_u64($c_num))),
							TsInt::BigInt => quote!($io.read_u64($c_num)),
						};
						Ok((
							quote!(),
							Val {
								tokens: tok,
								ty: IrType::Int(res_r),
							},
						))
					}
					WireTarget::InlineBits => {
						let data = &format!("{}_data", self.io_ident);
						let end = &format!("{}_end", self.io_ident);
						let pos = &format!("{}_pos", self.io_ident);
						let out = &self.fresh("rb");
						let perror = self.perror();
						let (setup, tok) = if res_r.max <= i32::MAX as i128 {
							(
								quote! {
									let $out = 0;
									{
										const __n = $c_num;
										if (__n > $end - $pos) {
											throw new $perror.NotEnoughData.Error();
										}
										let __left = __n;
										while (__left > 0) {
											const __used = $pos & 7;
											const __take = Math.min(8 - __used, __left);
											const __byte = $data[$pos >> 3];
											const __bits = (__byte >>> (8 - __used - __take)) & ((1 << __take) - 1);
											$out = ($out << __take) | __bits;
											$pos += __take;
											__left -= __take;
										}
									}
								},
								quote!($out),
							)
						} else {
							let final_tok = match res_ti {
								TsInt::Number => quote!(Number($out)),
								TsInt::BigInt => quote!($out),
							};
							(
								quote! {
									let $out = 0n;
									{
										const __n = $c_num;
										if (__n > $end - $pos) {
											throw new $perror.NotEnoughData.Error();
										}
										let __left = __n;
										while (__left > 0) {
											const __used = $pos & 7;
											const __take = Math.min(8 - __used, __left);
											const __byte = $data[$pos >> 3];
											const __bits = (__byte >>> (8 - __used - __take)) & ((1 << __take) - 1);
											$out = ($out << BigInt(__take)) | BigInt(__bits);
											$pos += __take;
											__left -= __take;
										}
									}
								},
								final_tok,
							)
						};
						Ok((
							setup,
							Val {
								tokens: tok,
								ty: IrType::Int(res_r),
							},
						))
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("ReadBits on Bytes wire outside DecodeFrom(Bits)")
					}
				}
			}
			Op::ReadRestBits => {
				let io = &self.io_ident.clone();
				let bits_mod = self.ctx.core.runtime("bits");
				let res = &self.fresh("rbits");
				let setup = quote! {
					const __rrem = $io.remaining();
					const __rout = new $bits_mod.Output();
					let __rleft = __rrem;
					while (__rleft > 0) {
						const __rtake = Math.min(__rleft, 64);
						__rout.write_u64($io.read_u64(__rtake), __rtake);
						__rleft -= __rtake;
					}
					const $res = { bytes: __rout.into_inner(), len: __rrem };
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty: IrType::Bits,
					},
				))
			}
			Op::ChooseBitPattern(patterns) => {
				let io = &self.io_ident.clone();
				let bits_mod = &self.ctx.core.runtime("bits");
				let res_r = IntRange::new(0, patterns.len().saturating_sub(1) as i128);
				if patterns.is_empty() {
					let perror = self.perror();
					return Ok((
						quote!(throw new $perror.NoArmMatched.Error();),
						Val {
							tokens: quote!(0),
							ty: IrType::Int(res_r),
						},
					));
				}
				let all_same_lh = patterns.iter().all(|p| p.lh == patterns[0].lh);
				if all_same_lh {
					let f = if patterns[0].lh {
						"choose_lh"
					} else {
						"choose"
					};
					let lits: Vec<js::Tokens> =
						patterns.iter().map(ts_bit_pattern_literal).collect();
					Ok((
						quote!(),
						Val {
							tokens: quote!($bits_mod.csn1.$f($io, [$(for l in lits join(, ) => $l)])),
							ty: IrType::Int(res_r),
						},
					))
				} else {
					let idx = &self.fresh("chosen");
					let perror = self.perror();
					let mut branches = Vec::with_capacity(patterns.len());
					for (i, pat) in patterns.iter().enumerate() {
						let acc = if pat.lh { "accept_lh" } else { "accept" };
						let lit = ts_bit_pattern_literal(pat);
						let kw = if i == 0 { "if" } else { "else if" };
						branches.push(quote! {
							$kw ($bits_mod.csn1.$acc($io, $lit)) {
								$idx = $(i.to_string());
							}
						});
					}
					let setup = quote! {
						let $idx: number;
						$(for b in branches join($['\r']) => $b)
						else {
							throw new $perror.NoArmMatched.Error();
						}
					};
					Ok((
						setup,
						Val {
							tokens: quote!($idx),
							ty: IrType::Int(res_r),
						},
					))
				}
			}
			Op::Extern { op, .. } => {
				bail!(
					"extern codec op `{}` is not supported by ts_codec emitter",
					op.name()
				)
			}
			other => {
				let stmt = self.emit_op_stmt(other)?;
				Ok((
					stmt,
					Val {
						tokens: quote!(undefined),
						ty: IrType::Unit,
					},
				))
			}
		}
	}
}
