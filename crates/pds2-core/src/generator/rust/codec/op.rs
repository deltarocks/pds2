use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::{
	Endian, FloatTy, IntRange, IrConst, IrExpr, IrType, Op, block_calls_bits_codec, block_diverges,
};
use crate::specializer::{CodecCx, Direction, Scalar, Wire};

use super::{
	Mode, RustEmitter, RustInt, Val, VarInfo, WireTarget, rust_bit_pattern_literal, rust_block,
	rust_scalar_ty,
};

impl<'c, 'a> RustEmitter<'c, 'a> {
	pub(super) fn emit_op(&mut self, op: &Op, expected_ty: Option<&IrType>) -> Result<Val> {
		match op {
			Op::Eval(e) => self.emit_expr(e),
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					return self.emit_block_expr(then_blk);
				}
				let c = self.emit_expr(cond)?;
				let cb = self.as_owned(c)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let tb = self.emit_block_expr(then_blk)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let eb = self.emit_block_expr(else_blk)?;
				self.range_env = saved_env;
				let (ty, t_owned, e_owned) = match (Self::val_rust_int(&tb), Self::val_rust_int(&eb))
				{
					(Some(ti), Some(ei)) => {
						let target = RustInt::common(ti, ei);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(tb, target)?,
							self.cast_val_to_int(eb, target)?,
						)
					}
					_ => {
						let ty = if block_diverges(then_blk) {
							eb.ty.clone()
						} else if block_diverges(else_blk) {
							tb.ty.clone()
						} else {
							expected_ty.cloned().unwrap_or_else(|| tb.ty.clone())
						};
						(ty, self.as_owned(tb)?, self.as_owned(eb)?)
					}
				};
				Ok(Val {
					tokens: quote! {
						if $cb {
							$t_owned
						} else {
							$e_owned
						}
					},
					ty,
					is_ref: false,
				})
			}
			Op::Match { scrutinee, arms } => self.emit_match_expr(scrutinee, arms, expected_ty),
			Op::WithContext { body, .. } => self.emit_block_expr(body),
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => {
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = if block_diverges(body) {
					expected_ty.cloned().unwrap_or(IrType::Unit)
				} else {
					ret.ty.clone()
				};
				let ret_owned = self.as_owned(ret)?;
				let presult = self.ctx.core.names.result();
				let mapped = self.emit_error(new_err)?;
				let check = if *match_runtime == "NotEnoughData" {
					let ce = rust::import("crate::pds", "CodecError");
					quote!($ce::is_not_enough_data(&__e))
				} else {
					quote!(matches!(&__e, __e if format!("{__e:?}").contains($(quoted(*match_runtime)))))
				};
				Ok(Val {
					tokens: quote! {
						(|| -> $presult<$(self.rust_ty(&ret_ty))> {
							$stmts
							Ok($ret_owned)
						})().map_err(|__e| if $check { $mapped } else { __e })?
					},
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			} => {
				let call_ty = nominal.unwrap_or(*ty);
				if self.ctx.core.types.is_void(call_ty) {
					return Ok(Val {
						tokens: quote!(()),
						ty: IrType::Pds(call_ty),
						is_ref: false,
					});
				}
				let de_fn = if *codec == self.ctx.codec() {
					self.ctx.core.names.deserialize(call_ty)
				} else {
					let name = if self.ctx.core.names.guarded(call_ty) {
						"deserialize_guarded"
					} else {
						"deserialize"
					};
					self.ctx.core.names.codec_fn(call_ty, name, Some(codec))
				};
				let io = self.io_ident.clone();
				let def_params = &self.ctx.core.types[call_ty].params;
				let call = if def_params.is_empty() {
					quote!($de_fn($io)?)
				} else {
					let args_ty = self.ctx.core.names.item(call_ty, "Args");
					let mut fields = Vec::with_capacity(def_params.len());
					for (pname, pty) in def_params {
						let (_, arg_expr) = args
							.iter()
							.find(|(n, _)| n == pname)
							.ok_or_else(|| anyhow!("missing arg {pname:?} for decode call"))?;
						let av = self.emit_expr(arg_expr)?;
						let av = if pty.is_valid() {
							self.coerce_rust_val(av, *pty)?
						} else {
							let owned = self.emit_usize_len(arg_expr, true)?;
							Val {
								tokens: owned,
								ty: IrType::Int(IntRange::U63),
								is_ref: false,
							}
						};
						let av_ref = self.as_ref(av);
						let fname = self.ctx.core.names.arg(call_ty, pname.as_str());
						fields.push(quote!($fname: $av_ref));
					}
					quote!($de_fn($io, $args_ty { $(for f in fields join(, ) => $f) })?)
				};
				Ok(Val {
					tokens: call,
					ty: IrType::Pds(call_ty),
					is_ref: false,
				})
			}
			Op::Remaining => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.remaining() as u64),
					ty: IrType::Int(IntRange::U63),
					is_ref: false,
				})
			}
			Op::SubInput { len, body } => {
				let l_usize = self.emit_usize_len(len, true)?;
				let sub_buf = self.fresh("sub_buf");
				let sub_ident = self.fresh("sub");
				let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.io_ident = prev_io;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				let outer = &self.io_ident;
				let sub_buf = &sub_buf;
				let sub_ident = &sub_ident;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut $sub_buf = $outer.take($l_usize)?;
						let $sub_ident = &mut $sub_buf;
						$stmts
						$ret_owned
					}),
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::CaptureEncode { wire, body } => {
				let ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				if self.mode == Mode::Size {
					let sz_ident = self.fresh("cap_sz");
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_target = std::mem::replace(&mut self.target, WireTarget::Outer(*wire));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.target = prev_target;
					let sz_ident = &sz_ident;
					return Ok(Val {
						tokens: rust_block(quote! {
							let mut $sz_ident: usize = 0;
							$body_tok
							$sz_ident
						}),
						ty,
						is_ref: false,
					});
				}
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.requirements.own_io(
								Direction::Output,
								self.ctx.core.types,
								self.ctx.core.id,
							)?;
						}
						let cap_buf = self.fresh("cap_buf");
						let cap_ident = self.fresh("cap");
						let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let body_tok = self.emit_block_stmts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let cap_buf = &cap_buf;
						let cap_ident = &cap_ident;
						Ok(Val {
							tokens: rust_block(quote! {
								let mut $cap_buf = crate::pds::Output::new();
								let $cap_ident = &mut $cap_buf;
								$body_tok
								$cap_buf.into_inner()
							}),
							ty,
							is_ref: false,
						})
					}
					Wire::Bits => {
						let needs_bits_crate =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits_crate {
							let cap_buf = self.fresh("cap_buf");
							let cap_ident = self.fresh("cap");
							let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let cap_buf = &cap_buf;
							let cap_ident = &cap_ident;
							Ok(Val {
								tokens: rust_block(quote! {
									let mut $cap_buf = crate::pds::bits::Output::new();
									let $cap_ident = &mut $cap_buf;
									$body_tok
									let __cap_len = $cap_buf.len();
									($cap_buf.into_inner(), __cap_len)
								}),
								ty,
								is_ref: false,
							})
						} else {
							let cap_ident = self.fresh("bits");
							let buf = &format!("{cap_ident}_buf");
							let len = &format!("{cap_ident}_len");
							let prev_io = std::mem::replace(&mut self.io_ident, cap_ident);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							Ok(Val {
								tokens: rust_block(quote! {
									let mut $buf: Vec<u8> = Vec::new();
									let mut $len: usize = 0;
									$body_tok
									($buf, $len)
								}),
								ty,
								is_ref: false,
							})
						}
					}
				}
			}
			Op::DecodeFrom { wire, buf, body } => {
				let bv = self.emit_expr(buf)?;
				let b_owned = self.as_owned(bv)?;
				let outer_wire = self.target.wire();
				let outer_io = &self.io_ident.clone();
				let inner_ret_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ret_ty = IrType::Tuple(vec![inner_ret_ty.clone(), IrType::Int(IntRange::U63)]);
				match wire {
					Wire::Bytes => {
						let sub_buf = self.fresh("dec_in_buf");
						let sub_ident = self.fresh("dec_in");
						let buf_ident = self.fresh("dec_buf");
						let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let (stmts, ret) = self.emit_block_parts(body)?;
						let ret_owned = self.as_owned(ret)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let presult = self.ctx.core.names.result();
						let sub_buf = &sub_buf;
						let sub_ident = &sub_ident;
						let buf_ident = &buf_ident;
						let err_map = if outer_wire == Wire::Bits {
							let ce = rust::import("crate::pds", "CodecError");
							quote!(.map_err(|__e| if $ce::is_not_enough_data(&__e) { $outer_io.short($sub_buf.needed() * 8).into() } else { __e }))
						} else {
							quote!()
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let $buf_ident = $b_owned;
								let mut $sub_buf = crate::pds::Input::new(&$buf_ident);
								let __val = {
									let $sub_ident = &mut $sub_buf;
									(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
										$stmts
										Ok($ret_owned)
									})()
								}$err_map?;
								(__val, $sub_buf.offset() as u64)
							}),
							ty: ret_ty,
							is_ref: false,
						})
					}
					Wire::Bits => {
						let needs_bits_crate =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits_crate {
							let sub_buf = self.fresh("dec_in_buf");
							let sub_ident = self.fresh("dec_in");
							let buf_ident = self.fresh("dec_buf");
							let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let (stmts, ret) = self.emit_block_parts(body)?;
							let ret_owned = self.as_owned(ret)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let presult = self.ctx.core.names.result();
							let sub_buf = &sub_buf;
							let sub_ident = &sub_ident;
							let buf_ident = &buf_ident;
							let err_map = if outer_wire == Wire::Bytes {
								let ce = rust::import("crate::pds", "CodecError");
								quote!(.map_err(|__e| if $ce::is_not_enough_data(&__e) { $outer_io.short($sub_buf.needed().div_ceil(8)).into() } else { __e }))
							} else {
								quote!()
							};
							Ok(Val {
								tokens: rust_block(quote! {
									let $buf_ident = $b_owned;
									let mut $sub_buf = crate::pds::bits::Input::with_len(&$buf_ident.0, $buf_ident.1);
									let __val = {
										let $sub_ident = &mut $sub_buf;
										(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
											$stmts
											Ok($ret_owned)
										})()
									}$err_map?;
									(__val, $sub_buf.offset() as u64)
								}),
								ty: ret_ty,
								is_ref: false,
							})
						} else {
							let dec_ident = self.fresh("bits");
							let data = &format!("{dec_ident}_data");
							let end = &format!("{dec_ident}_end");
							let pos = &format!("{dec_ident}_pos");
							let prev_io = std::mem::replace(&mut self.io_ident, dec_ident);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let (stmts, ret) = self.emit_block_parts(body)?;
							let ret_owned = self.as_owned(ret)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							Ok(Val {
								tokens: rust_block(quote! {
									let ($data, $end) = $b_owned;
									let mut $pos: usize = 0;
									$stmts
									($ret_owned, $pos as u64)
								}),
								ty: ret_ty,
								is_ref: false,
							})
						}
					}
				}
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.fresh("start");
				let io = &self.io_ident.clone();
				let body_tok = self.emit_block_stmts(body)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io;
							$body_tok
							($io - $start) as u64
						}),
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: rust_block(quote! {
						let $start = $io.len();
						$body_tok
						($io.len() - $start) as u64
					}),
					ty: IrType::Int(IntRange::U63),
					is_ref: false,
				})
			}
			Op::MeasureRead { body } => {
				let start = &self.fresh("start");
				let end = &self.fresh("end");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_owned = self.as_owned(ret)?;
				let ret_ty = expected_ty
					.cloned()
					.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes]));
				let ret_str = ret_owned.to_string().unwrap_or_default();
				let (val_bind, val_ref) = if self.immut_idents.contains(ret_str.trim()) {
					(quote!(), ret_owned)
				} else {
					(quote!(let __val = $ret_owned;), quote!(__val))
				};
				match self.target.wire() {
					Wire::Bytes => Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io.offset();
							$stmts
							$val_bind
							let $end = $io.offset();
							$io.rewind($start);
							let __consumed = $io.u8_slice($end - $start)?.to_vec();
							($val_ref, __consumed)
						}),
						ty: ret_ty,
						is_ref: false,
					}),
					Wire::Bits => Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io.offset();
							$stmts
							$val_bind
							let $end = $io.offset();
							$io.rewind($start);
							let mut __consumed_out = crate::pds::bits::Output::new();
							let mut __left = $end - $start;
							while __left > 0 {
								let __take = __left.min(64) as u32;
								__consumed_out.write($io.read(__take)?, __take);
								__left -= __take as usize;
							}
							($val_ref, (__consumed_out.into_inner(), $end - $start))
						}),
						ty: ret_ty,
						is_ref: false,
					}),
				}
			}
			Op::TryCommit { body } => {
				let start = &self.fresh("at");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let $start = $io.offset();
						$stmts
						let __res = $ret_owned;
						if !__res.0 {
							$io.rewind($start);
						}
						__res
					}),
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.fresh("at");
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
						is_ref: false,
					},
				);
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_owned = self.as_owned(ret)?;
				self.vars = prev_vars;
				let ret_ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let rest_ident = &rest_ident;
				match wire {
					Wire::Bytes => Ok(Val {
						tokens: rust_block(quote! {
							let $at = $io.offset();
							let $rest_ident: Vec<u8> = $io.rest().to_vec();
							$io.rewind($at);
							$stmts
							let (__val, __consume) = $ret_owned;
							$io.u8_slice(__consume as usize)?;
							__val
						}),
						ty: ret_ty,
						is_ref: false,
					}),
					Wire::Bits => Ok(Val {
						tokens: rust_block(quote! {
							let $at = $io.offset();
							let __rem = $io.remaining();
							let mut __peek_out = crate::pds::bits::Output::new();
							let mut __left = __rem;
							while __left > 0 {
								let __take = __left.min(64) as u32;
								__peek_out.write($io.read(__take)?, __take);
								__left -= __take as usize;
							}
							$io.rewind($at);
							let $rest_ident: (Vec<u8>, usize) = (__peek_out.into_inner(), __rem);
							$stmts
							let (__val, __consume) = $ret_owned;
							$io.skip(__consume as usize)?;
							__val
						}),
						ty: ret_ty,
						is_ref: false,
					}),
				}
			}
			Op::ReadBytes(len) => {
				let l_usize = self.emit_usize_len(len, true)?;
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.u8_slice($l_usize)?.to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			Op::ReadRestBytes => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.rest().to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			Op::ReadFixed { scalar, endian } => {
				let io = &self.io_ident;
				let rty = rust_scalar_ty(*scalar)?;
				let method = match endian {
					Endian::Be => "from_be_bytes",
					Endian::Le => "from_le_bytes",
				};
				let (ty, tok) = match scalar {
					Scalar::F32 => (
						IrType::Float(FloatTy::F32),
						quote!(f32::$method($io.exact()?)),
					),
					Scalar::F64 => (
						IrType::Float(FloatTy::F64),
						quote!(f64::$method($io.exact()?)),
					),
					Scalar::Bool => (
						IrType::Bool,
						quote!(u8::$method($io.exact()?) != 0),
					),
					s => {
						let ri = RustInt::from_scalar(*s)
							.ok_or_else(|| anyhow!("non-numeric scalar {s:?}"))?;
						(
							IrType::Int(ri.range()),
							quote!($rty::$method($io.exact()?)),
						)
					}
				};
				Ok(Val {
					tokens: tok,
					ty,
					is_ref: false,
				})
			}
			Op::Utf8Decode(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				let err = rust::import("crate::pds", "Error");
				let kind = rust::import("crate::pds", "InvalidUtf8");
				Ok(Val {
					tokens: quote!(String::from_utf8($owned).map_err(|_| $err::from($kind {}))?),
					ty: IrType::String,
					is_ref: false,
				})
			}
			Op::ReadBits(count) => {
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let res_r = self.op_range(op);
				let res_ri = RustInt::from_range(res_r);
				let res_name = res_ri.name();
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						let io = &self.io_ident;
						let tok = if res_ri == RustInt::U64 {
							quote!($io.read($c_u32)?)
						} else {
							quote!($io.read($c_u32)? as $res_name)
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(res_ri.range()),
							is_ref: false,
						})
					}
					WireTarget::InlineBits => {
						let data = &format!("{}_data", self.io_ident);
						let end = &format!("{}_end", self.io_ident);
						let pos = &format!("{}_pos", self.io_ident);
						let short = self.pds_error("NotEnoughData");
						let out_expr = if res_ri == RustInt::U64 {
							quote!(__out)
						} else {
							quote!(__out as $res_name)
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let __n: u32 = $c_u32;
								if (__n as usize) > $end.saturating_sub($pos) {
									return Err($short);
								}
								let mut __left = __n;
								let mut __out = 0u64;
								while __left > 0 {
									let __used = ($pos % 8) as u32;
									let __take = (8 - __used).min(__left);
									let __byte = u32::from($data[$pos / 8]);
									let __bits = (__byte >> (8 - __used - __take)) & ((1u32 << __take) - 1);
									__out = (__out << __take) | u64::from(__bits);
									$pos += __take as usize;
									__left -= __take;
								}
								$out_expr
							}),
							ty: IrType::Int(res_ri.range()),
							is_ref: false,
						})
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("ReadBits on Bytes wire outside DecodeFrom(Bits)")
					}
				}
			}
			Op::ReadRestBits => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: rust_block(quote! {
						let __rem = $io.remaining();
						let mut __out = crate::pds::bits::Output::new();
						let mut __left = __rem;
						while __left > 0 {
							let __take = __left.min(64) as u32;
							__out.write($io.read(__take)?, __take);
							__left -= __take as usize;
						}
						(__out.into_inner(), __rem)
					}),
					ty: IrType::Bits,
					is_ref: false,
				})
			}
			Op::ChooseBitPattern(patterns) => {
				let io = &self.io_ident;
				let res_r = IntRange::new(0, patterns.len().saturating_sub(1) as i128);
				let res_ri = RustInt::from_range(res_r);
				let res_name = res_ri.name();
				if patterns.is_empty() {
					let err = self.pds_error("NoArmMatched");
					return Ok(Val {
						tokens: quote!((return Err($err))),
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					});
				}
				let all_same_lh = patterns.iter().all(|p| p.lh == patterns[0].lh);
				if all_same_lh {
					let chooser = rust::import(
						"crate::pds::bits::csn1",
						if patterns[0].lh { "choose_lh" } else { "choose" },
					);
					let lits: Vec<rust::Tokens> =
						patterns.iter().map(rust_bit_pattern_literal).collect();
					Ok(Val {
						tokens: quote!($chooser($io, &[$(for l in lits join(, ) => $l)])? as $res_name),
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					})
				} else {
					let mut checks = Vec::with_capacity(patterns.len());
					for (i, pat) in patterns.iter().enumerate() {
						let acc = rust::import(
							"crate::pds::bits::csn1",
							if pat.lh { "accept_lh" } else { "accept" },
						);
						let lit = rust_bit_pattern_literal(pat);
						checks.push(quote! {
							if $acc($io, $lit)? {
								break $(format!("{i}{res_name}"));
							}
						});
					}
					let err = self.pds_error("NoArmMatched");
					Ok(Val {
						tokens: quote! {
							loop {
								$(for c in checks join($['\r']) => $c)
								return Err($err);
							}
						},
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					})
				}
			}
			Op::Extern { op, .. } => {
				bail!(
					"extern codec op `{}` is not supported by rust_codec emitter",
					op.name()
				)
			}
			other => {
				let stmt = self.emit_op_stmt(other)?;
				Ok(Val {
					tokens: rust_block(stmt),
					ty: IrType::Unit,
					is_ref: false,
				})
			}
		}
	}
}
