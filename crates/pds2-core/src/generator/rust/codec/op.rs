use anyhow::{Result, anyhow, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::shape::{Called, only_decodes};
use crate::codec::{
	Endian, FloatTy, IntRange, IrConst, IrExpr, IrType, Op, block_calls_bits_codec, block_diverges,
};
use crate::generator::layout::{self, text};
use crate::specializer::{Direction, Scalar, Wire};

use super::{
	RustEmitter, RustInt, Val, rust_bit_pattern_literal, rust_block,
	rust_scalar_ty,
};

/// `value` as a block, which it may be already.
pub(super) fn braced(value: rust::Tokens) -> rust::Tokens {
	match text(&value).starts_with('{') {
		true => value,
		false => rust_block(value),
	}
}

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
				let other = match text(&e_owned).starts_with("if ") {
					true => e_owned,
					false => braced(e_owned),
				};
				Ok(Val {
					tokens: quote!(if $cb $(braced(t_owned)) else $other),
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
				ensure!(
					*match_runtime == "NotEnoughData",
					"{match_runtime} is not told from other errors in Rust"
				);
				let mapped = self.emit_error(new_err)?;
				let ce = rust::import("crate::pds", "CodecError");
				let ret_ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let read = match only_decodes(body) {
					Some(called) => {
						let io = self.io_ident.clone();
						self.decode_call(&called, quote!($io))?
					}
					None => {
						let (stmts, ret) = self.emit_block_parts(body)?;
						let ret = self.as_owned(ret)?;
						let presult = self.ctx.core.names.result();
						let block = layout::block(vec![stmts, quote!(Ok($ret))]);
						quote!((|| -> $presult<$(self.rust_ty(&ret_ty))> $block)())
					}
				};
				let arms = vec![quote!(true => $mapped,), quote!(false => e,)];
				Ok(Val {
					tokens: quote!($read.map_err(|e| match $ce::is_not_enough_data(&e) $(layout::block(arms)))?),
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
				let called = Called {
					ty: *ty,
					nominal: *nominal,
					codec,
					args,
				};
				let tokens = match self.fixed {
					true => self.read_fixed(&called, true)?,
					false => {
						let io = self.io_ident.clone();
						let call = self.decode_call(&called, quote!($io))?;
						quote!($call?)
					}
				};
				Ok(Val {
					tokens,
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
				let sub = self.declare("sub");
				let outer = std::mem::replace(&mut self.io_ident, sub.clone());
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.io_ident = outer.clone();
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let $sub = &mut $outer.take($l_usize)?;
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
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.requirements.own_io(
								Direction::Output,
								self.ctx.core.types,
								self.ctx.core.id,
							)?;
						}
						let cap_buf = self.declare("captured");
						let cap_ident = self.declare("out");
						let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, Wire::Bytes);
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
						ensure!(
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body),
							"more than 128 bits are not put together in Rust"
						);
						let cap = self.declare("bits");
						let prev_io = std::mem::replace(&mut self.io_ident, format!("(&mut {cap})"));
						let prev_target =
							std::mem::replace(&mut self.target, Wire::Bits);
						let body_tok = self.emit_block_stmts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let cap = &cap;
						Ok(Val {
							tokens: rust_block(quote! {
								let mut $cap = crate::pds::bits::Output::new();
								$body_tok
								let len = $cap.len();
								($cap.into_inner(), len)
							}),
							ty,
							is_ref: false,
						})
					}
				}
			}
			Op::DecodeFrom { wire, buf, body } => {
				let bv = self.emit_expr(buf)?;
				let b_owned = self.as_owned(bv)?;
				let outer_wire = self.target;
				let outer_io = &self.io_ident.clone();
				let inner_ret_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ret_ty = IrType::Tuple(vec![inner_ret_ty.clone(), IrType::Int(IntRange::U63)]);
				match wire {
					Wire::Bytes => {
						let sub_buf = self.declare("framed");
						let sub_ident = self.declare("sub");
						let buf_ident = self.declare("bytes");
						let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, Wire::Bytes);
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
							quote!(.map_err(|e| if $ce::is_not_enough_data(&e) { $outer_io.short($sub_buf.needed() * 8).into() } else { e }))
						} else {
							quote!()
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let $buf_ident = $b_owned;
								let mut $sub_buf = crate::pds::Input::new(&$buf_ident);
								let value = {
									let $sub_ident = &mut $sub_buf;
									(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
										$stmts
										Ok($ret_owned)
									})()
								}$err_map?;
								(value, $sub_buf.offset() as u64)
							}),
							ty: ret_ty,
							is_ref: false,
						})
					}
					Wire::Bits => {
						ensure!(
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body),
							"more than 128 bits are not taken apart in Rust"
						);
						let sub_buf = &self.declare("framed");
						let sub_ident = &self.declare("sub");
						let buf_ident = &self.declare("bits");
						let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, Wire::Bits);
						let (stmts, ret) = self.emit_block_parts(body)?;
						let ret_owned = self.as_owned(ret)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let presult = self.ctx.core.names.result();
						let err_map = if outer_wire == Wire::Bytes {
							let ce = rust::import("crate::pds", "CodecError");
							quote!(.map_err(|e| if $ce::is_not_enough_data(&e) { $outer_io.short($sub_buf.needed().div_ceil(8)).into() } else { e }))
						} else {
							quote!()
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let $buf_ident = $b_owned;
								let mut $sub_buf = crate::pds::bits::Input::with_len(&$buf_ident.0, $buf_ident.1);
								let value = {
									let $sub_ident = &mut $sub_buf;
									(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
										$stmts
										Ok($ret_owned)
									})()
								}$err_map?;
								(value, $sub_buf.offset() as u64)
							}),
							ty: ret_ty,
							is_ref: false,
						})
					}
				}
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.declare("start");
				let io = &self.io_ident.clone();
				let body_tok = self.emit_block_stmts(body)?;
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
				let start = &self.declare("start");
				let end = &self.declare("end");
				let consumed = &self.declare("consumed");
				let value = &self.declare("value");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_owned = self.as_owned(ret)?;
				let ret_ty = expected_ty
					.cloned()
					.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes]));
				let val_bind = quote!(let $value = $ret_owned;);
				let val_ref = quote!($value);
				match self.target {
					Wire::Bytes => Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io.offset();
							$stmts
							$val_bind
							let $end = $io.offset();
							$io.rewind($start);
							let $consumed = $io.u8_slice($end - $start)?.to_vec();
							($val_ref, $consumed)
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
							let mut $consumed = crate::pds::bits::Output::new();
							let mut left = $end - $start;
							while left > 0 {
								let n = left.min(64) as u32;
								$consumed.write($io.read(n)?, n);
								left -= n as usize;
							}
							($val_ref, ($consumed.into_inner(), $end - $start))
						}),
						ty: ret_ty,
						is_ref: false,
					}),
				}
			}
			Op::TryCommit { body } => {
				let start = &self.declare("at");
				let tried = &self.declare("tried");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let $start = $io.offset();
						$stmts
						let $tried = $ret_owned;
						if !$tried.0 {
							$io.rewind($start);
						}
						$tried
					}),
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.declare("at");
				let io = &self.io_ident.clone();
				let rest_ident = self.declare("rest");
				let wire = self.target;
				let rest_ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				let prev_vars = self.vars.clone();
				self.bind(*rest_var, rest_ident.clone(), rest_ty, false);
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
							let (value, consumed) = $ret_owned;
							$io.u8_slice(consumed as usize)?;
							value
						}),
						ty: ret_ty,
						is_ref: false,
					}),
					Wire::Bits => Ok(Val {
						tokens: rust_block(quote! {
							let $at = $io.offset();
							let len = $io.remaining();
							let mut bits = crate::pds::bits::Output::new();
							let mut left = len;
							while left > 0 {
								let n = left.min(64) as u32;
								bits.write($io.read(n)?, n);
								left -= n as usize;
							}
							$io.rewind($at);
							let $rest_ident: (Vec<u8>, usize) = (bits.into_inner(), len);
							$stmts
							let (value, consumed) = $ret_owned;
							$io.skip(consumed as usize)?;
							value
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
					tokens: quote!($io.u8_slice($l_usize)?),
					ty: IrType::Bytes,
					is_ref: true,
				})
			}
			Op::ReadRestBytes => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.rest()),
					ty: IrType::Bytes,
					is_ref: true,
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
				let err = rust::import("crate::pds", "Error");
				let kind = rust::import("crate::pds", "InvalidUtf8");
				let read = match self.ctx.view {
					true => quote!(std::str::from_utf8($(v.tokens))),
					false => quote!(String::from_utf8($(self.as_owned(v)?))),
				};
				Ok(Val {
					tokens: quote!($read.map_err(|_| $err::from($kind {}))?),
					ty: IrType::String,
					is_ref: self.ctx.view,
				})
			}
			Op::ReadBits(count) => {
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let res_r = self.op_range(op);
				let res_ri = RustInt::from_range(res_r);
				let res_name = res_ri.name();
				match self.target {
					Wire::Bits => {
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
					Wire::Bytes => {
						bail!("ReadBits on Bytes wire outside DecodeFrom(Bits)")
					}
				}
			}
			Op::ReadRestBits => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: rust_block(quote! {
						let len = $io.remaining();
						let mut bits = crate::pds::bits::Output::new();
						let mut left = len;
						while left > 0 {
							let n = left.min(64) as u32;
							bits.write($io.read(n)?, n);
							left -= n as usize;
						}
						(bits.into_inner(), len)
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
						tokens: quote!($chooser($io, &[$(for l in lits join(, ) => $l)])?),
						ty: IrType::Int(IntRange::U63),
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
			Op::Extern { op, args } => {
				let args = (args.iter())
					.map(|e| {
						let v = self.emit_expr(e)?;
						self.as_owned(v)
					})
					.collect::<Result<Vec<_>>>()?;
				Ok(Val {
					tokens: op.emit_rust(&self.io_ident, &args)?,
					ty: expected_ty.cloned().unwrap_or(IrType::Unit),
					is_ref: false,
				})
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
