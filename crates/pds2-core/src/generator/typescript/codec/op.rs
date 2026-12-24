use anyhow::{Result, bail, ensure};
use genco::prelude::*;

use crate::codec::shape::Called;
use crate::codec::{
	Block, Endian, FloatTy, IntRange, IrExpr, IrType, Op, block_calls_bits_codec,
};
use crate::generator::layout;
use crate::lang::js;
use crate::specializer::{Direction, Scalar, Wire};

use super::stmt::Tail;
use super::{TsEmitter, TsInt, Val, js_atom, ts_bit_pattern_literal};

impl<'c, 'a> TsEmitter<'c, 'a> {
	/// The statements of a block and its value.
	fn parts(&mut self, blk: &Block) -> Result<(js::Tokens, Val)> {
		let mut stmts = self.stmts_of(blk, &Tail::Drop)?;
		let value = self.emit_expr(&blk.ret)?;
		self.take_before(&mut stmts);
		Ok((layout::lines(stmts), value))
	}

	/// Reads or writes `body` through an input or output named `io`.
	fn through<T>(
		&mut self,
		io: String,
		wire: Wire,
		f: impl FnOnce(&mut Self) -> Result<T>,
	) -> Result<T> {
		let prev_io = std::mem::replace(&mut self.io_ident, io);
		let prev_target = std::mem::replace(&mut self.target, wire);
		let out = f(self)?;
		self.io_ident = prev_io;
		self.target = prev_target;
		Ok(out)
	}

	/// A copy of `len` bits of `io`.
	fn copy_bits(&mut self, io: &str, len: js::Tokens, name: &str) -> js::Tokens {
		let bits = self.ctx.core.runtime("bits");
		let (left, out) = (&self.declare("left"), &self.declare("copy"));
		quote! {
			const $out = new $bits.Output();
			let $left = $(&len);
			while ($left > 0) {
				const n = Math.min($left, 64);
				$out.write_u64($io.read_u64(n), n);
				$left -= n;
			}
			const $name = { bytes: $out.into_inner(), len: $len };
		}
	}

	pub(super) fn emit_op_value(
		&mut self,
		op: &Op,
		expected_ty: Option<&IrType>,
	) -> Result<(js::Tokens, Val)> {
		let io = self.io_ident.clone();
		let io = &io;
		let value = |tokens: js::Tokens, ty: IrType| Ok((quote!(), Val { tokens, ty }));
		match op {
			Op::Eval(e) => Ok((quote!(), self.emit_expr(e)?)),
			Op::If { .. } | Op::Match { .. } => {
				let ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let ident = self.declare("value");
				let mut stmts = vec![quote!(let $(&ident): $(self.ts_ty(&ty));)];
				stmts.extend(self.branches(op, &Tail::Assign(ident.clone()), Some(&ty))?);
				Ok((
					layout::lines(stmts),
					Val {
						tokens: quote!($ident),
						ty,
					},
				))
			}
			Op::WithContext { body, .. } => self.parts(body),
			Op::MapErr { .. } => {
				let ident = self.declare("value");
				let ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let setup = self.emit_caught(&ident, op, &ty)?;
				Ok((
					setup,
					Val {
						tokens: quote!($ident),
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
				let called = Called {
					ty: *ty,
					nominal: *nominal,
					codec,
					args,
				};
				let ty = nominal.unwrap_or(*ty);
				if self.ctx.core.types.is_void(ty) {
					return value(quote!(null), IrType::Pds(ty));
				}
				let call = self.decode_call(&called, quote!($io))?;
				value(call, IrType::Pds(ty))
			}
			Op::Remaining => value(quote!($io.remaining()), IrType::Int(TsInt::JS_LEN)),
			Op::SubInput { len, body } => {
				self.ctx.own_io(Direction::Input)?;
				let n = self.emit_js_number(len)?;
				let sub = self.declare("sub");
				let wire = self.target;
				let (stmts, ret) = self.through(sub.clone(), wire, |em| em.parts(body))?;
				Ok((
					layout::lines([quote!(const $sub = $io.take($n);), stmts]),
					ret,
				))
			}
			Op::CaptureEncode { wire, body } => {
				let captured = self.declare("captured");
				let (output, ty) = match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.own_io(Direction::Output)?;
						}
						(self.ctx.core.runtime("Output"), IrType::Bytes)
					}
					Wire::Bits => {
						ensure!(
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body),
							"more than 128 bits are not put together in TypeScript"
						);
						(quote!($(self.ctx.core.runtime("bits")).Output), IrType::Bits)
					}
				};
				let stmts = self.through(captured.clone(), *wire, |em| em.block(body, &Tail::Drop))?;
				let captured = &captured;
				let mut setup = vec![quote!(const $captured = new $output();)];
				setup.extend(stmts);
				let tokens = match wire {
					Wire::Bytes => quote!($captured.into_inner()),
					Wire::Bits => {
						let len = &self.declare("len");
						setup.push(quote!(const $len = $captured.length;));
						quote!({ bytes: $captured.into_inner(), len: $len })
					}
				};
				Ok((layout::lines(setup), Val { tokens, ty }))
			}
			Op::DecodeFrom { wire, buf, body } => {
				let buf = self.emit_expr(buf)?.tokens;
				let outer = self.target;
				let inner_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ty = IrType::Tuple(vec![inner_ty, IrType::Int(TsInt::JS_LEN)]);
				let sub = &self.declare("sub");
				let framed = &self.declare("value");
				let open = match wire {
					Wire::Bytes => quote!(const $sub = new $(self.ctx.core.runtime("Input"))($buf);),
					Wire::Bits => {
						ensure!(
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body),
							"more than 128 bits are not taken apart in TypeScript"
						);
						let bits = self.ctx.core.runtime("bits");
						let bytes = &self.declare("bytes");
						quote! {
							const $bytes = $buf;
							const $sub = $bits.Input.with_len($bytes.bytes, $bytes.len);
						}
					}
				};
				let (stmts, ret) = self.through(sub.clone(), *wire, |em| em.parts(body))?;
				let ts_ty = self.ts_ty(&ty);
				let read = quote!([$(ret.tokens), $sub.offset]);
				let short = match (outer, wire) {
					(Wire::Bytes, Wire::Bits) => Some(quote!(Math.ceil($sub.needed / 8))),
					(Wire::Bits, Wire::Bytes) => Some(quote!($sub.needed * 8)),
					_ => None,
				};
				let setup = match short {
					None => quote! {
						$open
						$stmts
						const $framed: $ts_ty = $read;
					},
					Some(short) => {
						let errors = self.perror();
						quote! {
							$open
							let $framed: $ts_ty;
							try {
								$stmts
								$framed = $read;
							} catch (e) {
								if (e instanceof $errors.NotEnoughData.Error) {
									$io.expect($short);
								}
								throw e;
							}
						}
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($framed),
						ty,
					},
				))
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.declare("start");
				let mut setup = vec![quote!(const $start = $io.length;)];
				setup.extend(self.block(body, &Tail::Drop)?);
				Ok((
					layout::lines(setup),
					Val {
						tokens: quote!(($io.length - $start)),
						ty: IrType::Int(TsInt::JS_LEN),
					},
				))
			}
			Op::MeasureRead { body } => {
				let start = &self.declare("start");
				let end = &self.declare("end");
				let read = &self.declare("value");
				let consumed = &self.declare("consumed");
				let (stmts, ret) = self.parts(body)?;
				let copy = match self.target {
					Wire::Bytes => quote!(const $consumed = $io.copy_bytes($end - $start);),
					Wire::Bits => self.copy_bits(io, quote!($end - $start), consumed),
				};
				let setup = quote! {
					const $start = $io.offset;
					$stmts
					const $read = $(ret.tokens);
					const $end = $io.offset;
					$io.rewind($start);
					$copy
				};
				Ok((
					setup,
					Val {
						tokens: quote!([$read, $consumed] as const),
						ty: (expected_ty.cloned())
							.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes])),
					},
				))
			}
			Op::TryCommit { body } => {
				let at = &self.declare("at");
				let tried = &self.declare("tried");
				let (stmts, ret) = self.parts(body)?;
				let setup = quote! {
					const $at = $io.offset;
					$stmts
					const $tried = $(ret.tokens);
					if (!$tried[0]) {
						$io.rewind($at);
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($tried),
						ty: expected_ty.cloned().unwrap_or(ret.ty),
					},
				))
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.declare("at");
				let read = &self.declare("value");
				let rest = &self.declare("rest");
				let (ty, copy) = match self.target {
					Wire::Bytes => (
						IrType::Bytes,
						quote!(const $rest = $io.copy_bytes($io.remaining());),
					),
					Wire::Bits => {
						let len = &self.declare("len");
						let copy = self.copy_bits(io, quote!($len), rest);
						(
							IrType::Bits,
							layout::lines([quote!(const $len = $io.remaining();), copy]),
						)
					}
				};
				self.bind(*rest_var, rest.clone(), ty);
				let (stmts, ret) = self.parts(body)?;
				let skip = match self.target {
					Wire::Bytes => "read_bytes",
					Wire::Bits => "skip",
				};
				let setup = quote! {
					const $at = $io.offset;
					$copy
					$io.rewind($at);
					$stmts
					const $read = $(ret.tokens);
					$io.$skip(Number($read[1]));
				};
				Ok((
					setup,
					Val {
						tokens: quote!($read[0]),
						ty: expected_ty.cloned().unwrap_or(IrType::Unit),
					},
				))
			}
			Op::ReadBytes(len) => {
				let n = self.emit_js_number(len)?;
				value(quote!($io.copy_bytes($n)), IrType::Bytes)
			}
			Op::ReadRestBytes => value(quote!($io.copy_bytes($io.remaining())), IrType::Bytes),
			Op::ReadFixed { scalar, endian } => {
				let le = matches!(endian, Endian::Le).to_string();
				let (getter, ty) = match scalar {
					Scalar::U8 => return value(quote!($io.read()), IrType::U8),
					Scalar::Bool => return value(quote!($io.read() !== 0), IrType::Bool),
					Scalar::I8 => {
						return value(quote!((($io.read() << 24) >> 24)), IrType::Int(IntRange::I8));
					}
					Scalar::U16 => ("getUint16", IrType::U16),
					Scalar::I16 => ("getInt16", IrType::Int(IntRange::I16)),
					Scalar::U32 => ("getUint32", IrType::U32),
					Scalar::I32 => ("getInt32", IrType::Int(IntRange::I32)),
					Scalar::U64 => ("getBigUint64", IrType::U64),
					Scalar::I64 => ("getBigInt64", IrType::Int(IntRange::I64)),
					Scalar::F32 => ("getFloat32", IrType::Float(FloatTy::F32)),
					Scalar::F64 => ("getFloat64", IrType::Float(FloatTy::F64)),
					other => bail!("unsupported ReadFixed scalar {other:?}"),
				};
				let size = crate::codec::scalar_byte_width(*scalar)?.to_string();
				value(
					quote!(new DataView($io.copy_bytes($size).buffer).$getter(0, $le)),
					ty,
				)
			}
			Op::Utf8Decode(e) => {
				let bytes = self.emit_expr(e)?.tokens;
				let decode = self.ctx.core.runtime("utf8_decode");
				value(quote!($decode($bytes)), IrType::String)
			}
			Op::ReadBits(count) => {
				ensure!(self.target == Wire::Bits, "bits are read from bytes");
				let n = self.emit_js_number(count)?;
				let width = self.expr_range(count).max;
				let range = self.op_range(op);
				value(
					match (TsInt::from_range(range), width <= 32) {
						(TsInt::Number, true) => quote!($io.read($n)),
						(TsInt::Number, false) => quote!(Number($io.read_u64($n))),
						(TsInt::BigInt, _) => quote!($io.read_u64($n)),
					},
					IrType::Int(range),
				)
			}
			Op::ReadRestBits => {
				let len = &self.declare("len");
				let rest = &self.declare("rest");
				let copy = self.copy_bits(io, quote!($len), rest);
				Ok((
					layout::lines([quote!(const $len = $io.remaining();), copy]),
					Val {
						tokens: quote!($rest),
						ty: IrType::Bits,
					},
				))
			}
			Op::ChooseBitPattern(patterns) => {
				let bits = &self.ctx.core.runtime("bits");
				let ty = IrType::Int(IntRange::new(
					0,
					patterns.len().saturating_sub(1) as i128,
				));
				let same = patterns.iter().all(|p| p.lh == patterns[0].lh);
				if same && !patterns.is_empty() {
					let choose = match patterns[0].lh {
						true => "choose_lh",
						false => "choose",
					};
					let lits = patterns.iter().map(ts_bit_pattern_literal).collect();
					return value(
						quote!($bits.csn1.$choose($io, $(layout::array("[", lits)))),
						ty,
					);
				}
				let chosen = &self.declare("chosen");
				let errors = self.perror();
				let mut whole = quote!();
				for (i, pat) in patterns.iter().enumerate() {
					let accept = if pat.lh { "accept_lh" } else { "accept" };
					let lit = ts_bit_pattern_literal(pat);
					whole.append(quote! {
						if ($bits.csn1.$accept($io, $lit)) {
							$chosen = $(i.to_string());
						} else$[' ']
					});
				}
				whole.append(layout::block(vec![
					quote!(throw new $errors.NoArmMatched.Error();),
				]));
				Ok((
					layout::lines([quote!(let $chosen: number;), whole]),
					Val {
						tokens: quote!($chosen),
						ty,
					},
				))
			}
			Op::Extern { op, .. } => {
				bail!("codec operation {:?} is not generated in TypeScript", op.name())
			}
			other => {
				let stmts = self.emit_op_stmt(other)?;
				Ok((
					layout::lines(stmts),
					Val {
						tokens: quote!(undefined),
						ty: IrType::Unit,
					},
				))
			}
		}
	}

	/// Reads `ident`, telling one error as another.
	pub(super) fn emit_caught(&mut self, ident: &str, op: &Op, ty: &IrType) -> Result<js::Tokens> {
		let Op::MapErr {
			body,
			match_runtime,
			new_err,
		} = op
		else {
			bail!("{op:?} catches no errors");
		};
		let stmts = self.block(body, &Tail::Assign(ident.to_owned()))?;
		let errors = self.perror();
		let mapped = self.emit_error(new_err)?;
		Ok(quote! {
			let $ident: $(self.ts_ty(ty));
			try $(layout::block(stmts)) catch (e) {
				if (e instanceof $errors.$(*match_runtime).Error) {
					throw $mapped;
				}
				throw e;
			}
		})
	}

	/// An integer which its type may not hold, checked where values are written.
	pub(super) fn emit_narrowed(&mut self, val: &IrExpr, fits: IntRange) -> Result<js::Tokens> {
		let v = self.emit_js_number(val)?;
		if self.mode != super::Mode::Encode || fits.max >= i128::from(i32::MAX) {
			return Ok(v);
		}
		let err = match self.ctx.core.thrown_id("LengthOverflow") {
			Ok(id) => quote!($(self.ctx.core.names.item(id, "Error"))),
			Err(_) => quote!($(self.perror()).IntegerOverflow.Error),
		};
		self.before.push(quote! {
			if ($(js_atom(v.clone())) > $(fits.max.to_string())) {
				throw new $err();
			}
		});
		Ok(v)
	}
}
