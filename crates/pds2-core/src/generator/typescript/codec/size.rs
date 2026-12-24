use anyhow::{Result, bail};
use genco::prelude::*;

use crate::codec::shape::{is_message, nests, only_encodes, constant_len, constant_size, filled_to, implicit, map_write, sizes_by, unsigned_varint, writes};
use crate::codec::{
	Block, IntBinOp, IrExpr, IrPattern, Op, Stmt, block_is_fail, const_int_of, expr_uses_param,
	match_len_encode_stmt, scalar_byte_width,
};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::js;
use crate::specializer::{CodecCx, Wire};

use super::stmt::Tail;
use super::{TsEmitter, js_atom, ts_tokens_mention_ident};

#[derive(Default)]
struct Sum {
	fixed: usize,
	parts: Vec<js::Tokens>,
}

impl Sum {
	fn is_empty(&self) -> bool {
		self.fixed == 0 && self.parts.is_empty()
	}
	fn parts(self) -> Vec<js::Tokens> {
		let mut parts = self.parts;
		if self.fixed > 0 || parts.is_empty() {
			parts.insert(0, quote!($(self.fixed.to_string())));
		}
		parts
	}
	fn tokens(self) -> js::Tokens {
		quote!($(for p in self.parts() join( + ) => $p))
	}
}

impl TsEmitter<'_, '_> {
	/// The statements returning the size `blk` writes.
	pub(super) fn size_stmts(&mut self, blk: &Block) -> Result<Vec<js::Tokens>> {
		self.scoped(|em| {
			let mut out = Vec::new();
			let mut sum = Sum::default();
			let mut i = 0;
			while i < blk.stmts.len() {
				let last = i + 1 == blk.stmts.len();
				if last
					&& let Stmt::Do(op @ Op::Match { scrutinee, arms }) = &blk.stmts[i]
					&& !expr_uses_param(scrutinee, &em.param_vars)
				{
					let before = (sum.fixed, std::mem::take(&mut sum.parts));
					let _ = op;
					out.extend(em.size_match(scrutinee, arms, &before)?);
					return Ok(out);
				}
				i += em.sum_stmt(blk, i, &mut out, &mut sum)?;
			}
			em.take_before(&mut out);
			let value = layout::fill(sum.parts(), "+", layout::TS_TAB + 7, 1, quote!(;));
			out.push(quote!(return $value));
			Ok(out)
		})
	}

	fn size_match(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		before: &(usize, Vec<js::Tokens>),
	) -> Result<Vec<js::Tokens>> {
		self.match_with(scrutinee, arms, &Tail::Return, &|em, blk| {
			if block_is_fail(blk) {
				return em.block(blk, &Tail::Drop);
			}
			em.scoped(|em| {
				let mut out = Vec::new();
				let mut sum = Sum {
					fixed: before.0,
					parts: before.1.clone(),
				};
				em.sum_block(blk, &mut out, &mut sum)?;
				em.take_before(&mut out);
				let value = layout::fill(sum.parts(), "+", 2 * layout::TS_TAB + 7, 2, quote!(;));
				out.push(quote!(return $value));
				Ok(out)
			})
		})
	}

	/// The size `blk` writes as one expression.
	pub(super) fn size_value(&mut self, blk: &Block, lets: &mut Vec<js::Tokens>) -> Result<js::Tokens> {
		self.scoped(|em| {
			let mut sum = Sum::default();
			em.sum_block(blk, lets, &mut sum)?;
			em.take_before(lets);
			Ok(sum.tokens())
		})
	}

	/// A size summed up by statements, for blocks most parts of which may be absent.
	pub(super) fn size_by_parts(&mut self, blk: &Block) -> Result<Option<js::Tokens>> {
		let optional = |s: &Stmt| match s {
			Stmt::Do(Op::If { then_blk, else_blk, .. }) => writes(then_blk) || writes(else_blk),
			Stmt::Do(Op::ForEach { .. }) => !self.is_constant_loop(s),
			Stmt::Do(Op::Match { scrutinee, .. }) => {
				matches!(scrutinee, IrExpr::OptRecordField { .. })
			}
			_ => false,
		};
		let Some(first) = blk.stmts.iter().position(optional) else {
			return Ok(None);
		};
		let size = self.declare("size");
		let head = match first > 0 && implicit(&blk.stmts[first - 1], &blk.stmts[first]).is_some() {
			true => first - 1,
			false => first,
		};
		let (head, rest) = blk.stmts.split_at(head);
		let part = |stmts: &[Stmt]| Block {
			stmts: stmts.to_vec(),
			ret: blk.ret.clone(),
		};
		let mut out = Vec::new();
		let mut sum = Sum::default();
		self.sum_block(&part(head), &mut out, &mut sum)?;
		self.take_before(&mut out);
		let value = layout::fill(sum.parts(), "+", layout::TS_TAB + 11, 1, quote!(;));
		out.push(quote!(let $(&size) = $value));
		self.add_parts(&part(rest), &size, &mut out)?;
		out.push(quote!(return $size;));
		Ok(Some(layout::lines(out)))
	}

	fn is_constant_loop(&self, stmt: &Stmt) -> bool {
		match stmt {
			Stmt::Do(Op::ForEach { body, .. }) => match body.stmts.as_slice() {
				[Stmt::Do(Op::CallEncode { ty, codec, .. })] => {
					constant_size(&self.rt, *ty, codec).is_some()
				}
				_ => false,
			},
			_ => false,
		}
	}

	fn add_parts(&mut self, blk: &Block, size: &str, out: &mut Vec<js::Tokens>) -> Result<()> {
		let mut sum = Sum::default();
		let mut i = 0;
		let flush = |em: &mut Self, sum: &mut Sum, out: &mut Vec<js::Tokens>| {
			em.take_before(out);
			if !sum.is_empty() {
				let sum = std::mem::take(sum);
				let value = layout::fill(sum.parts(), "+", 2 * layout::TS_TAB + 8, 2, quote!(;));
				out.push(quote!($size += $value));
			}
		};
		while i < blk.stmts.len() {
			if let Some(next) = blk.stmts.get(i + 1)
				&& let Some(part) = implicit(&blk.stmts[i], next)
			{
				flush(self, &mut sum, out);
				let cond = self.not_zero(&part)?;
				let mut inner = Vec::new();
				self.scoped(|em| em.add_parts(&part.then, size, &mut inner))?;
				out.push(quote!(if ($cond) $(layout::block(inner))));
				i += 2;
				continue;
			}
			match &blk.stmts[i] {
				Stmt::Do(Op::If {
					cond,
					then_blk,
					else_blk,
				}) if else_blk.stmts.is_empty()
					&& writes(then_blk)
					&& !expr_uses_param(cond, &self.param_vars) =>
				{
					flush(self, &mut sum, out);
					let cond = self.emit_expr(cond)?.tokens;
					let mut inner = Vec::new();
					self.scoped(|em| em.add_parts(then_blk, size, &mut inner))?;
					out.push(quote!(if ($cond) $(layout::block(inner))));
				}
				Stmt::Do(Op::Match { scrutinee, arms })
					if matches!(scrutinee, IrExpr::OptRecordField { .. }) =>
				{
					flush(self, &mut sum, out);
					let (mut cond, mut some) = self.present_arm(scrutinee, arms)?;
					if let (Some(present), [Stmt::Do(Op::If {
						cond: more,
						then_blk,
						else_blk,
					})]) = (&cond, some.stmts.as_slice())
						&& else_blk.stmts.is_empty()
					{
						let more = self.emit_expr(more)?.tokens;
						cond = Some(quote!($present && $more));
						some = then_blk;
					}
					let mut inner = Vec::new();
					self.scoped(|em| em.add_parts(some, size, &mut inner))?;
					match cond {
						Some(cond) => out.push(quote!(if ($cond) $(layout::block(inner)))),
						None => out.extend(inner),
					}
				}
				Stmt::Do(Op::ForEach {
					list,
					item,
					item_name,
					item_ty,
					body,
					..
				}) if !self.is_constant_loop(&blk.stmts[i]) => {
					flush(self, &mut sum, out);
					let mapped = self.is_map_expr(list)?;
					let list = self.emit_expr(list)?.tokens;
					let mut inner = Vec::new();
					let head = self.scoped(|em| {
						let head = if mapped {
							em.bind_entry(*item, item_ty)
						} else {
							let ident = em.declare(item_name);
							em.bind(*item, ident.clone(), item_ty.clone());
							quote!($ident)
						};
						match map_write(body) {
							Some((key, value)) if mapped => {
								let mut stmts = key.stmts.clone();
								stmts.extend_from_slice(value);
								let whole = Block {
									stmts,
									ret: body.ret.clone(),
								};
								em.add_parts(&whole, size, &mut inner)?;
							}
							_ => em.add_parts(body, size, &mut inner)?,
						}
						Ok(head)
					})?;
					let head = unread_entry(head, &layout::block(inner.clone()));
					out.push(quote!(for (const $head of $list) $(layout::block(inner))));
				}
				_ => {
					i += self.sum_stmt(blk, i, out, &mut sum)?;
					continue;
				}
			}
			i += 1;
		}
		flush(self, &mut sum, out);
		Ok(())
	}

	fn sum_block(&mut self, blk: &Block, lets: &mut Vec<js::Tokens>, sum: &mut Sum) -> Result<()> {
		let mut i = 0;
		while i < blk.stmts.len() {
			i += self.sum_stmt(blk, i, lets, sum)?;
		}
		Ok(())
	}

	fn constant_call(&self, ty: TypeId, codec: &'static str, val: &IrExpr) -> Option<usize> {
		if let Some(n) = constant_size(&self.rt, ty, codec).or_else(|| constant_len(&self.rt, codec, val)) {
			return Some(n);
		}
		let n = number_of(val)?;
		unsigned_varint(&self.rt, ty, codec)
			.then(|| (128 - (n | 1).leading_zeros() as usize).div_ceil(7))
	}

	/// Adds statement `i` of `blk` and returns how many statements that took.
	fn sum_stmt(
		&mut self,
		blk: &Block,
		i: usize,
		lets: &mut Vec<js::Tokens>,
		sum: &mut Sum,
	) -> Result<usize> {
		let rest = &blk.stmts[i + 1..];
		let op = match &blk.stmts[i] {
			Stmt::Let { var, op, .. } => match op {
				Op::Eval(e) => {
					if expr_uses_param(e, &self.param_vars) {
						self.param_vars.insert(*var);
					} else if sizes_by(&self.rt, *var, rest) {
						lets.extend(self.emit_stmt(&blk.stmts[i])?);
					}
					return Ok(1);
				}
				Op::CaptureEncode { body, .. } => return self.sum_capture(blk, i, *var, body, lets, sum),
				Op::MeasureWriteLen { body } => {
					let value = self.size_value(body, lets)?;
					if sizes_by(&self.rt, *var, rest) {
						let ident = self.declare("written");
						lets.push(quote!(const $(&ident) = $value;));
						self.bind(*var, ident.clone(), crate::codec::IrType::Int(super::TsInt::JS_LEN));
						sum.parts.push(quote!($ident));
					} else {
						sum.parts.push(value);
					}
					return Ok(1);
				}
				op => op,
			},
			Stmt::Do(op) => op,
			Stmt::LetMut { var, .. } => {
				if sizes_by(&self.rt, *var, rest) {
					lets.extend(self.emit_stmt(&blk.stmts[i])?);
				}
				return Ok(1);
			}
			Stmt::Assign { var, .. } => {
				if self.vars.contains_key(var) {
					lets.extend(self.emit_stmt(&blk.stmts[i])?);
				}
				return Ok(1);
			}
			Stmt::Break(_) | Stmt::Continue => return Ok(1),
		};
		match op {
			Op::Guard { .. } | Op::NoteSkip(_) | Op::Eval(_) | Op::Fail(_) => {}
			Op::WithContext { body, .. } => self.sum_block(body, lets, sum)?,
			Op::WriteFixed { scalar, .. } => sum.fixed += scalar_byte_width(*scalar)?,
			Op::WriteBitPattern(pat) => sum.fixed += pat.len(),
			Op::WriteBits { count: n, .. } | Op::WriteZeroBits(n) => match const_int_of(n) {
				Some(n) => sum.fixed += usize::try_from(n)?,
				None => sum.parts.push(js_atom(self.emit_js_number(n)?)),
			},
			Op::WriteBytes(IrExpr::Var(v)) if self.counted.contains(v) => {}
			Op::WriteBytes(e) => match self.fixed_bytes(e) {
				Some(n) => sum.fixed += n,
				None => sum.parts.push(self.byte_count(e)?),
			},
			Op::WriteCsn1Padding { extra_bits: None } => {
				let written = js_atom(std::mem::take(sum).tokens());
				sum.parts.push(quote!(Math.ceil($written / 8) * 8));
			}
			Op::WriteCsn1Padding {
				extra_bits: Some(extra),
			} => sum.parts.push(js_atom(self.emit_js_number(extra)?)),
			Op::CallEncode {
				ty, codec, val, ..
			} => {
				if let Some(n) = self.constant_call(*ty, codec, val) {
					sum.fixed += n;
				} else if let Some(size) = self.size_call(*ty, codec, val)? {
					sum.parts.push(size);
				}
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				body,
				..
			} => {
				let mapped = self.is_map_expr(list)?;
				let recv = js_atom(self.emit_expr(list)?.tokens);
				if let [Stmt::Do(Op::CallEncode { ty, codec, val, .. })] = body.stmts.as_slice()
					&& let Some(n) = self.constant_call(*ty, codec, val)
				{
					match (self.fixed_len(list), n) {
						(Some(len), n) => sum.fixed += len.saturating_mul(n),
						(None, 1) => sum.parts.push(quote!($recv.length)),
						(None, n) => sum.parts.push(quote!($recv.length * $(n.to_string()))),
					}
					return Ok(1);
				}
				let mut inner = Vec::new();
				let (head, value) = self.scoped(|em| {
					let head = if mapped {
						em.bind_entry(*item, item_ty)
					} else {
						let ident = em.declare(item_name);
						em.bind(*item, ident.clone(), item_ty.clone());
						quote!($ident)
					};
					Ok((head, em.size_value(body, &mut inner)?))
				})?;
				let recv = match mapped {
					true => quote!([...$recv]),
					false => recv,
				};
				let value = match inner.is_empty() {
					true => quote!(sum + $value),
					false => layout::block([inner, vec![quote!(return sum + $value;)]].concat()),
				};
				sum.parts.push(quote!($recv.reduce((sum: number, $head) => $value, 0)));
			}
			Op::Repeat { count, body, .. } => {
				let value = js_atom(self.size_value(body, lets)?);
				let count = js_atom(self.emit_js_number(count)?);
				sum.parts.push(quote!($count * $value));
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if !writes(then_blk) && !writes(else_blk) {
				} else if expr_uses_param(cond, &self.param_vars) {
					let live = if block_is_fail(then_blk) { else_blk } else { then_blk };
					self.sum_block(live, lets, sum)?;
				} else {
					let cond = self.emit_expr(cond)?.tokens;
					let a = self.size_value(then_blk, lets)?;
					let b = self.size_value(else_blk, lets)?;
					sum.parts.push(quote!(($cond ? $a : $b)));
				}
			}
			Op::Match { scrutinee, arms } => {
				if expr_uses_param(scrutinee, &self.param_vars) {
					let live: Vec<_> = arms.iter().filter(|(_, b)| !block_is_fail(b)).collect();
					if let [(pat, blk)] = live.as_slice() {
						self.with_param_pattern(pat, |em| em.sum_block(blk, lets, sum))?;
					}
				} else if matches!(scrutinee, IrExpr::OptRecordField { .. }) {
					let (cond, some) = self.present_arm(scrutinee, arms)?;
					let value = self.size_value(some, lets)?;
					sum.parts.push(match cond {
						Some(cond) => quote!(($cond ? $value : 0)),
						None => value,
					});
				} else {
					let size = self.declare("size");
					lets.push(quote!(let $(&size) = 0;));
					let to = size.clone();
					let stmts = self.match_with(scrutinee, arms, &Tail::Assign(size.clone()), &|em, blk| {
						let mut out = Vec::new();
						let value = em.size_value(blk, &mut out)?;
						out.push(quote!($(&to) = $value;));
						Ok(out)
					})?;
					lets.extend(stmts);
					sum.parts.push(quote!($size));
				}
			}
			other => bail!("{other:?} has no size in TypeScript"),
		}
		self.take_before(lets);
		Ok(1)
	}

	fn sum_capture(
		&mut self,
		blk: &Block,
		i: usize,
		var: crate::codec::VarId,
		body: &Block,
		lets: &mut Vec<js::Tokens>,
		sum: &mut Sum,
	) -> Result<usize> {
		let rest = &blk.stmts[i + 1..];
		let mut value = Sum::default();
		match self.nested_size(body)? {
			Some(size) => value.parts.push(size),
			None => self.scoped(|em| em.sum_block(body, lets, &mut value))?,
		}
		self.take_before(lets);
		let readers: Vec<&Stmt> = (rest.iter())
			.filter(|s| sizes_by(&self.rt, var, std::slice::from_ref(*s)))
			.collect();
		if let [Stmt::Do(Op::WriteBytes(IrExpr::Var(_)))] = readers.as_slice() {
			sum.fixed += value.fixed;
			sum.parts.extend(value.parts);
			self.counted.insert(var);
			return Ok(1);
		}
		if let Some(size) = filled_to(var, rest) {
			match (const_int_of(size), size) {
				(Some(n), _) => sum.fixed += usize::try_from(n)?,
				(
					None,
					IrExpr::IntBin {
						op: IntBinOp::NextMultipleOf,
						rhs,
						..
					},
				) => {
					let of = js_atom(self.emit_js_number(rhs)?);
					let value = js_atom(value.tokens());
					sum.parts.push(quote!(Math.ceil($value / $(&of)) * $of));
				}
				_ => bail!("filled up to {size:?}"),
			}
			return Ok(blk.stmts.len() - i);
		}
		if value.parts.is_empty() {
			self.const_sizes.insert(var, value.fixed);
			return Ok(1);
		}
		let value = value.tokens();
		let framed = (rest.iter().enumerate()).find_map(|(at, s)| {
			let (ty, codec) = match_len_encode_stmt(s, var)?;
			Some((at, ty, codec))
		});
		let captures_bytes = matches!(
			&blk.stmts[i],
			Stmt::Let {
				op: Op::CaptureEncode { wire: Wire::Bytes, .. },
				..
			}
		);
		if let Some((at, ty, codec)) = framed
			&& captures_bytes
			&& matches!(rest.get(at + 1), Some(Stmt::Do(Op::WriteBytes(IrExpr::Var(v)))) if *v == var)
			&& unsigned_varint(&self.rt, ty, codec)
			&& !sizes_by(&self.rt, var, &rest[..at])
			&& !sizes_by(&self.rt, var, &rest[at + 2..])
		{
			let mut j = i + 1;
			while j < i + 1 + at {
				j += self.sum_stmt(blk, j, lets, sum)?;
			}
			let protobuf = self.ctx.core.runtime("protobuf");
			sum.parts.push(quote!($protobuf.lenSize($value)));
			return Ok(at + 3);
		}
		let ident = self.declare("size");
		lets.push(quote!(const $(&ident) = $value;));
		self.sized.insert(var, quote!($ident));
		Ok(1)
	}

	/// The size of a nested message, noted for when it is written.
	fn nested_size(&mut self, body: &Block) -> Result<Option<js::Tokens>> {
		let Some((called, val)) = only_encodes(body).filter(|_| self.nests) else {
			return Ok(None);
		};
		if !is_message(&self.rt, called.ty, called.codec) {
			return Ok(None);
		}
		let Some((ty, value)) = self.call_value(called.ty, val)? else {
			return Ok(None);
		};
		let names = self.ctx.core.names;
		let callee = match nests(&self.rt, called.ty, called.codec) {
			true => "measure",
			false => "size_of",
		};
		let deeper = callee == "measure";
		let callee = names.codec_fn(ty, callee, Some(called.codec));
		let measure = match (names.sized_in_context(ty), deeper) {
			(false, _) => callee,
			(true, true) => quote!((v, sizes) => $callee(v, sizes, context)),
			(true, false) => quote!((v) => $callee(v, context)),
		};
		Ok(Some(quote!(sizes.nested($value, $measure))))
	}

	fn size_call(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
	) -> Result<Option<js::Tokens>> {
		let Some((ty, value)) = self.call_value(ty, val)? else {
			return Ok(None);
		};
		let mut args = vec![value];
		let callee = if codec == self.ctx.codec() {
			if self.ctx.core.names.sized_in_context(ty) {
				args.push(self.size_ctx.clone().unwrap_or_else(|| quote!(context)));
			}
			self.ctx.core.names.size_of(ty)
		} else {
			self.ctx.core.names.codec_fn(ty, "size_of", Some(codec))
		};
		Ok(Some(layout::call(callee, args)))
	}
}

/// The pattern of an entry without the parts which are not read.
fn unread_entry(head: js::Tokens, body: &js::Tokens) -> js::Tokens {
	let text = layout::text(&head);
	let Some((key, value)) = (text.strip_prefix('['))
		.and_then(|t| t.strip_suffix(']'))
		.and_then(|t| t.split_once(", "))
	else {
		return head;
	};
	match (ts_tokens_mention_ident(body, key), ts_tokens_mention_ident(body, value)) {
		(true, true) => head,
		(true, false) => quote!([$key]),
		(false, _) => quote!([, $value]),
	}
}

fn number_of(e: &IrExpr) -> Option<i128> {
	match e {
		IrExpr::Number { val, .. } | IrExpr::Coerce { val, .. } => number_of(val),
		other => const_int_of(other).filter(|n| *n >= 0),
	}
}
