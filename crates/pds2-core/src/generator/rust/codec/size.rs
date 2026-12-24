use anyhow::{Result, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::shape::{noted, nests, only_encodes, constant_len, constant_size, filled_to, implicit, map_write, sizes_by, unsigned_varint, writes};
use crate::codec::{
	Block, IntBinOp, IrExpr, IrPattern, Op, Stmt, block_is_fail, const_int_of, expr_uses_param,
	match_len_encode_stmt, scalar_byte_width,
};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::specializer::{CodecCx, Wire};

use super::{RustEmitter, rust_atom, tokens_mention_ident};

#[derive(Default)]
struct Sum {
	fixed: usize,
	parts: Vec<rust::Tokens>,
}

impl Sum {
	fn is_empty(&self) -> bool {
		self.fixed == 0 && self.parts.is_empty()
	}
	fn tokens(self) -> rust::Tokens {
		let mut parts = self.parts;
		if self.fixed > 0 || parts.is_empty() {
			parts.insert(0, quote!($(self.fixed.to_string())));
		}
		layout::binary(parts, "+", 100 - 2 * layout::TAB, quote!())
	}
}

impl RustEmitter<'_, '_> {
	/// The statements and the value of the size `blk` writes.
	pub(super) fn size_of_block(&mut self, blk: &Block) -> Result<(Vec<rust::Tokens>, rust::Tokens)> {
		let (lets, sum) = self.sum_of_block(blk)?;
		Ok((lets, sum.tokens()))
	}

	fn sum_of_block(&mut self, blk: &Block) -> Result<(Vec<rust::Tokens>, Sum)> {
		self.scoped(|em| {
			let mut lets = Vec::new();
			let mut sum = Sum::default();
			em.sum_block(blk, &mut lets, &mut sum)?;
			Ok((lets, sum))
		})
	}

	/// A size summed up by statements, for blocks most parts of which may be absent.
	pub(super) fn size_by_parts(&mut self, blk: &Block) -> Result<Option<rust::Tokens>> {
		let optional = |s: &Stmt| match s {
			Stmt::Do(Op::If { then_blk, else_blk, .. }) => writes(then_blk) || writes(else_blk),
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
		out.push(layout::assign(quote!(let mut $(&size)), sum.tokens(), 1, quote!(;)));
		self.add_parts(&part(rest), &size, &mut out)?;
		out.push(quote!($size));
		Ok(Some(layout::lines(out)))
	}

	fn add_parts(&mut self, blk: &Block, size: &str, out: &mut Vec<rust::Tokens>) -> Result<()> {
		let mut sum = Sum::default();
		let mut i = 0;
		let flush = |sum: &mut Sum, out: &mut Vec<rust::Tokens>| {
			if !sum.is_empty() {
				let value = std::mem::take(sum).tokens();
				out.push(quote!($size += $value;));
			}
		};
		while i < blk.stmts.len() {
			if let Some(next) = blk.stmts.get(i + 1)
				&& let Some(part) = implicit(&blk.stmts[i], next)
			{
				flush(&mut sum, out);
				let cond = self.not_zero(&part)?;
				let mut inner = Vec::new();
				self.scoped(|em| em.add_parts(&part.then, size, &mut inner))?;
				out.push(quote!(if $cond $(layout::block(inner))));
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
					flush(&mut sum, out);
					let cond = self.emit_bool(cond)?;
					let mut inner = Vec::new();
					self.scoped(|em| em.add_parts(then_blk, size, &mut inner))?;
					out.push(quote!(if $cond $(layout::block(inner))));
				}
				Stmt::Do(Op::Match { scrutinee, arms })
					if matches!(scrutinee, IrExpr::OptRecordField { .. }) =>
				{
					flush(&mut sum, out);
					let mut inner = Vec::new();
					let head = self.scoped(|em| {
						let Some((head, some)) = em.present_arm(scrutinee, arms)? else {
							bail!("a field is matched by {arms:?}");
						};
						em.add_parts(some, size, &mut inner)?;
						let body = layout::block(inner.clone());
						Ok(head.map(|head| em.prune_head(head, scrutinee, arms, &body)))
					})?;
					match head {
						Some(head) => out.push(quote!($head $(layout::block(inner)))),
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
				}) => {
					flush(&mut sum, out);
					let (list, _) = self.emit_recv(list)?;
					let mut inner = Vec::new();
					let ident = self.scoped(|em| {
						let ident = em.bind_ref(*item, item_name, item_ty);
						em.add_parts(body, size, &mut inner)?;
						Ok(ident)
					})?;
					out.push(quote!(for $ident in &$list $(layout::block(inner))));
				}
				_ => {
					let taken = self.sum_stmt(blk, i, out, &mut sum)?;
					i += taken;
					continue;
				}
			}
			i += 1;
		}
		flush(&mut sum, out);
		Ok(())
	}

	fn sum_block(&mut self, blk: &Block, lets: &mut Vec<rust::Tokens>, sum: &mut Sum) -> Result<()> {
		let mut i = 0;
		while i < blk.stmts.len() {
			i += self.sum_stmt(blk, i, lets, sum)?;
		}
		Ok(())
	}

	fn sum_value(
		&mut self,
		value: (Vec<rust::Tokens>, rust::Tokens),
		lets: &mut Vec<rust::Tokens>,
	) -> rust::Tokens {
		lets.extend(value.0);
		value.1
	}

	/// A size spread over lines gets a name.
	pub(super) fn one_line(
		&mut self,
		value: rust::Tokens,
		lets: &mut Vec<rust::Tokens>,
	) -> rust::Tokens {
		if layout::width(&value).is_some() {
			return value;
		}
		let ident = self.declare("items");
		lets.push(quote!(let $(&ident) = $value;));
		quote!($ident)
	}

	pub(super) fn varint_size(&mut self, ty: TypeId, codec: &'static str, n: i128) -> Option<usize> {
		unsigned_varint(&self.rt, ty, codec)
			.then(|| (128 - (n | 1).leading_zeros() as usize).div_ceil(7))
	}

	/// Adds statement `i` of `blk` and returns how many statements that took.
	fn sum_stmt(
		&mut self,
		blk: &Block,
		i: usize,
		lets: &mut Vec<rust::Tokens>,
		sum: &mut Sum,
	) -> Result<usize> {
		let rest = &blk.stmts[i + 1..];
		let op = match &blk.stmts[i] {
			Stmt::Let { var, name, ty, op } => {
				if let Op::Eval(e) = op {
					if expr_uses_param(e, &self.param_vars) {
						self.param_vars.insert(*var);
					} else if sizes_by(&self.rt, *var, rest) {
						lets.push(self.emit_let(*var, name, ty, op)?);
					}
					return Ok(1);
				}
				match op {
					Op::CaptureEncode { wire, body } => {
						let (inner, value) = match self.nested_size(body)? {
							Some(size) => (Vec::new(), Sum {
								fixed: 0,
								parts: vec![size],
							}),
							None => self.sum_of_block(body)?,
						};
						lets.extend(inner);
						let once = rest.iter().filter(|s| {
							sizes_by(&self.rt, *var, std::slice::from_ref(*s))
						});
						if let [Stmt::Do(Op::WriteBytes(IrExpr::Var(_)))] = once.collect::<Vec<_>>().as_slice() {
							sum.fixed += value.fixed;
							sum.parts.extend(value.parts);
							self.counted.insert(*var);
							return Ok(1);
						}
						if let Some(size) = filled_to(*var, rest) {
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
									let of = self.emit_usize_len(rhs, false)?;
									let value = rust_atom(value.tokens());
									sum.parts.push(quote!($value.next_multiple_of($of)));
								}
								_ => bail!("filled up to {size:?}"),
							}
							return Ok(blk.stmts.len() - i);
						}
						if value.parts.is_empty() {
							self.const_sizes.insert(*var, value.fixed);
							return Ok(1);
						}
						let value = value.tokens();
						let framed = (rest.iter().enumerate()).find_map(|(at, s)| {
							let (ty, codec) = match_len_encode_stmt(s, *var)?;
							Some((at, ty, codec))
						});
						if let Some((at, ty, codec)) = framed
							&& *wire == Wire::Bytes
							&& matches!(rest.get(at + 1), Some(Stmt::Do(Op::WriteBytes(IrExpr::Var(v)))) if v == var)
							&& unsigned_varint(&self.rt, ty, codec)
							&& !sizes_by(&self.rt, *var, &rest[..at])
							&& !sizes_by(&self.rt, *var, &rest[at + 2..])
						{
							let mut j = i + 1;
							while j < i + 1 + at {
								j += self.sum_stmt(blk, j, lets, sum)?;
							}
							let len_size = rust::import("crate::pds::protobuf", "len_size");
							let value = self.one_line(value, lets);
							sum.parts.push(layout::call(quote!($len_size), vec![value]));
							return Ok(at + 3);
						}
						let ident = self.declare(name);
						lets.push(layout::assign(quote!(let $(&ident)), value, 1, quote!(;)));
						self.sized.insert(*var, ident);
						return Ok(1);
					}
					Op::MeasureWriteLen { body } => {
						let value = self.size_of_block(body)?;
						let value = self.sum_value(value, lets);
						if sizes_by(&self.rt, *var, rest) {
							let ident = self.declare(name);
							lets.push(layout::assign(quote!(let $(&ident)), value, 1, quote!(;)));
							self.usizes.insert(*var, ident.clone());
							sum.parts.push(quote!($ident));
						} else {
							sum.parts.push(value);
						}
						return Ok(1);
					}
					op => op,
				}
			}
			Stmt::Do(op) => op,
			Stmt::LetMut { .. } | Stmt::Assign { .. } => {
				let used = match &blk.stmts[i] {
					Stmt::LetMut { var, .. } => sizes_by(&self.rt, *var, rest),
					Stmt::Assign { var, .. } => self.vars.contains_key(var),
					_ => false,
				};
				if used {
					lets.push(self.emit_stmt(&blk.stmts[i])?);
				}
				return Ok(1);
			}
			Stmt::Break(_) | Stmt::Continue => return Ok(1),
		};
		match op {
			Op::Guard { .. } | Op::NoteSkip(_) | Op::Eval(_) => {}
			Op::Fail(_) => sum.parts.push(quote!(unreachable!())),
			Op::WithContext { body, .. } => self.sum_block(body, lets, sum)?,
			Op::WriteFixed { scalar, .. } => sum.fixed += scalar_byte_width(*scalar)?,
			Op::WriteBitPattern(pat) => sum.fixed += pat.len(),
			Op::WriteBits { count: n, .. } | Op::WriteZeroBits(n) => match const_int_of(n) {
				Some(n) => sum.fixed += usize::try_from(n)?,
				None => sum.parts.push(self.emit_usize_len(n, false)?),
			},
			Op::WriteBytes(IrExpr::Var(v)) if self.counted.contains(v) => {}
			Op::WriteBytes(e) => match self.fixed_bytes(e) {
				Some(n) => sum.fixed += n,
				None => sum.parts.push(self.byte_count(e)?),
			},
			Op::WriteCsn1Padding { extra_bits: None } => {
				let written = std::mem::take(sum).tokens();
				let written = rust_atom(written);
				sum.parts.push(quote!($written.next_multiple_of(8)));
			}
			Op::WriteCsn1Padding {
				extra_bits: Some(extra),
			} => sum.parts.push(self.emit_usize_len(extra, false)?),
			Op::CallEncode {
				ty, codec, val, ..
			} => {
				if let Some(n) = constant_size(&self.rt, *ty, codec)
					.or_else(|| constant_len(&self.rt, codec, val))
				{
					sum.fixed += n;
				} else if let Some(n) = number_of(val)
					&& let Some(n) = self.varint_size(*ty, codec, n)
				{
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
				let list_expr = list;
				let (list, _) = self.emit_recv(list)?;
				if let [Stmt::Do(Op::CallEncode { ty, codec, .. })] = body.stmts.as_slice()
					&& let Some(n) = constant_size(&self.rt, *ty, codec)
				{
					match self.fixed_len(list_expr) {
						Some(len) => sum.fixed += len.saturating_mul(n),
						None => sum.parts.push(times(quote!($list.len()), n)),
					}
				} else {
					let (head, value) = self.scoped(|em| {
						let head = if mapped {
							em.bind_entry(*item, item_ty)
						} else {
							quote!($(em.bind_ref(*item, item_name, item_ty)))
						};
						let (lets, value) = match map_write(body) {
							Some((key, value)) if mapped => {
								let (mut lets, mut sum) = em.sum_of_block(key)?;
								let value = Block {
									stmts: value.to_vec(),
									ret: body.ret.clone(),
								};
								em.sum_block(&value, &mut lets, &mut sum)?;
								(lets, sum.tokens())
							}
							_ => em.size_of_block(body)?,
						};
						Ok((head, with_lets(lets, value)))
					})?;
					let head = unread_entry(head, &value);
					sum.parts.push(layout::chain(
						list,
						vec![
							quote!(.iter()),
							quote!(.map(|$head| $value)),
							quote!(.sum::<usize>()),
						],
						quote!(),
					));
				}
			}
			Op::Repeat { count, body, .. } => {
				let (inner, value) = self.size_of_block(body)?;
				let count = rust_atom(self.emit_usize_len(count, false)?);
				let value = rust_atom(with_lets(inner, value));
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
					let cond = self.emit_bool(cond)?;
					let (a, b) = (self.size_of_block(then_blk)?, self.size_of_block(else_blk)?);
					let (a, b) = (with_lets(a.0, a.1), with_lets(b.0, b.1));
					sum.parts.push(quote!((if $cond { $a } else { $b })));
				}
			}
			Op::Match { scrutinee, arms } => {
				if expr_uses_param(scrutinee, &self.param_vars) {
					let live: Vec<_> = arms.iter().filter(|(_, b)| !block_is_fail(b)).collect();
					if let [(pat, blk)] = live.as_slice() {
						self.with_param_pattern(pat, |em| em.sum_block(blk, lets, sum))?;
					}
				} else {
					let value = self.size_match(scrutinee, arms)?;
					sum.parts.push(value);
				}
			}
			other => {
				bail!("{other:?} has no size in Rust");
			}
		}
		Ok(1)
	}

	fn size_match(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
	) -> Result<rust::Tokens> {
		if matches!(scrutinee, IrExpr::OptRecordField { .. }) {
			return self.scoped(|em| {
				let Some((head, some)) = em.present_arm(scrutinee, arms)? else {
					bail!("a field is matched by {arms:?}");
				};
				let (lets, value) = em.size_of_block(some)?;
				let value = with_lets(lets, value);
				Ok(match head {
					Some(head) => quote!(($head { $value } else { 0 })),
					None => value,
				})
			});
		}
		self.match_arms(scrutinee, arms, |em, blk| em.size_of_block(blk))
	}

	/// The size of a nested message, noted for when it is written.
	fn nested_size(&mut self, body: &Block) -> Result<Option<rust::Tokens>> {
		let Some((called, val)) = only_encodes(body).filter(|_| self.nests) else {
			return Ok(None);
		};
		if !noted(&self.rt, called.ty, called.codec) {
			return Ok(None);
		}
		let Some((ty, value)) = self.call_value(called.ty, val)? else {
			return Ok(None);
		};
		let names = self.ctx.core.names;
		let context = names.sized_in_context(ty).then(|| quote!(context));
		let deeper = nests(&self.rt, called.ty, called.codec);
		let (callee, sizes, given) = match deeper {
			true => ("measure", "sizes", Some(quote!(sizes))),
			false => ("size_of", "_", None),
		};
		let callee = names.codec_fn(ty, callee, Some(called.codec));
		let args = std::iter::once(value).chain(given).chain(context).collect();
		Ok(Some(quote!(sizes.nested(|$sizes| $(layout::call(callee, args))))))
	}

	fn size_call(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
	) -> Result<Option<rust::Tokens>> {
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
fn unread_entry(head: rust::Tokens, value: &rust::Tokens) -> rust::Tokens {
	let text = layout::text(&head);
	let Some(names) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
		return head;
	};
	let names: Vec<String> = (names.split(", "))
		.map(|name| match tokens_mention_ident(value, name) {
			true => name.to_owned(),
			false => "_".to_owned(),
		})
		.collect();
	quote!(($(names.join(", "))))
}

fn number_of(e: &IrExpr) -> Option<i128> {
	match e {
		IrExpr::Number { val, .. } | IrExpr::Coerce { val, .. } => number_of(val),
		other => const_int_of(other).filter(|n| *n >= 0),
	}
}

pub(super) fn with_lets(lets: Vec<rust::Tokens>, value: rust::Tokens) -> rust::Tokens {
	if lets.is_empty() {
		value
	} else {
		layout::block([lets, vec![value]].concat())
	}
}

pub(super) fn times(count: rust::Tokens, n: usize) -> rust::Tokens {
	match n {
		1 => count,
		n => quote!($count * $(n.to_string())),
	}
}
