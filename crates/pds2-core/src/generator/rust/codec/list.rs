use anyhow::Result;
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::shape::{
	Called, flagged, length_read, only_encodes, reads_everything, fixed_scalar, list_read, map_read, mentions, packed_widths, tail_op, unsigned_varint,
};
use crate::codec::{
	Block, Endian, IntRange, IrConst, IrExpr, IrType, Op, Stmt, VarId, block_min_decode_size,
	value_range, var_used_in_stmts_or_expr,
};
use crate::generator::common::{is_atomic_expr, resolve_alias};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::specializer::{CodecCx, Direction, Scalar, Wire};

use super::{RustEmitter, RustInt, Val, packed_int};

impl RustEmitter<'_, '_> {
	pub(super) fn decode_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let stmts = &blk.stmts[i..];
		if let Some(taken) = self.field_idiom(blk, i, out)? {
			return Ok(Some(taken));
		}
		if let Some(taken) = self.emit_map_read(stmts, out)? {
			return Ok(Some(taken));
		}
		if self.keys.is_none()
			&& let Some(taken) = length_read(stmts, &blk.ret)
			&& let Stmt::Let { var, name, op, ty } = &stmts[0]
		{
			let count = self.emit_op(op, Some(ty))?;
			let range = match op {
				Op::CallDecode { ty, .. } => {
					value_range(self.ctx.core.types, self.ctx.core.elab.reg, *ty)
				}
				_ => None,
			};
			let count = self.unwrap_nominal_val(count).tokens;
			let ident = self.declare(name);
			out.push(if range.is_some_and(|r| r.min >= 0 && r.max <= i128::from(u32::MAX)) {
				quote!(let $(&ident) = $count as usize;)
			} else {
				let err = rust::import("crate::pds", "Error");
				let kind = rust::import("crate::pds", "InvalidLength");
				layout::chain(
					quote!(let $(&ident) = usize::try_from($count)),
					vec![quote!(.map_err(|_| $err::from($kind {}))?)],
					quote!(;),
				)
			});
			self.usizes.insert(*var, ident);
			return Ok(Some(taken));
		}
		if let [init, repeat, ..] = stmts
			&& let Some(list) = list_read(init, repeat)
			&& !var_used_in_stmts_or_expr(list.index, list.read, list.item)
		{
			let body = Block {
				stmts: list.read.to_vec(),
				ret: list.item.clone(),
			};
			return self.emit_list_read(blk, i, list.items, list.count, &body, out);
		}
		if let [
			Stmt::Let {
				var,
				op: Op::TryCommit { body },
				..
			},
			Stmt::Do(Op::If {
				cond: IrExpr::TupleGet { tuple, index: 0 },
				then_blk,
				else_blk,
			}),
			rest @ ..,
		] = stmts
			&& matches!(tuple.as_ref(), IrExpr::Var(v) if v == var)
			&& !var_used_in_stmts_or_expr(*var, rest, &blk.ret)
			&& self.block_diverges(then_blk)
			&& else_blk.stmts.is_empty()
			&& let IrExpr::Tuple(commit) = &body.ret
		{
			let io = self.io_ident.clone();
			let at = self.declare("at");
			out.push(quote!(let $(&at) = $(&io).offset();));
			let test = Block {
				stmts: body.stmts.clone(),
				ret: commit[0].clone(),
			};
			let (stmts, cond) = self.emit_block_parts(&test)?;
			let cond = self.as_owned(cond)?;
			if !stmts.is_empty() {
				out.push(stmts);
			}
			let then = self.emit_block_stmts(then_blk)?;
			out.push(quote!(if $cond $(layout::block(vec![then]))));
			out.push(quote!($io.rewind($at);));
			return Ok(Some(2));
		}
		if let [
			Stmt::Let {
				var: raw,
				op: Op::ReadBytes(_),
				..
			},
			Stmt::Let {
				var,
				op: Op::DecodeFrom {
					wire: Wire::Bits,
					buf: IrExpr::BytesToBits(buf),
					body,
				},
				..
			},
			rest @ ..,
		] = stmts
			&& matches!(buf.as_ref(), IrExpr::Var(v) if v == raw)
			&& !mentions(&blk.ret, |e| matches!(e, IrExpr::TupleGet { index: 1, .. }))
			&& rest.is_empty()
		{
			return self.emit_unpacked(*var, body, out);
		}
		if let [
			Stmt::Let {
				var: len,
				op: Op::CallDecode { ty, codec, .. },
				..
			},
			Stmt::Let {
				var,
				op: Op::SubInput { len: n, body },
				..
			},
			rest @ ..,
		] = stmts
			&& self.keys.is_some()
			&& unsigned_varint(&self.rt, *ty, codec)
			&& mentions(n, |e| matches!(e, IrExpr::Var(v) if v == len))
			&& !var_used_in_stmts_or_expr(*len, &body.stmts, &body.ret)
			&& !var_used_in_stmts_or_expr(*len, rest, &blk.ret)
		{
			let framed = rust::import("crate::pds::protobuf", "len");
			let io = self.io_ident.clone();
			let sub = self.emit_sub(*var, quote!($framed($io)?), body)?;
			out.push(sub);
			return Ok(Some(2));
		}
		if let [
			Stmt::Let {
				var: len,
				op: Op::CallDecode { ty, codec, .. },
				..
			},
			Stmt::Let {
				var,
				op: Op::ReadBytes(n),
				..
			},
			rest @ ..,
		] = stmts
			&& self.keys.is_some()
			&& unsigned_varint(&self.rt, *ty, codec)
			&& mentions(n, |e| matches!(e, IrExpr::Var(v) if v == len))
			&& !var_used_in_stmts_or_expr(*len, rest, &blk.ret)
		{
			let framed = rust::import("crate::pds::protobuf", "len");
			let io = self.io_ident.clone();
			self.inlined.insert(
				*var,
				Val {
					tokens: quote!($framed($io)?.rest()),
					ty: IrType::Bytes,
					is_ref: true,
				},
			);
			return Ok(Some(2));
		}
		if let [
			Stmt::Let {
				var: len,
				op: Op::CallDecode { ty, codec, .. },
				..
			},
			Stmt::Do(Op::SubInput { len: n, body }),
			rest @ ..,
		] = stmts
			&& self.keys.is_some()
			&& unsigned_varint(&self.rt, *ty, codec)
			&& mentions(n, |e| matches!(e, IrExpr::Var(v) if v == len))
			&& !var_used_in_stmts_or_expr(*len, &body.stmts, &body.ret)
			&& !var_used_in_stmts_or_expr(*len, rest, &blk.ret)
		{
			let framed = rust::import("crate::pds::protobuf", "len");
			let io = self.io_ident.clone();
			let sub = self.declare("sub");
			out.push(quote!(let $(&sub) = &mut $framed($io)?;));
			let prev = std::mem::replace(&mut self.io_ident, sub);
			out.push(self.emit_block_stmts(body)?);
			self.io_ident = prev;
			return Ok(Some(2));
		}
		Ok(None)
	}

	fn min_item(&self, body: &Block) -> usize {
		match self.target {
			Wire::Bytes => block_min_decode_size(&self.rt, self.ctx.codec(), body),
			_ => 0,
		}
	}

	fn emit_map_read(
		&mut self,
		stmts: &[Stmt],
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let Some(map) = map_read(stmts) else {
			return Ok(None);
		};
		let id = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		if self.struct_ir(id).ty.as_map().is_none() {
			return Ok(None);
		}
		let Stmt::Do(Op::Repeat { body, .. }) = &stmts[2] else {
			unreachable!("entries are read in a loop");
		};
		let io = self.io_ident.clone();
		let least = self.min_item(body);
		let count = self.emit_count(map.count, least > 0, out)?;
		if least > 0 {
			let all = super::size::times(count.clone(), 1);
			let all = match least {
				1 => all,
				n => quote!($all.saturating_mul($(n.to_string()))),
			};
			out.push(quote!($io.expect($all)?;));
		}
		let btree = rust::import("std::collections", "BTreeMap");
		let entries = self.declare("entries");
		out.push(quote!(let mut $(&entries) = $btree::new();));
		let read = Block {
			stmts: std::iter::once(map.key.clone()).chain(map.value.iter().cloned()).collect(),
			ret: IrExpr::Tuple(vec![map.pair.0.clone(), map.pair.1.clone()]),
		};
		let stmts = self.scoped(|em| {
			let mut lets = Vec::new();
			let mut names = Vec::new();
			for stmt in &read.stmts {
				lets.push(em.emit_stmt(stmt)?);
				if let Stmt::Let { var, .. } = stmt {
					em.movable.insert(*var);
				}
			}
			for e in [map.pair.0, map.pair.1] {
				let v = em.emit_expr(e)?;
				names.push(em.as_owned(v)?);
			}
			let err = em.emit_error(map.duplicate)?;
			lets.push(quote! {
				if $(&entries).insert($(for n in names join(, ) => $n)).is_some() {
					return Err($err);
				}
			});
			Ok(lets)
		})?;
		out.push(quote!(for _ in 0..$count $(layout::block(stmts))));
		self.inlined.insert(
			map.entries,
			Val {
				tokens: quote!($entries),
				ty: IrType::Pds(self.ctx.core.id),
				is_ref: false,
			},
		);
		Ok(Some(3))
	}

	/// The count of items as an expression which can be read again.
	fn emit_count(
		&mut self,
		count: &IrExpr,
		again: bool,
		out: &mut Vec<rust::Tokens>,
	) -> Result<rust::Tokens> {
		let n = self.emit_usize_len(count, true)?;
		if !again || is_atomic_expr(&layout::text(&n), true) && !layout::text(&n).contains('(') {
			return Ok(n);
		}
		let ident = self.declare("count");
		out.push(quote!(let $(&ident) = $n;));
		Ok(quote!($ident))
	}

	/// The reader of an item as a function of its input.
	fn item_reader(&mut self, body: &Block) -> Result<rust::Tokens> {
		let prev = std::mem::replace(&mut self.io_ident, "input".to_owned());
		let direct = match tail_op(body) {
			Some(Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			}) if args.is_empty() && *codec == self.ctx.codec() => {
				Some(self.ctx.core.names.deserialize(nominal.unwrap_or(*ty)))
			}
			_ => None,
		};
		let reader = match direct {
			Some(reader) => reader,
			None => {
				let body = self.fallible(body)?;
				quote!(|input| $body)
			}
		};
		self.io_ident = prev;
		Ok(reader)
	}

	/// A block as an expression of its `Result`.
	fn fallible(&mut self, body: &Block) -> Result<rust::Tokens> {
		if let Some(called) = crate::codec::shape::only_decodes(body) {
			let io = self.io_ident.clone();
			return self.decode_call(&called, quote!($io));
		}
		let (stmts, ret) = self.emit_block_parts(body)?;
		let ret = self.as_owned(ret)?;
		Ok(match stmts.is_empty() {
			true => quote!(Ok($ret)),
			false => layout::block(vec![stmts, quote!(Ok($ret))]),
		})
	}

	fn emit_list_read(
		&mut self,
		blk: &Block,
		i: usize,
		items: VarId,
		count: &IrExpr,
		body: &Block,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		let sir = self.struct_ir(own);
		let returned = matches!(
			&blk.ret,
			IrExpr::Construct {
				ty,
				kind: crate::codec::ConstructKind::ListExpr(e),
			} if *ty == self.ctx.core.id && matches!(e.as_ref(), IrExpr::Var(v) if *v == items)
		) && i + 2 == blk.stmts.len();
		if !returned {
			return Ok(None);
		}
		let io = self.io_ident.clone();
		let array = sir.ty.as_fixed_array();
		let least = self.min_item(body);
		let number = crate::codec::shape::only_decodes(body)
			.filter(|c| c.nominal.is_none() && self.target == Wire::Bytes)
			.and_then(|c| fixed_scalar(&self.rt, c.ty, c.codec));
		let value = if let Some(number) = number {
			let endian = match number.endian {
				Endian::Be => "be",
				Endian::Le => "le",
			};
			let borrowed = match number.scalar {
				Scalar::U8 if self.ctx.view => Some("u8"),
				Scalar::I8 if self.ctx.view => Some("i8"),
				_ => None,
			};
			match (array, borrowed) {
				(Some(_), Some(ty)) => quote!($io.$(format!("{ty}_array"))()?),
				(Some((_, _, true)), None) => quote!($io.$(format!("read_{endian}_boxed_array"))()?),
				(Some((_, _, false)), None) => quote!($io.$(format!("read_{endian}_array"))()?),
				(None, borrowed) => {
					let n = self.emit_usize_len(count, true)?;
					match borrowed {
						Some(ty) => quote!($io.$(format!("{ty}_slice"))($n)?),
						None => quote!($io.$(format!("read_{endian}_vec"))($n)?),
					}
				}
			}
		} else {
			match array {
				Some((_, 0, _)) => quote!([]),
				Some((_, n, false)) => {
					if least > 0 && !self.fixed {
						out.push(quote!($(&io).expect($(n.saturating_mul(least).to_string()))?;));
					}
					let read = self.fallible(body)?;
					let try_array = rust::import("crate::pds", "try_array");
					self.direct = Some(quote!($(&try_array)(|| $(&read))));
					quote!($try_array(|| $read)?)
				}
				boxed => {
					let items = match self.target {
						Wire::Bytes => {
							let n = self.emit_usize_len(count, true)?;
							let fixed = crate::codec::shape::only_decodes(body)
								.and_then(|called| self.fixed_item(&called));
							let list = match fixed {
								Some((size, read)) => {
									let list = quote!($io.fixed_list::<$(size.to_string()), _, _>);
									layout::call(list, vec![n, read])
								}
								None => {
									let reader = self.item_reader(body)?;
									let args = vec![n, quote!($(least.to_string())), reader];
									layout::call(quote!($io.list), args)
								}
							};
							match boxed {
								None => {
									self.direct = Some(list.clone());
									quote!($list?)
								}
								Some(_) => {
									let ident = self.declare("items");
									out.push(quote!(let $(&ident) = $list?;));
									quote!($ident)
								}
							}
						}
						_ => {
							let n = self.emit_count(count, true, out)?;
							let ident = self.declare("items");
							out.push(quote!(let mut $(&ident) = Vec::with_capacity($(&n).min($io.remaining()));));
							let (stmts, item) = self.scoped(|em| {
								let (stmts, item) = em.emit_block_parts(body)?;
								Ok((stmts, em.as_owned(item)?))
							})?;
							let push = quote!($(&ident).push($item););
							out.push(quote!(for _ in 0..$n $(layout::block(vec![stmts, push]))));
							quote!($ident)
						}
					};
					match boxed {
						Some(_) => {
							quote!($items.into_boxed_slice().try_into().ok().expect("exact length"))
						}
						None => items,
					}
				}
			}
		};
		self.inlined.insert(
			items,
			Val {
				tokens: value,
				ty: IrType::Pds(self.ctx.core.id),
				is_ref: false,
			},
		);
		Ok(Some(2))
	}

	/// Fields of fixed widths are taken out of the number their bytes make.
	fn emit_unpacked(
		&mut self,
		var: VarId,
		body: &Block,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let Some(widths) = packed_widths(body, |op| match op {
			Op::ReadBits(n) => Some(n),
			_ => None,
		}) else {
			return Ok(None);
		};
		let total: u32 = widths.iter().sum();
		let (int, int_width) = packed_int(total);
		let io = self.io_ident.clone();
		let bits = self.declare("bits");
		let (whole, bytes) = (int_width / 8, total / 8);
		if whole == bytes {
			out.push(quote!(let $(&bits) = $int::from_be_bytes($io.exact()?);));
		} else {
			let raw = self.declare("raw");
			out.push(quote!(let mut $(&raw) = [0; $(whole.to_string())];));
			out.push(quote!($(&raw)[$((whole - bytes).to_string())..].copy_from_slice(&$io.exact::<$(bytes.to_string())>()?);));
			out.push(quote!(let $(&bits) = $int::from_be_bytes($raw);));
		}
		let mut left = total;
		let mut widths = widths.into_iter();
		for stmt in &body.stmts {
			let Stmt::Let {
				var,
				op: Op::ReadBits(_),
				..
			} = stmt
			else {
				out.push(self.emit_stmt(stmt)?);
				continue;
			};
			let width = widths.next().expect("a width for every field");
			let top = left == int_width;
			left -= width;
			let shifted = match left {
				0 => quote!($(&bits)),
				n => quote!($(&bits) >> $(n.to_string())),
			};
			let field = match top {
				true => shifted,
				false => quote!($(super::rust_atom(shifted)) & $(format!("{:#x}", (1u128 << width) - 1))),
			};
			let range = IntRange::unsigned_bits(width);
			let narrow = RustInt::from_range(range);
			let tokens = match narrow.name() == int {
				true => field,
				false => quote!($(super::rust_atom(field)) as $(narrow.name())),
			};
			self.range_env.set_var(*var, range);
			self.inlined.insert(
				*var,
				Val {
					tokens,
					ty: IrType::Int(narrow.range()),
					is_ref: false,
				},
			);
		}
		let value = self.emit_expr(&body.ret)?;
		self.tuples.insert(var, vec![value]);
		Ok(Some(2))
	}

	/// The type of a value read from an input which it leaves empty.
	fn whole<'i>(&self, body: &'i Block) -> Option<Called<'i>> {
		let [
			Stmt::Let {
				var,
				op: Op::CallDecode {
					ty,
					nominal,
					codec,
					args,
				},
				..
			},
			Stmt::Let {
				var: left,
				op: Op::Remaining,
				..
			},
			Stmt::Do(Op::Guard { cond, .. }),
		] = body.stmts.as_slice()
		else {
			return None;
		};
		let IrExpr::Tuple(items) = &body.ret else {
			return None;
		};
		(mentions(cond, |e| matches!(e, IrExpr::Var(v) if v == left))
			&& matches!(items.as_slice(), [IrExpr::Var(v), IrExpr::Const(IrConst::Unit)] if v == var)
			&& reads_everything(&self.rt, *ty, codec))
		.then_some(Called {
			ty: *ty,
			nominal: *nominal,
			codec,
			args,
		})
	}

	/// Reads `body` from an input of its own; its items stand for those of the tuple it returns.
	fn emit_sub(&mut self, var: VarId, input: rust::Tokens, body: &Block) -> Result<rust::Tokens> {
		if let Some(called) = self.whole(body) {
			let call = self.decode_call(&called, quote!(&mut $input))?;
			let value = Val {
				tokens: quote!($call?),
				ty: IrType::Pds(called.nominal.unwrap_or(called.ty)),
				is_ref: false,
			};
			self.tuples.insert(var, vec![value]);
			return Ok(quote!());
		}
		let sub = self.declare("sub");
		let head = quote!(let $(&sub) = &mut $input;);
		let prev = std::mem::replace(&mut self.io_ident, sub);
		let stmts = self.open_block(var, body)?;
		self.io_ident = prev;
		Ok(layout::lines([head, stmts]))
	}

	/// The statements of `body` as part of the block around it.
	/// The statements of `body` as part of the block around it.
	fn open_block(&mut self, var: VarId, body: &Block) -> Result<rust::Tokens> {
		let prev = std::mem::replace(&mut self.opened, true);
		let stmts = self.stmts_of(body)?;
		self.opened = prev;
		if let IrExpr::Tuple(items) = &body.ret {
			let mut vals = Vec::with_capacity(items.len());
			for e in items {
				vals.push(self.emit_expr(e)?);
			}
			self.tuples.insert(var, vals);
		} else {
			let ret = self.emit_expr(&body.ret)?;
			self.inlined.insert(var, ret);
		}
		Ok(stmts)
	}

	/// Bindings of operations whose blocks need no scope of their own.
	pub(super) fn emit_flat_let(
		&mut self,
		var: VarId,
		name: &str,
		op: &Op,
	) -> Result<Option<rust::Tokens>> {
		let io = self.io_ident.clone();
		match op {
			Op::SubInput { len, body } => {
				let n = self.emit_usize_len(len, true)?;
				Ok(Some(self.emit_sub(var, quote!($io.take($n)?), body)?))
			}
			Op::MeasureWriteLen { body } => {
				let start = self.declare("start");
				let stmts = self.emit_block_stmts(body)?;
				let written = self.declare("written");
				self.usizes.insert(var, written.clone());
				Ok(Some(layout::lines([
					quote!(let $(&start) = $(&io).len();),
					stmts,
					quote!(let $written = $io.len() - $start;),
				])))
			}
			Op::PeekAndConsume { .. }
				if self.target == Wire::Bytes
					&& let Some(flagged) = flagged(op) =>
			{
				let more = self.declare("more");
				let flag = format!("{:#x}", flagged.flag);
				let mask = format!("{:#x}", flagged.mask);
				let item = Block {
					stmts: flagged.item.stmts.clone(),
					ret: IrExpr::Tuple(vec![flagged.item.ret.clone()]),
				};
				let stmts = self.open_block(var, &item)?;
				(self.tuples.entry(var).or_default()).push(Val {
					tokens: quote!($(&more)),
					ty: IrType::Bool,
					is_ref: false,
				});
				Ok(Some(layout::lines([
					quote!(let $more = $(&io).peek()? & $flag != 0;),
					quote!($io.mask_next($mask);),
					stmts,
				])))
			}
			Op::MeasureRead { body } if self.sizes_only.contains(&var) => {
				let start = self.declare("start");
				let head = quote!(let $(&start) = $(&io).offset(););
				let block = Block {
					stmts: body.stmts.clone(),
					ret: IrExpr::Tuple(vec![body.ret.clone()]),
				};
				let stmts = self.open_block(var, &block)?;
				let read = self.declare("read");
				self.sized.insert(var, read.clone());
				Ok(Some(layout::lines([
					head,
					stmts,
					quote!(let $read = $io.offset() - $start;),
				])))
			}
			Op::MeasureRead { body } if self.framed && self.target == Wire::Bytes => {
				let start = self.declare("start");
				let (stmts, ret) = self.emit_block_parts(body)?;
				let item = self.declare("item");
				let end = self.declare("end");
				let raw = self.declare("raw");
				let ty = ret.ty.clone();
				let value = self.as_owned(ret)?;
				self.tuples.insert(
					var,
					vec![
						Val {
							tokens: quote!($(&item)),
							ty,
							is_ref: false,
						},
						Val {
							tokens: quote!($(&raw)),
							ty: IrType::Bytes,
							is_ref: true,
						},
					],
				);
				Ok(Some(layout::lines([
					quote!(let $(&start) = $(&io).offset();),
					stmts,
					quote!(let $item = $value;),
					quote!(let $(&end) = $(&io).offset();),
					quote!($(&io).rewind($(&start));),
					quote!(let $raw = $io.u8_slice($end - $start)?;),
				])))
			}
			Op::CaptureEncode {
				wire: Wire::Bytes,
				body,
			} if only_encodes(body).is_some()
				&& (self.marked.contains(&var)
					|| self.framed && !self.multi_use_vars.contains(&var)) =>
			{
				self.ctx.requirements.own_io(
					Direction::Output,
					self.ctx.core.types,
					self.ctx.core.id,
				)?;
				let part = self.declare(name);
				let prev = std::mem::replace(&mut self.io_ident, format!("&mut {part}"));
				let stmts = self.emit_block_stmts(body)?;
				self.io_ident = prev;
				if self.marked.contains(&var) {
					self.bind(var, part.clone(), IrType::Bytes, false);
					return Ok(Some(layout::lines([
						quote!(let mut $(&part) = $(self.ctx.io.output())::new();),
						stmts,
						quote!(let mut $(&part) = $part.into_inner();),
					])));
				}
				self.inlined.insert(
					var,
					Val {
						tokens: quote!($(&part).into_inner()),
						ty: IrType::Bytes,
						is_ref: false,
					},
				);
				Ok(Some(layout::lines([
					quote!(let mut $part = $(self.ctx.io.output())::new();),
					stmts,
				])))
			}
			_ => Ok(None),
		}
	}

	pub(super) fn target_ty(&self, id: TypeId) -> rust::Tokens {
		if id == self.ctx.core.id {
			quote!(Ty)
		} else {
			self.ctx.core.names.item(id, "Ty")
		}
	}
}
