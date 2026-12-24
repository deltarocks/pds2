use anyhow::Result;
use genco::prelude::*;

use crate::codec::shape::{
	flagged, Called, fixed_scalar, length_read, list_read, map_read, mentions, only_decodes, packed_widths,
	reads_everything, unsigned_varint,
};
use crate::codec::{
	Block, ConstructKind, Endian, IntRange, IrConst, IrExpr, IrType, Op, Stmt, VarId,
	block_min_decode_size, value_range, var_used_in_stmts_or_expr,
};
use crate::generator::common::resolve_alias;
use crate::generator::layout;
use crate::lang::js;
use crate::specializer::ts::typed_array;
use crate::specializer::{CodecCx, Direction, Scalar, Wire};

use super::stmt::Tail;
use super::{TsEmitter, TsInt, Val, js_atom};

impl TsEmitter<'_, '_> {
	pub(super) fn decode_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<js::Tokens>,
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
			&& let Op::CallDecode { ty: counted, .. } = op
		{
			let (_, count) = self.emit_op_value(op, Some(ty))?;
			self.take_before(out);
			let range = value_range(self.ctx.core.types, self.ctx.core.elab.reg, *counted);
			let safe = range.is_some_and(|r| r.fits(IntRange::JS_SAFE));
			let signed = range.is_none_or(|r| r.min < 0);
			let ident = self.declare(name);
			out.push(match safe {
				true => quote!(const $(&ident) = $(count.tokens);),
				false => quote!(const $(&ident) = Number($(count.tokens));),
			});
			let conds: Vec<js::Tokens> = [
				(!safe).then(|| quote!(!Number.isSafeInteger($(&ident)))),
				signed.then(|| quote!($(&ident) < 0)),
			]
			.into_iter()
			.flatten()
			.collect();
			if !conds.is_empty() {
				let errors = self.perror();
				out.push(quote! {
					if ($(for c in conds join( || ) => $c)) {
						throw new $errors.InvalidLength.Error();
					}
				});
			}
			self.bind(*var, ident, IrType::Int(TsInt::JS_LEN));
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
			out.push(quote!(const $(&at) = $(&io).offset;));
			let test = Block {
				stmts: body.stmts.clone(),
				ret: commit[0].clone(),
			};
			let (test, cond) = self.scoped(|em| {
				let stmts = em.stmts_of(&test, &Tail::Drop)?;
				Ok((stmts, em.emit_expr(&test.ret)?.tokens))
			})?;
			out.extend(test);
			self.take_before(out);
			let then = self.block(then_blk, &Tail::Drop)?;
			out.push(quote!(if ($cond) $(layout::block(then))));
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
		] = stmts
			&& matches!(buf.as_ref(), IrExpr::Var(v) if v == raw)
			&& !mentions(&blk.ret, |e| matches!(e, IrExpr::TupleGet { index: 1, .. }))
		{
			return self.emit_unpacked(*var, body, out);
		}
		self.framed_idiom(blk, i, out)
	}

	/// Parts of a message behind their length.
	fn framed_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let [
			Stmt::Let {
				var: len,
				op: Op::CallDecode { ty, codec, .. },
				..
			},
			next,
			rest @ ..,
		] = &blk.stmts[i..]
		else {
			return Ok(None);
		};
		let (Stmt::Let {
			op: op @ (Op::SubInput { len: n, .. } | Op::ReadBytes(n)),
			..
		}
		| Stmt::Do(op @ Op::SubInput { len: n, .. })) = next
		else {
			return Ok(None);
		};
		let inside = match op {
			Op::SubInput { body, .. } => var_used_in_stmts_or_expr(*len, &body.stmts, &body.ret),
			_ => false,
		};
		if self.keys.is_none()
			|| !unsigned_varint(&self.rt, *ty, codec)
			|| !mentions(n, |e| matches!(e, IrExpr::Var(v) if v == len))
			|| inside
			|| var_used_in_stmts_or_expr(*len, rest, &blk.ret)
		{
			return Ok(None);
		}
		let protobuf = self.ctx.core.runtime("protobuf");
		let io = self.io_ident.clone();
		let framed = quote!($protobuf.len($io));
		match (next, op) {
			(Stmt::Let { var, .. }, Op::SubInput { body, .. }) => {
				out.extend(self.emit_sub(*var, framed, body)?);
			}
			(Stmt::Let { var, .. }, _) => {
				self.inlined.insert(
					*var,
					Val {
						tokens: quote!($framed.read_rest()),
						ty: IrType::Bytes,
					},
				);
			}
			(_, Op::SubInput { body, .. }) => {
				out.extend(self.emit_sub_stmts(framed, body, Vec::new())?);
			}
			_ => return Ok(None),
		}
		Ok(Some(2))
	}

	fn emit_map_read(
		&mut self,
		stmts: &[Stmt],
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let Some(map) = map_read(stmts) else {
			return Ok(None);
		};
		let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		if self.struct_ir(own).ty.as_map().is_none() {
			return Ok(None);
		}
		let count = self.emit_js_number(map.count)?;
		self.take_before(out);
		let entries = self.declare("entries");
		out.push(quote!(const $(&entries): Ty = new Map();));
		let stmts = self.scoped(|em| {
			let index = em.declare("i");
			let mut stmts = em.emit_stmt(map.key)?;
			let key = em.emit_expr(map.pair.0)?.tokens;
			let err = em.emit_error(map.duplicate)?;
			stmts.push(quote! {
				if ($(&entries).has($(&key))) {
					throw $err;
				}
			});
			let value = Block {
				stmts: map.value.to_vec(),
				ret: map.pair.1.clone(),
			};
			stmts.extend(em.stmts_of(&value, &Tail::Drop)?);
			let value = em.emit_expr(map.pair.1)?.tokens;
			em.take_before(&mut stmts);
			stmts.push(quote!($(&entries).set($key, $value);));
			let i = &index;
			Ok(quote!(for (let $i = 0; $i < $count; $i++) $(layout::block(stmts))))
		})?;
		out.push(stmts);
		self.inlined.insert(
			map.entries,
			Val {
				tokens: quote!($entries),
				ty: IrType::Pds(self.ctx.core.id),
			},
		);
		Ok(Some(3))
	}

	fn emit_list_read(
		&mut self,
		blk: &Block,
		i: usize,
		items: VarId,
		count: &IrExpr,
		body: &Block,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let returned = matches!(
			&blk.ret,
			IrExpr::Construct {
				ty,
				kind: ConstructKind::ListExpr(e),
			} if *ty == self.ctx.core.id && matches!(e.as_ref(), IrExpr::Var(v) if *v == items)
		) && i + 2 == blk.stmts.len();
		if !returned {
			return Ok(None);
		}
		let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		let sir = self.struct_ir(own);
		let elem = (sir.ty.as_list()).or_else(|| sir.ty.as_fixed_array().map(|(e, ..)| e));
		let typed = elem.and_then(|e| typed_array(self.ctx.core.names, e));
		let io = self.io_ident.clone();
		let n = self.emit_js_number(count)?;
		self.take_before(out);
		let number = only_decodes(body)
			.filter(|c| c.nominal.is_none() && self.target == Wire::Bytes)
			.and_then(|c| fixed_scalar(&self.rt, c.ty, c.codec));
		let value = match (typed, number) {
			(Some(_), Some(number)) if number.scalar == Scalar::U8 => quote!($io.copy_bytes($n)),
			(Some(array), Some(number)) => {
				let size = match crate::codec::const_int_of(count) {
					Some(n) => quote!($((n * number.bytes as i128).to_string())),
					None if number.bytes == 1 => n,
					None => quote!($(js_atom(n)) * $(number.bytes.to_string())),
				};
				if number.endian == Endian::Le || number.bytes == 1 {
					quote!(new $array($io.copy_bytes($size).buffer))
				} else {
					let bytes = self.declare("bytes");
					let swap = self.ctx.core.runtime(match number.bytes {
						2 => "swap16",
						4 => "swap32",
						_ => "swap64",
					});
					out.push(quote!(const $(&bytes) = $io.copy_bytes($size);));
					out.push(quote!($swap($(&bytes).buffer);));
					quote!(new $array($bytes.buffer))
				}
			}
			(typed, _) => {
				let ident = self.declare("items");
				if let Some(array) = typed {
					let least = match self.target {
						Wire::Bytes => block_min_decode_size(&self.rt, self.ctx.codec(), body).max(1),
						Wire::Bits => 1,
					};
					out.push(match least {
						1 => quote!($io.expect($(&n));),
						least => quote!($io.expect($(js_atom(n.clone())) * $(least.to_string()));),
					});
					out.push(quote!(const $(&ident) = new $array($(&n));));
				} else {
					out.push(quote!(const $(&ident): Ty = [];));
				}
				let read = self.scoped(|em| {
					let i = &em.declare("i");
					let mut stmts = em.stmts_of(body, &Tail::Drop)?;
					let item = em.emit_expr(&body.ret)?.tokens;
					em.take_before(&mut stmts);
					stmts.push(match typed {
						Some(_) => quote!($(&ident)[$i] = $item;),
						None => quote!($(&ident).push($item);),
					});
					Ok(quote!(for (let $i = 0; $i < $n; $i++) $(layout::block(stmts))))
				})?;
				out.push(read);
				quote!($ident)
			}
		};
		self.inlined.insert(
			items,
			Val {
				tokens: value,
				ty: IrType::Pds(self.ctx.core.id),
			},
		);
		Ok(Some(2))
	}

	/// Fields of fixed widths are taken out of the number their bytes make.
	fn emit_unpacked(
		&mut self,
		var: VarId,
		body: &Block,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let Some(widths) = packed_widths(body, |op| match op {
			Op::ReadBits(n) => Some(n),
			_ => None,
		}) else {
			return Ok(None);
		};
		let total: u32 = widths.iter().sum();
		let io = self.io_ident.clone();
		let bits = self.declare("packed");
		let small = total <= 32;
		if total == 8 {
			out.push(quote!(const $(&bits) = $io.read();));
		} else {
			let (zero, next) = match small {
				true => ("0", quote!((($(&bits) << 8) | $(&io).read()) >>> 0)),
				false => ("0n", quote!(($(&bits) << 8n) | BigInt($(&io).read()))),
			};
			out.push(quote!($io.expect($((total / 8).to_string()));));
			out.push(quote!(let $(&bits) = $zero;));
			out.push(quote! {
				for (let i = 0; i < $((total / 8).to_string()); i++) {
					$(&bits) = $next;
				}
			});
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
				out.extend(self.emit_stmt(stmt)?);
				continue;
			};
			let width = widths.next().expect("a width for every field");
			let top = left == total;
			left -= width;
			let mask = format!("{:#x}", (1u128 << width) - 1);
			let range = IntRange::unsigned_bits(width);
			let tokens = match (small, left) {
				(true, 0) if top => quote!($(&bits)),
				(true, 0) => quote!($(&bits) & $mask),
				(true, n) if top => quote!($(&bits) >>> $(n.to_string())),
				(true, n) => quote!(($(&bits) >>> $(n.to_string())) & $mask),
				(false, 0) => quote!($(&bits) & $(format!("{mask}n"))),
				(false, n) if top => quote!($(&bits) >> $(format!("{n}n"))),
				(false, n) => quote!(($(&bits) >> $(format!("{n}n"))) & $(format!("{mask}n"))),
			};
			let tokens = match small || !range.fits(IntRange::JS_SAFE) {
				true => tokens,
				false => quote!(Number($tokens)),
			};
			self.range_env.set_var(*var, range);
			self.inlined.insert(
				*var,
				Val {
					tokens,
					ty: IrType::Int(range),
				},
			);
		}
		let value = self.emit_expr(&body.ret)?;
		self.take_before(out);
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
	fn emit_sub(&mut self, var: VarId, input: js::Tokens, body: &Block) -> Result<Vec<js::Tokens>> {
		self.ctx.own_io(Direction::Input)?;
		if let Some(called) = self.whole(body) {
			let value = Val {
				tokens: self.decode_call(&called, input)?,
				ty: IrType::Pds(called.nominal.unwrap_or(called.ty)),
			};
			self.tuples.insert(var, vec![value]);
			return Ok(vec![]);
		}
		let sub = self.declare("sub");
		let mut out = vec![quote!(const $(&sub) = $input;)];
		let prev = std::mem::replace(&mut self.io_ident, sub);
		self.open_block(var, body, &mut out)?;
		self.io_ident = prev;
		Ok(out)
	}

	/// The statements of `body` as part of the block around it.
	fn open_block(&mut self, var: VarId, body: &Block, out: &mut Vec<js::Tokens>) -> Result<()> {
		let prev = std::mem::replace(&mut self.opened, true);
		out.extend(self.stmts_of(body, &Tail::Drop)?);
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
		self.take_before(out);
		Ok(())
	}

	/// Bindings of operations whose blocks need no scope of their own.
	pub(super) fn emit_flat_let(&mut self, var: VarId, op: &Op) -> Result<Option<Vec<js::Tokens>>> {
		let io = self.io_ident.clone();
		match op {
			Op::SubInput { len, body } => {
				let n = self.emit_js_number(len)?;
				Ok(Some(self.emit_sub(var, quote!($io.take($n)), body)?))
			}
			Op::MeasureWriteLen { body } => {
				let start = self.declare("start");
				let mut out = vec![quote!(const $(&start) = $(&io).length;)];
				out.extend(self.block(body, &Tail::Drop)?);
				let written = self.declare("written");
				out.push(quote!(const $(&written) = $io.length - $start;));
				self.bind(var, written, IrType::Int(TsInt::JS_LEN));
				Ok(Some(out))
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
				let mut out = vec![
					quote!(const $(&more) = ($(&io).peek() & $flag) !== 0;),
					quote!($io.mask_next($mask);),
				];
				self.open_block(var, &item, &mut out)?;
				(self.tuples.entry(var).or_default()).push(Val {
					tokens: quote!($more),
					ty: IrType::Bool,
				});
				Ok(Some(out))
			}
			Op::MeasureRead { body } if self.sizes_only.contains(&var) => {
				let start = self.declare("start");
				let mut out = vec![quote!(const $(&start) = $(&io).offset;)];
				let body = Block {
					stmts: body.stmts.clone(),
					ret: IrExpr::Tuple(vec![body.ret.clone()]),
				};
				self.open_block(var, &body, &mut out)?;
				let read = self.declare("read");
				out.push(quote!(const $(&read) = $io.offset - $start;));
				self.sized.insert(var, quote!($read));
				Ok(Some(out))
			}
			_ => Ok(None),
		}
	}
}
