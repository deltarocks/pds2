use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::shape::{
	Called, Crossing, decode_crossing, encode_crossing, fixed_scalar, implicit, leading_exprs,
	map_write, only_encodes, packed_widths, reads_on_path, tail_op, brief, constant_size, is_message, noted, marked, nests, unsigned_varint, until_empty,
};
use crate::codec::{
	Block, CodecIr, Endian, FloatTy, IntRange, IrConst, IrExpr, IrPattern, IrType, Op, Stmt,
	VarId, block_is_fail, collect_pattern_vars, const_int_of, expr_uses_param,
	match_len_encode_stmt, var_used_in_stmts_or_expr,
};
use crate::generator::common::resolve_alias;
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::js;
use crate::specializer::{CodecCx, EncodeCheck, Scalar, Wire};
use crate::struct_ir::SparseField;

use super::{Mode, TsEmitter, TsInt, js_atom, ts_bit_pattern_literal};

/// What becomes of the value of a block.
#[derive(Clone)]
pub(super) enum Tail {
	Drop,
	Return,
	Assign(String),
}

impl Tail {
	pub(super) fn of(&self, value: js::Tokens) -> js::Tokens {
		match self {
			Self::Drop => quote!(),
			Self::Return => quote!(return $value;),
			Self::Assign(to) => quote!($to = $value;),
		}
	}
}

impl TsEmitter<'_, '_> {
	pub(super) fn serialize(mut self, ir: &CodecIr) -> Result<js::Tokens> {
		self.find_keys(&ir.decode);
		if let Some((crossing, val)) = encode_crossing(&ir.encode)
			&& let Some(call) = self.encode_across(&crossing, val)?
		{
			return Ok(call);
		}
		let stmts = self.block(&ir.encode, &Tail::Drop)?;
		Ok(layout::lines(stmts))
	}

	pub(super) fn size_of(mut self, ir: &CodecIr) -> Result<js::Tokens> {
		self.find_keys(&ir.decode);
		if let Some((crossing, val)) = encode_crossing(&ir.encode) {
			let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = &crossing;
			if inner.args.is_empty()
				&& let Some((ty, value)) = self.call_value(inner.ty, val)?
			{
				let size = self.ctx.core.names.codec_fn(ty, "size_of", Some(inner.codec));
				return Ok(match crossing {
					Crossing::BitsInBytes { octets: Some(n), .. } => quote!(return $(n.to_string());),
					Crossing::BitsInBytes { octets: None, .. } => {
						quote!(return Math.ceil($size($value) / 8);)
					}
					Crossing::BytesInBits { .. } => quote!(return $size($value) * 8;),
				});
			}
		}
		if let Some(size) = self.size_by_parts(&ir.encode)? {
			return Ok(size);
		}
		let stmts = self.size_stmts(&ir.encode)?;
		Ok(layout::lines(stmts))
	}

	pub(super) fn deserialize(mut self, ir: &CodecIr) -> Result<js::Tokens> {
		if let Some(crossing) = decode_crossing(&ir.decode)
			&& let Some(call) = self.decode_across(&crossing)?
		{
			return Ok(call);
		}
		let stmts = self.block(&ir.decode, &Tail::Return)?;
		Ok(layout::lines(stmts))
	}

	fn across(&self, name: &'static str) -> js::Tokens {
		let bits = self.ctx.core.runtime("bits");
		quote!($bits.cross.$name)
	}

	fn encode_across(
		&mut self,
		crossing: &Crossing<'_>,
		val: &IrExpr,
	) -> Result<Option<js::Tokens>> {
		let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = crossing;
		let Some((ty, value)) = self.call_value(inner.ty, val)? else {
			return Ok(None);
		};
		let ser = self.ctx.core.names.codec_fn(ty, "serialize", Some(inner.codec));
		let ser = quote!((v, o) => $ser(v, o));
		Ok(Some(match crossing {
			Crossing::BitsInBytes { octets: Some(n), .. } => {
				let across = self.across("bits_serialize_to");
				quote!($across($value, output, $(n.to_string()), $ser);)
			}
			Crossing::BitsInBytes { octets: None, .. } => {
				let across = self.across("bits_serialize");
				quote!($across($value, output, $ser);)
			}
			Crossing::BytesInBits { .. } => {
				let across = self.across("octets_serialize");
				quote!($across($value, output, $ser);)
			}
		}))
	}

	fn decode_across(&mut self, crossing: &Crossing<'_>) -> Result<Option<js::Tokens>> {
		let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = crossing;
		let read = self.decode_call(inner, quote!(i))?;
		let read = quote!((i) => $read);
		Ok(Some(match crossing {
			Crossing::BitsInBytes { octets: Some(n), .. } => {
				let across = self.across("bits_deserialize_to");
				quote!(return $across(input, $(n.to_string()), $read);)
			}
			Crossing::BitsInBytes { octets: None, .. } => {
				let across = self.across("bits_deserialize");
				quote!(return $across(input, $read);)
			}
			Crossing::BytesInBits { .. } => {
				let across = self.across("octets_deserialize");
				quote!(return $across(input, $read);)
			}
		}))
	}

	/// The call reading a value.
	pub(super) fn decode_call(&mut self, called: &Called<'_>, io: js::Tokens) -> Result<js::Tokens> {
		let ty = called.nominal.unwrap_or(called.ty);
		let names = self.ctx.core.names;
		let callee = if called.codec == self.ctx.codec() {
			names.deserialize(ty)
		} else {
			names.codec_fn(ty, "deserialize", Some(called.codec))
		};
		let args = [vec![io], self.passed_args(ty, called.args)?].concat();
		Ok(layout::call(callee, args))
	}

	pub(super) fn passed_args(
		&mut self,
		ty: TypeId,
		args: &[(Ident, IrExpr)],
	) -> Result<Vec<js::Tokens>> {
		let params = &self.ctx.core.types[ty].params;
		params
			.iter()
			.map(|(name, param)| {
				let (_, e) = (args.iter())
					.find(|(n, _)| n == name)
					.ok_or_else(|| anyhow!("missing arg {name:?} for decode call"))?;
				self.emit_arg(e, *param)
			})
			.collect()
	}

	fn emit_arg(&mut self, e: &IrExpr, param: TypeId) -> Result<js::Tokens> {
		let v = self.emit_expr(e)?;
		Ok(match param.is_valid() {
			true => self.coerce_ts_val(v, param)?.tokens,
			false if matches!(v.ty, IrType::Int(_)) => self.cast_val_to_int(v, TsInt::Number),
			false => v.tokens,
		})
	}

	/// The type and the argument of a call writing `val`.
	pub(super) fn call_value(
		&mut self,
		ty: TypeId,
		val: &IrExpr,
	) -> Result<Option<(TypeId, js::Tokens)>> {
		let (ty, val) = match val {
			IrExpr::Coerce { val: inner, ty: to }
				if to.is_valid() && self.ctx.core.types[*to].nominal =>
			{
				(*to, inner.as_ref())
			}
			IrExpr::Coerce { val: inner, .. } => (ty, inner.as_ref()),
			_ => (ty, val),
		};
		if self.ctx.core.types.is_void(ty) {
			return Ok(None);
		}
		let v = self.emit_expr(val)?;
		Ok(Some((ty, self.coerce_ts_val(v, ty)?.tokens)))
	}

	/// The items `body` writes, when they are numbers of a fixed width.
	pub(super) fn numbers(&self, body: &Block) -> Option<crate::codec::shape::FixedScalar> {
		let (called, val) = only_encodes(body)?;
		let IrExpr::Coerce { val, ty } = val else {
			return None;
		};
		(matches!(val.as_ref(), IrExpr::Var(_))
			&& self.ctx.core.types.nominal(*ty).is_none()
			&& self.target == Wire::Bytes)
			.then(|| fixed_scalar(&self.rt, called.ty, called.codec))?
	}

	/// Values of fields which may be absent, and what their arm does.
	pub(super) fn present_arm<'i>(
		&mut self,
		scrutinee: &IrExpr,
		arms: &'i [(IrPattern, Block)],
	) -> Result<(Option<js::Tokens>, &'i Block)> {
		let (IrExpr::OptRecordField { base, field }, [(IrPattern::Some(pat), some), _]) =
			(scrutinee, arms)
		else {
			bail!("a field is matched by {arms:?}");
		};
		let IrPattern::Bind(var, ty) = pat.as_ref() else {
			bail!("a field is matched by {pat:?}");
		};
		let base = self.emit_expr(base)?;
		let IrType::Pds(owner) = base.ty else {
			bail!("absent fields of {:?}", base.ty);
		};
		let owner = self.unwrap_transparent(owner);
		let names = self.ctx.core.names;
		let sir = self.struct_ir(owner);
		let shape = (sir.ty.find_sparse_field(field))
			.ok_or_else(|| anyhow!("{field:?} is no field of {:?}", self.ctx.core.types[owner].name))?;
		let recv = js_atom(base.tokens);
		let place = quote!($(&recv).$(names.field(owner, field.as_str())));
		Ok(match shape {
			SparseField::Direct { .. } => {
				self.places.insert(*var, (place, ty.clone()));
				(None, some)
			}
			SparseField::Repeated { .. } => {
				let whole = matches!(some.stmts.as_slice(), [Stmt::Do(Op::ForEach { .. })]);
				if whole {
					self.places.insert(*var, (quote!($place ?? []), ty.clone()));
					(None, some)
				} else {
					self.places.insert(*var, (place.clone(), ty.clone()));
					(Some(quote!($place !== undefined)), some)
				}
			}
			SparseField::Optional { .. } => {
				self.places.insert(*var, (place.clone(), ty.clone()));
				(Some(quote!($place !== undefined)), some)
			}
			SparseField::Oneof { group, .. } => {
				let kind = names.variant(owner, field.as_str());
				let group = quote!($recv.$(names.field(owner, group.as_str())));
				self.places.insert(*var, (quote!($(&group).value), ty.clone()));
				(Some(quote!($group?.kind === $(quoted(kind)))), some)
			}
		})
	}

	/// The statements of a block, with names of their own, and what becomes of its value.
	pub(super) fn block(&mut self, blk: &Block, tail: &Tail) -> Result<Vec<js::Tokens>> {
		self.scoped(|em| em.stmts_of(blk, tail))
	}

	/// Statements which had to come before the expression just emitted.
	pub(super) fn take_before(&mut self, out: &mut Vec<js::Tokens>) {
		out.append(&mut self.before);
	}

	pub(super) fn stmts_of(&mut self, blk: &Block, tail: &Tail) -> Result<Vec<js::Tokens>> {
		let mut out = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
			let stmt = &blk.stmts[i];
			let rest = &blk.stmts[i + 1..];
			let short = match self.mode {
				Mode::Size => None,
				_ => self.emit_short(blk, i, &mut out)?,
			};
			let idiom = match self.mode {
				_ if short.is_some() => short,
				Mode::Decode => self.decode_idiom(blk, i, &mut out)?,
				_ => self.encode_idiom(blk, i, &mut out)?,
			};
			if let Some(taken) = idiom {
				i += taken;
				continue;
			}
			if let Stmt::Let { var, name, ty, op } = stmt {
				let is_ret = rest.is_empty() && matches!(&blk.ret, IrExpr::Var(v) if v == var);
				if is_ret && matches!(op, Op::If { .. } | Op::Match { .. }) && !self.opened {
					out.extend(self.branches(op, tail, Some(ty))?);
					return Ok(out);
				}
				if self.op_diverges(op) {
					out.extend(self.branches(op, &Tail::Drop, None)?);
					return Ok(out);
				}
				if self.is_never_type(ty) {
					let (setup, value) = self.emit_op_value(op, Some(ty))?;
					self.take_before(&mut out);
					out.push(setup);
					out.push(quote!(return $(value.tokens);));
					return Ok(out);
				}
				let borrowed = matches!(
					rest.first(),
					Some(Stmt::Let { op: Op::Utf8Decode(_), .. } | Stmt::Do(Op::Guard { .. }))
				);
				if borrowed && self.reads_next(*var, op, rest, &blk.ret) {
					let io = self.io_ident.clone();
					let tokens = match op {
						Op::ReadBytes(n) => {
							let n = self.emit_js_number(n)?;
							Some(quote!($io.read_bytes($n)))
						}
						Op::ReadRestBytes => Some(quote!($io.read_rest())),
						_ => None,
					};
					if let Some(tokens) = tokens {
						let ty = IrType::Bytes;
						self.inlined.insert(*var, super::Val { tokens, ty });
						i += 1;
						continue;
					}
				}
				if let Op::Eval(IrExpr::MatchExpr { scrutinee, arms }) = op
					&& !expr_uses_param(scrutinee, &self.param_vars)
				{
					let arms: Vec<_> = (arms.iter())
						.map(|(p, e)| (p.clone(), Block::ret(e.clone())))
						.collect();
					let ident = self.declare(name);
					let stmts = self.match_stmts(scrutinee, &arms, &Tail::Assign(ident.clone()))?;
					out.push(quote!(let $(&ident): $(self.ts_ty(ty));));
					out.extend(stmts);
					self.bind(*var, ident, ty.clone());
					i += 1;
					continue;
				}
				if let Op::MapErr { .. } = op {
					let ident = self.declare(name);
					out.push(self.emit_caught(&ident, op, ty)?);
					self.bind(*var, ident, ty.clone());
					i += 1;
					continue;
				}
				if self.reads_next(*var, op, rest, &blk.ret) {
					let (setup, value) = self.emit_op_value(op, Some(ty))?;
					self.take_before(&mut out);
					out.push(setup);
					self.inlined.insert(*var, value);
					if let (IrType::Int(declared), Op::ReadBits(_)) = (ty, op) {
						let range = self.op_range(op);
						(self.range_env).set_var(*var, range.intersect(*declared).unwrap_or(range));
					}
					i += 1;
					continue;
				}
				if matches!(op, Op::If { .. } | Op::Match { .. }) {
					let ident = self.declare(name);
					let stmts = self.branches(op, &Tail::Assign(ident.clone()), Some(ty))?;
					out.push(quote!(let $(&ident): $(self.ts_ty(ty));));
					out.extend(stmts);
					self.bind(*var, ident, ty.clone());
					i += 1;
					continue;
				}
			}
			out.extend(self.emit_stmt(stmt)?);
			i += 1;
		}
		if !matches!(tail, Tail::Drop) {
			let ret = self.emit_expr(&blk.ret)?;
			self.take_before(&mut out);
			let is_unit = matches!(ret.ty, IrType::Unit);
			if !is_unit {
				out.push(tail.of(ret.tokens));
			}
		}
		out.retain(|s| !s.is_empty());
		Ok(out)
	}

	/// True if all that reads `var` is what is evaluated first after `op`.
	fn reads_next(&self, var: VarId, op: &Op, rest: &[Stmt], ret: &IrExpr) -> bool {
		if !matches!(
			op,
			Op::CallDecode { .. }
				| Op::ReadBytes(_)
				| Op::ReadRestBytes
				| Op::ReadBits(_)
				| Op::ReadFixed { .. }
				| Op::Utf8Decode(_)
				| Op::ChooseBitPattern(_)
				| Op::Remaining
		) {
			return false;
		}
		let once = |e: &IrExpr| reads_on_path(var, &Stmt::Do(Op::Eval(e.clone()))) == 1;
		match rest {
			[] => {
				let one_of_many = matches!(op, Op::CallDecode { .. })
					&& matches!(ret, IrExpr::Construct {
						kind: crate::codec::ConstructKind::Record(fields),
						..
					} if fields.len() > 1);
				!self.opened && !one_of_many && once(ret)
			}
			[next, more @ ..] => {
				reads_on_path(var, next) == 1
					&& !var_used_in_stmts_or_expr(var, more, ret)
					&& !matches!(next, Stmt::Let { op: Op::Eval(e), .. } if matches!(e, IrExpr::Var(_)))
					&& leading_exprs(next).into_iter().any(once)
			}
		}
	}

	fn encode_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let stmts = &blk.stmts[i..];
		if let [capture, branch, ..] = stmts
			&& let Some(part) = implicit(capture, branch)
		{
			let cond = self.not_zero(&part)?;
			let then = self.block(&part.then, &Tail::Drop)?;
			out.push(quote!(if ($cond) $(layout::block(then))));
			return Ok(Some(2));
		}
		if let [Stmt::LetMut { .. }, Stmt::Do(Op::ForEach { list, body, .. }), ..] = stmts
			&& map_write(body).is_some()
			&& self.is_map_expr(list)?
		{
			return Ok(Some(1));
		}
		let Stmt::Let {
			var,
			name,
			op: Op::CaptureEncode { wire, body },
			..
		} = &stmts[0]
		else {
			return Ok(None);
		};
		if *wire == Wire::Bytes
			&& let Some((called, IrExpr::Coerce { val, .. })) = only_encodes(body)
			&& let IrExpr::Const(IrConst::Pds(value)) = val.as_ref()
			&& value.ty.is_some()
			&& let Ok(bytes) = self.rt.encode_val(called.codec, value)
		{
			self.constants.insert(*var, bytes);
			return Ok(Some(1));
		}
		let written_at = stmts.iter().position(|s| {
			matches!(s, Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if v == var)
		});
		match (wire, written_at) {
			(Wire::Bits, _) => self.emit_packed(blk, i, *var, body, out),
			(Wire::Bytes, Some(at)) if self.target == Wire::Bytes => {
				let after = [&stmts[at + 1..], &[Stmt::Do(Op::Eval(blk.ret.clone()))]].concat();
				if after.iter().any(|s| !only_measures(*var, s)) {
					return Ok(None);
				}
				self.emit_captured(blk, i, at, *var, name, body, out)
			}
			_ => Ok(None),
		}
	}

	/// Bytes captured to be written at once are written in place.
	#[allow(clippy::too_many_arguments)]
	fn emit_captured(
		&mut self,
		blk: &Block,
		i: usize,
		at: usize,
		var: VarId,
		name: &str,
		body: &Block,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let stmts = &blk.stmts[i..];
		let between = &stmts[1..at];
		let reads: Vec<&Stmt> = between.iter().filter(|s| reads_on_path(var, s) > 0).collect();
		if let [len] = reads.as_slice()
			&& let Some((ty, codec)) = match_len_encode_stmt(len, var)
			&& between.last().is_some_and(|s| std::ptr::eq(s, *len))
		{
			for stmt in &between[..between.len() - 1] {
				out.extend(self.emit_stmt(stmt)?);
			}
			if unsigned_varint(&self.rt, ty, codec)
				&& self.ctx.core.types.nominal(ty).is_none()
				&& only_encodes(body).is_some_and(|(called, _)| {
					is_message(&self.rt, called.ty, called.codec)
						&& constant_size(&self.rt, called.ty, called.codec).is_none()
				}) && brief(&self.rt, body)
			{
				let start = self.declare("start");
				let io = self.io_ident.clone();
				out.push(quote!(const $(&start) = $(&io).short_len();));
				out.extend(self.block(body, &Tail::Drop)?);
				out.push(quote!($io.end_short_len($start);));
				return Ok(Some(at + 1));
			}
			if self.nests
				&& let Some((called, val)) = only_encodes(body)
				&& noted(&self.rt, called.ty, called.codec)
			{
				out.push(self.emit_len(ty, codec, quote!(sizes.take()))?);
				match nests(&self.rt, called.ty, called.codec) {
					true => {
						if let Some((ty, value)) = self.call_value(called.ty, val)? {
							let names = self.ctx.core.names;
							let callee = names.codec_fn(ty, "serialize_measured", Some(called.codec));
							let io = self.io_ident.as_str();
							let args = vec![value, quote!($io), quote!(sizes)];
							self.take_before(out);
							out.push(quote!($(layout::call(callee, args));));
						}
					}
					false => out.extend(self.block(body, &Tail::Drop)?),
				}
				return Ok(Some(at + 1));
			}
			let prev = self.size_ctx.replace(self.ctx.sink());
			let mut lets = Vec::new();
			let size = self.size_value(body, &mut lets)?;
			self.size_ctx = prev;
			out.extend(lets);
			out.push(self.emit_len(ty, codec, size)?);
			out.extend(self.block(body, &Tail::Drop)?);
			return Ok(Some(at + 1));
		}
		if between.iter().any(|s| !matches!(s, Stmt::Do(Op::Guard { .. }))) {
			return Ok(None);
		}
		if reads.is_empty() && !var_used_in_stmts_or_expr(var, &stmts[at + 1..], &blk.ret) {
			out.extend(self.block(body, &Tail::Drop)?);
			return Ok(Some(at + 1));
		}
		let io = self.io_ident.clone();
		let start = self.declare("start");
		out.push(quote!(const $(&start) = $(&io).length;));
		out.extend(self.block(body, &Tail::Drop)?);
		self.regions.insert(var, start.clone());
		let measured = stmts[1..].iter().flat_map(leading_exprs).any(|e| {
			crate::codec::shape::mentions(e, |e| {
				matches!(e, IrExpr::Len(b) if matches!(b.as_ref(), IrExpr::Var(v) if *v == var))
			})
		});
		if measured {
			let written = self.declare(if name == "buf" { "written" } else { name });
			out.push(quote!(const $(&written) = $io.length - $start;));
			self.sized.insert(var, quote!($written));
		}
		for stmt in between {
			out.extend(self.emit_stmt(stmt)?);
		}
		Ok(Some(at + 1))
	}

	fn emit_len(&mut self, ty: TypeId, codec: &'static str, size: js::Tokens) -> Result<js::Tokens> {
		let io = self.io_ident.clone();
		if unsigned_varint(&self.rt, ty, codec) && self.ctx.core.types.nominal(ty).is_none() {
			let protobuf = self.ctx.core.runtime("protobuf");
			return Ok(quote!($protobuf.writeLen($io, $size);));
		}
		let ser = self.ctx.core.names.codec_fn(ty, "serialize", Some(codec));
		let size = super::Val {
			tokens: size,
			ty: IrType::Int(TsInt::JS_LEN),
		};
		let size = self.coerce_ts_val(size, ty)?.tokens;
		Ok(quote!($ser($size, $io);))
	}

	/// Bits of fixed widths are put together as a number.
	fn emit_packed(
		&mut self,
		blk: &Block,
		i: usize,
		var: VarId,
		body: &Block,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		let [_, Stmt::Do(Op::WriteBytes(IrExpr::BitsToBytes(bits))), rest @ ..] = &blk.stmts[i..]
		else {
			return Ok(None);
		};
		if !matches!(bits.as_ref(), IrExpr::Var(v) if *v == var)
			|| var_used_in_stmts_or_expr(var, rest, &blk.ret)
		{
			return Ok(None);
		}
		let Some(widths) = packed_widths(body, |op| match op {
			Op::WriteBits { count, .. } => Some(count),
			_ => None,
		}) else {
			return Ok(None);
		};
		let total: u32 = widths.iter().sum();
		let int = match total <= 32 {
			true => TsInt::Number,
			false => TsInt::BigInt,
		};
		let suffix = match int {
			TsInt::Number => "",
			TsInt::BigInt => "n",
		};
		let mut left = total;
		let mut parts = Vec::new();
		let mut widths = widths.into_iter();
		for stmt in &body.stmts {
			let Stmt::Do(Op::WriteBits { val, .. }) = stmt else {
				out.extend(self.emit_stmt(stmt)?);
				continue;
			};
			let width = widths.next().expect("a width for every value");
			left -= width;
			let signed = self.expr_range(val).min < 0;
			let value = js_atom(self.emit_int_as(val, int)?);
			let value = match signed && (width < 32 || int == TsInt::BigInt) {
				true => {
					let mask = format!("{:#x}{suffix}", (1u128 << width) - 1);
					quote!(($value & $mask))
				}
				false => value,
			};
			parts.push(match left {
				0 => value,
				n => quote!(($value << $(format!("{n}{suffix}")))),
			});
		}
		let bits = self.declare("packed");
		let value = layout::fill(parts, "|", layout::TS_TAB + 14, 1, quote!(;));
		out.push(quote!(const $(&bits) = $value));
		let io = self.io_ident.clone();
		for at in (0..total / 8).rev() {
			let shift = at * 8;
			let byte = match (int, shift) {
				(TsInt::Number, 0) => quote!($(&bits)),
				(TsInt::Number, n) => quote!($(&bits) >>> $(n.to_string())),
				(TsInt::BigInt, 0) => quote!(Number($(&bits) & 0xffn)),
				(TsInt::BigInt, n) => quote!(Number(($(&bits) >> $(format!("{n}n"))) & 0xffn)),
			};
			if total <= 32 {
				out.push(quote!($(&io).write_byte($byte);));
			}
		}
		if total > 32 {
			let last = total / 8 - 1;
			out.push(quote! {
				for (let i = $(last.to_string()); i >= 0; i--) {
					$io.write_byte(Number(($bits >> BigInt(i * 8)) & 0xffn));
				}
			});
		}
		Ok(Some(2))
	}

	pub(super) fn is_never_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, *pid)).is_never())
	}

	pub(super) fn op_diverges(&self, op: &Op) -> bool {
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

	pub(super) fn emit_stmt(&mut self, stmt: &Stmt) -> Result<Vec<js::Tokens>> {
		let mut out = Vec::new();
		let last = match stmt {
			Stmt::Let { var, name, ty, op } => {
				if self.mode != Mode::Decode
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(out);
				}
				if let Some(stmts) = self.emit_flat_let(*var, op)? {
					return Ok(stmts);
				}
				let (setup, val) = self.emit_op_value(op, Some(ty))?;
				self.take_before(&mut out);
				out.push(setup);
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
					|| self.is_map_type(&val.ty) && matches!(ty, IrType::List(_))
					|| matches!(val.ty, IrType::Int(_) | IrType::Float(_) | IrType::Tuple(_))
				{
					val.ty.clone()
				} else {
					ty.clone()
				};
				if let Op::CallDecode { ty, nominal, args, .. } = op
					&& let Some(EncodeCheck::CheckCount { arg } | EncodeCheck::AssertTag { arg }) =
						self.struct_ir(nominal.unwrap_or(*ty)).encode_check
					&& let Some((_, IrExpr::Var(by))) = args.iter().find(|(n, _)| *n == arg)
				{
					self.selected_by.insert(*var, *by);
				}
				let range = match ty {
					IrType::Int(declared) => {
						let inferred = self.op_range(op);
						Some(inferred.intersect(*declared).unwrap_or(inferred))
					}
					_ => None,
				};
				let ident = self.declare(name);
				self.bind(*var, ident.clone(), actual_ty);
				if let Some(range) = range {
					self.range_env.set_var(*var, range);
				}
				quote!(const $ident = $(val.tokens);)
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let (value, ty) = match ty {
					IrType::Int(r) => {
						let int = TsInt::from_range(*r);
						(self.emit_int_as(init, int)?, IrType::Int(int.range()))
					}
					_ => (self.emit_expr(init)?.tokens, ty.clone()),
				};
				self.take_before(&mut out);
				let ident = self.declare(name);
				let typed = match &ty {
					IrType::Int(_) | IrType::Float(_) | IrType::Bool => quote!(),
					ty => quote!(: $(self.ts_ty(ty))),
				};
				let keyword = match ty {
					IrType::List(_) => "const",
					_ => "let",
				};
				self.bind(*var, ident.clone(), ty);
				quote!($keyword $ident$typed = $value;)
			}
			Stmt::Assign { var, val } => {
				let info = (self.vars.get(var).cloned())
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				let ident = &info.ident;
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if v == var)
				{
					let item = self.emit_expr(item)?.tokens;
					self.take_before(&mut out);
					out.push(quote!($ident.push($item);));
					return Ok(out);
				}
				let value = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, TsInt::from_range(r))?,
					_ => self.emit_expr(val)?.tokens,
				};
				self.take_before(&mut out);
				let text = layout::text(&value);
				let own = format!("{ident} ");
				match text.strip_prefix(&own).and_then(|t| t.split_once(' ')) {
					Some((sym @ ("|" | "+" | "-" | "&" | "^" | "<<" | ">>" | ">>>" | "*"), rhs))
						if crate::generator::common::is_atomic_expr(rhs, false) =>
					{
						quote!($ident $sym= $rhs;)
					}
					_ => quote!($ident = $value;),
				}
			}
			Stmt::Do(op) => return self.emit_op_stmt(op),
			Stmt::Break(_) => quote!(break;),
			Stmt::Continue => quote!(continue;),
		};
		out.push(last);
		out.retain(|s| !s.is_empty());
		Ok(out)
	}

	pub(super) fn with_param_pattern<T>(
		&mut self,
		pat: &IrPattern,
		f: impl FnOnce(&mut Self) -> Result<T>,
	) -> Result<T> {
		let mut added = BTreeSet::new();
		collect_pattern_vars(pat, &mut added);
		let prev = self.param_vars.clone();
		self.param_vars.extend(added);
		let out = f(self)?;
		self.param_vars = prev;
		Ok(out)
	}

	/// True if reading the value made the guard hold.
	fn holds_by_reading(&self, cond: &IrExpr) -> bool {
		let IrExpr::Eq(got, expected) = cond else {
			return false;
		};
		let IrExpr::Var(got) = got.as_ref() else {
			return false;
		};
		let mut val = expected.as_ref();
		while let IrExpr::Coerce { val: inner, .. } | IrExpr::AsInt(inner) = val {
			val = inner;
		}
		let (IrExpr::Len(value) | IrExpr::VirtualCall { base: value, .. }) = val else {
			return false;
		};
		matches!(value.as_ref(), IrExpr::Var(v) if self.selected_by.get(v).is_some_and(|by| by == got))
	}

	/// Statements which branch, the value of each branch going to `tail`.
	pub(super) fn branches(
		&mut self,
		op: &Op,
		tail: &Tail,
		_ty: Option<&IrType>,
	) -> Result<Vec<js::Tokens>> {
		match op {
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				let mut out = Vec::new();
				if self.mode != Mode::Decode && expr_uses_param(cond, &self.param_vars) {
					if block_is_fail(else_blk) {
						return self.block(then_blk, tail);
					}
					if block_is_fail(then_blk) {
						return self.block(else_blk, tail);
					}
					return Ok(out);
				}
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					return self.block(then_blk, tail);
				}
				let c = self.emit_expr(cond)?.tokens;
				self.take_before(&mut out);
				let (types, reg) = (self.ctx.core.types, self.ctx.core.elab.reg);
				let saved = self.range_env.clone();
				let simple = |blk: &Block| {
					!self.block_diverges(blk)
						&& !matches!(tail_op(blk), Some(Op::If { .. } | Op::Match { .. }))
				};
				let value = matches!(tail, Tail::Return) && simple(then_blk) && simple(else_blk);
				let part = |em: &mut Self, blk: &Block| -> Result<_> {
					if !value {
						return Ok((em.block(blk, tail)?, None));
					}
					em.scoped(|em| {
						let mut stmts = em.stmts_of(blk, &Tail::Drop)?;
						let ret = em.emit_expr(&blk.ret)?.tokens;
						em.take_before(&mut stmts);
						Ok((stmts, Some(ret)))
					})
				};
				self.range_env.narrow(cond, types, reg);
				let (mut then, a) = part(self, then_blk)?;
				self.range_env = saved.clone();
				self.range_env.narrow_not(cond, types, reg);
				let (mut other, b) = part(self, else_blk)?;
				self.range_env = saved;
				if let (Some(a), Some(b)) = (a, b) {
					if then.is_empty() && other.is_empty() {
						let value = layout::ternary(c, a, b, layout::TS_TAB + 7, quote!(;));
						out.push(quote!(return $value));
						return Ok(out);
					}
					then.push(tail.of(a));
					other.push(tail.of(b));
				}
				let leaves = matches!(tail, Tail::Return) || self.block_diverges(then_blk);
				if other.is_empty() {
					out.push(quote!(if ($c) $(layout::block(then))));
				} else if leaves {
					out.push(quote!(if ($c) $(layout::block(then))));
					out.extend(other);
				} else if let [only] = other.as_slice()
					&& layout::text_starts(only, "if (")
				{
					out.push(quote!(if ($c) $(layout::block(then)) else $(only.clone())));
				} else {
					out.push(quote!(if ($c) $(layout::block(then)) else $(layout::block(other))));
				}
				Ok(out)
			}
			Op::Match { scrutinee, arms } => {
				if self.mode != Mode::Decode && expr_uses_param(scrutinee, &self.param_vars) {
					let live: Vec<_> = arms.iter().filter(|(_, b)| !block_is_fail(b)).collect();
					return match live.as_slice() {
						[(pat, blk)] => self.with_param_pattern(pat, |em| em.block(blk, tail)),
						_ => Ok(vec![]),
					};
				}
				if matches!(scrutinee, IrExpr::OptRecordField { .. }) {
					let (cond, some) = self.present_arm(scrutinee, arms)?;
					if let (Some(present), [Stmt::Do(Op::If {
						cond,
						then_blk,
						else_blk,
					})]) = (&cond, some.stmts.as_slice())
						&& else_blk.stmts.is_empty()
					{
						let cond = self.emit_expr(cond)?.tokens;
						let stmts = self.block(then_blk, tail)?;
						return Ok(vec![quote!(if ($present && $cond) $(layout::block(stmts)))]);
					}
					let stmts = self.block(some, tail)?;
					return Ok(match cond {
						Some(cond) => vec![quote!(if ($cond) $(layout::block(stmts)))],
						None => stmts,
					});
				}
				self.match_stmts(scrutinee, arms, tail)
			}
			Op::Fail(err) => {
				let mut out = Vec::new();
				let e = self.emit_error(err)?;
				self.take_before(&mut out);
				out.push(quote!(throw $e;));
				Ok(out)
			}
			op => bail!("{op:?} does not branch"),
		}
	}

	pub(super) fn emit_op_stmt(&mut self, op: &Op) -> Result<Vec<js::Tokens>> {
		let io = self.io_ident.clone();
		let io = &io;
		let mut out = Vec::new();
		let last = match op {
			Op::Eval(IrExpr::Const(IrConst::Unit)) | Op::NoteSkip(_) => return Ok(out),
			Op::If { .. } | Op::Match { .. } | Op::Fail(_) => {
				return self.branches(op, &Tail::Drop, None);
			}
			Op::WithContext { body, .. } => return self.block(body, &Tail::Drop),
			Op::Guard { cond, err } => {
				if self.mode == Mode::Encode && expr_uses_param(cond, &self.param_vars)
					|| self.holds_by_reading(cond)
				{
					return Ok(out);
				}
				let (types, reg) = (self.ctx.core.types, self.ctx.core.elab.reg);
				if self.holds(cond) == Some(true) {
					self.range_env.narrow(cond, types, reg);
					return Ok(out);
				}
				let e = self.emit_error(err)?;
				let cond_text = self.emit_negated_bool(cond)?;
				self.take_before(&mut out);
				self.range_env.narrow(cond, types, reg);
				quote!(if ($cond_text) $(layout::block(vec![quote!(throw $e;)])))
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				index,
				body,
			} => {
				let indexed = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let mapped = self.is_map_expr(list)?;
				let recv = self.emit_expr(list)?.tokens;
				self.take_before(&mut out);
				let numbers = self.numbers(body).filter(|_| !mapped);
				if numbers.is_some_and(|n| n.scalar == Scalar::U8) && self.is_typed_list(list) {
					out.push(quote!($io.write($recv);));
					return Ok(out);
				}
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let (head, stmts) = self.scoped(|em| {
					if mapped {
						let head = em.bind_entry(*item, item_ty);
						let stmts = match map_write(body) {
							Some((key, value)) => {
								let value = Block {
									stmts: value.to_vec(),
									ret: body.ret.clone(),
								};
								let key = em.block(key, &Tail::Drop)?;
								[key, em.block(&value, &Tail::Drop)?].concat()
							}
							None => em.block(body, &Tail::Drop)?,
						};
						return Ok((head, stmts));
					}
					let i = indexed.then(|| {
						let i = em.declare("i");
						em.bind(*index, i.clone(), IrType::Int(IntRange::U32));
						em.range_env.set_var(*index, IntRange::U32);
						i
					});
					let ident = em.declare(item_name);
					em.bind(*item, ident.clone(), item_ty.clone());
					let head = match i {
						Some(i) => quote!([$i, $ident]),
						None => quote!($ident),
					};
					Ok((head, em.block(body, &Tail::Drop)?))
				})?;
				self.range_env = saved_env;
				let items = match indexed && !mapped {
					true => quote!($(js_atom(recv)).entries()),
					false => recv,
				};
				quote!(for (const $head of $items) $(layout::block(stmts)))
			}
			Op::Repeat { count, index, body } => {
				let range = self.expr_range(count);
				let count = self.emit_js_number(count)?;
				self.take_before(&mut out);
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let (ident, stmts) = self.scoped(|em| {
					let ident = em.declare("i");
					let range = IntRange::new(0, range.max.saturating_sub(1).max(0));
					em.bind(*index, ident.clone(), IrType::Int(range));
					em.range_env.set_var(*index, range);
					Ok((ident, em.block(body, &Tail::Drop)?))
				})?;
				self.range_env = saved_env;
				let ident = &ident;
				quote!(for (let $ident = 0; $ident < $count; $ident++) $(layout::block(stmts)))
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let c = self.emit_expr(cond)?.tokens;
				(self.range_env).narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body = self.block(body, &Tail::Drop)?;
				self.range_env = saved_env;
				quote!(while ($c) $(layout::block(body)))
			}
			Op::Loop { body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let last = match until_empty(body) {
					Some(rest) => {
						let stmts = self.emit_stream(rest, &body.ret)?;
						quote!(while ($io.remaining() > 0) $(layout::block(stmts)))
					}
					None => {
						let stmts = self.block(body, &Tail::Drop)?;
						quote!(for (;;) $(layout::block(stmts)))
					}
				};
				self.range_env = saved_env;
				last
			}
			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => return self.emit_call_encode(*ty, codec, val, args),
			Op::WriteBytes(IrExpr::ZeroBytes(n)) => {
				let n = self.emit_js_number(n)?;
				self.take_before(&mut out);
				let i = &self.scoped(|em| Ok(em.declare("i")))?;
				quote!(for (let $i = 0; $i < $n; $i++) $(layout::block(vec![quote!($io.write_byte(0);)])))
			}
			Op::WriteBytes(e)
				if let Some(marked) = marked(e)
					&& self.marked.contains(&marked.bytes) =>
			{
				let cond = self.emit_expr(marked.cond)?.tokens;
				let bytes = &self.emit_expr(&IrExpr::Var(marked.bytes))?.tokens;
				self.take_before(&mut out);
				let bits = format!("{:#x}", marked.bits);
				quote! {
					if ($cond) {
						$bytes[0] |= $bits;
					}
					$io.write($bytes);
				}
			}
			Op::WriteBytes(e) => {
				if let Some([byte]) = self.constant_bytes(e).as_deref() {
					return Ok(vec![quote!($io.write_byte($(byte.to_string()));)]);
				}
				let v = self.emit_expr(e)?.tokens;
				self.take_before(&mut out);
				quote!($io.write($v);)
			}
			Op::WriteFixed {
				scalar,
				endian,
				val,
			} => {
				let le = match endian {
					Endian::Be => "false",
					Endian::Le => "true",
				};
				let v = match scalar {
					Scalar::F32 | Scalar::F64 => {
						let v = self.emit_expr(val)?;
						match v.ty {
							IrType::Float(FloatTy::F32 | FloatTy::F64) => v.tokens,
							_ => quote!(Number($(v.tokens))),
						}
					}
					Scalar::U64 | Scalar::I64 => self.emit_int_as(val, TsInt::BigInt)?,
					Scalar::Bool => {
						let v = self.emit_expr(val)?.tokens;
						quote!($(js_atom(v)) ? 1 : 0)
					}
					_ => self.emit_js_number(val)?,
				};
				self.take_before(&mut out);
				let setter = match scalar {
					Scalar::Bool | Scalar::U8 | Scalar::I8 => {
						out.push(quote!($io.write_byte($v);));
						return Ok(out);
					}
					Scalar::U16 => "setUint16",
					Scalar::I16 => "setInt16",
					Scalar::U32 => "setUint32",
					Scalar::I32 => "setInt32",
					Scalar::U64 => "setBigUint64",
					Scalar::I64 => "setBigInt64",
					Scalar::F32 => "setFloat32",
					Scalar::F64 => "setFloat64",
					other => bail!("{other:?} has no fixed width"),
				};
				let size = crate::codec::scalar_byte_width(*scalar)?.to_string();
				let view = &self.declare("view");
				out.push(quote!(const $view = new DataView(new ArrayBuffer($size));));
				out.push(quote!($view.$setter(0, $v, $le);));
				quote!($io.write(new Uint8Array($view.buffer));)
			}
			Op::WriteBits { val, count } => {
				let width = self.expr_range(count).max;
				let n = self.emit_js_number(count)?;
				let small = self.expr_range(val).fits(IntRange::I32)
					|| self.expr_range(val).fits(IntRange::U32);
				let last = if width <= 32 && small {
					let v = self.emit_js_number(val)?;
					quote!($io.write($v, $n);)
				} else {
					let r = self.expr_range(val);
					let v = self.emit_int_as(val, TsInt::BigInt)?;
					match r.fits(IntRange::U64) {
						true => quote!($io.write_u64($v, $n);),
						false => quote!($io.write_u64(BigInt.asUintN(64, $v), $n);),
					}
				};
				self.take_before(&mut out);
				last
			}
			Op::WriteZeroBits(count) => {
				let n = self.emit_js_number(count)?;
				let bits = self.ctx.core.runtime("bits");
				quote!($bits.csn1.write_zeros($io, $n);)
			}
			Op::SkipBits(count) => {
				let n = self.emit_js_number(count)?;
				quote!($io.skip($n);)
			}
			Op::ReadRestBits => {
				let bits = self.ctx.core.runtime("bits");
				quote!($bits.csn1.skip_padding($io);)
			}
			Op::ReadBytes(n) => {
				let n = self.emit_js_number(n)?;
				quote!($io.read_bytes($n);)
			}
			Op::MapErr {
				body,
				match_runtime: "NoArmMatched",
				new_err,
			} if matches!(
				crate::codec::shape::tail_op(body),
				Some(Op::ChooseBitPattern(p)) if p.len() == 1
			) =>
			{
				let Some(Op::ChooseBitPattern(patterns)) = crate::codec::shape::tail_op(body) else {
					unreachable!("the guard matched it");
				};
				let pat = &patterns[0];
				let accept = if pat.lh { "accept_lh" } else { "accept" };
				let bits = self.ctx.core.runtime("bits");
				let err = self.emit_error(new_err)?;
				let lit = ts_bit_pattern_literal(pat);
				quote! {
					if (!$bits.csn1.$accept($io, $lit)) {
						throw $err;
					}
				}
			}
			Op::WriteBitPattern(pat) => {
				let writer = if pat.lh { "write_lh" } else { "write_bits" };
				let bits = self.ctx.core.runtime("bits");
				quote!($bits.csn1.$writer($io, $(ts_bit_pattern_literal(pat)));)
			}
			Op::WriteCsn1Padding { extra_bits } => {
				let bits = self.ctx.core.runtime("bits");
				match extra_bits {
					None => quote!($bits.csn1.write_padding($io);),
					Some(extra) => {
						let n = self.emit_js_number(extra)?;
						quote!($bits.csn1.write_padding_to($io, $io.length + $n);)
					}
				}
			}
			Op::SubInput { len, body } => {
				let n = self.emit_js_number(len)?;
				self.take_before(&mut out);
				return self.emit_sub_stmts(quote!($io.take($n)), body, out);
			}
			op => {
				let (setup, val) = self.emit_op_value(op, None)?;
				self.take_before(&mut out);
				out.push(setup);
				match layout::text(&val.tokens).contains('(') {
					true => quote!($(val.tokens);),
					false => quote!(),
				}
			}
		};
		out.push(last);
		out.retain(|s| !s.is_empty());
		Ok(out)
	}

	pub(super) fn emit_sub_stmts(
		&mut self,
		input: js::Tokens,
		body: &Block,
		mut out: Vec<js::Tokens>,
	) -> Result<Vec<js::Tokens>> {
		let sub = self.declare("sub");
		out.push(quote!(const $(&sub) = $input;));
		let prev = std::mem::replace(&mut self.io_ident, sub);
		out.extend(self.block(body, &Tail::Drop)?);
		self.io_ident = prev;
		Ok(out)
	}

	pub(super) fn is_map_expr(&mut self, list: &IrExpr) -> Result<bool> {
		let ty = match list {
			IrExpr::AsList(e) => return self.is_map_expr(e),
			IrExpr::SelfVal => IrType::Pds(self.ctx.core.id),
			_ => return Ok(false),
		};
		Ok(self.is_map_type(&ty))
	}

	/// True if the list is a typed array of the type being written.
	pub(super) fn is_typed_list(&self, list: &IrExpr) -> bool {
		match list {
			IrExpr::AsList(e) => self.is_typed_list(e),
			IrExpr::SelfVal => {
				let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
				let sir = self.struct_ir(own);
				(sir.ty.as_list())
					.or_else(|| sir.ty.as_fixed_array().map(|(e, ..)| e))
					.and_then(|e| crate::specializer::ts::typed_array(self.ctx.core.names, e))
					.is_some()
			}
			_ => false,
		}
	}

	pub(super) fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<Vec<js::Tokens>> {
		let io = self.io_ident.clone();
		if self.keys == Some(ty)
			&& let IrExpr::Coerce { val: number, .. } = val
			&& let IrExpr::Number { val: key, .. } = number.as_ref()
			&& let Some(key) = const_int_of(key)
		{
			let protobuf = self.ctx.core.runtime("protobuf");
			let (number, wire) = ((key >> 3).to_string(), (key & 7).to_string());
			return Ok(vec![quote!($protobuf.writeKey($io, $number, $wire);)]);
		}
		let mut out = Vec::new();
		let Some((ty, value)) = self.call_value(ty, val)? else {
			return Ok(out);
		};
		self.take_before(&mut out);
		if let Some(check) = self.struct_ir(ty).encode_check {
			let (EncodeCheck::CheckCount { arg } | EncodeCheck::AssertTag { arg }) = &check;
			if let Some((_, e)) = args.iter().find(|(n, _)| n == arg)
				&& !expr_uses_param(e, &self.param_vars)
				&& !crate::codec::shape::measures(e, val)
			{
				let expected = (self.ctx.core.types[ty].params.iter())
					.find(|(n, _)| n == arg)
					.map(|(_, t)| *t)
					.unwrap_or_default();
				let arg = self.emit_arg(e, expected)?;
				self.take_before(&mut out);
				let f = match check {
					EncodeCheck::CheckCount { .. } => "check_count",
					EncodeCheck::AssertTag { .. } => "assert_tag",
				};
				let call = layout::call(self.ctx.core.names.item(ty, f), vec![value.clone(), arg]);
				out.push(quote!($call;));
			}
		}
		let ser = match codec == self.ctx.codec() {
			true => self.ctx.core.names.serialize(ty),
			false => self.ctx.core.names.codec_fn(ty, "serialize", Some(codec)),
		};
		let call = layout::call(ser, vec![value, quote!($io)]);
		out.push(quote!($call;));
		Ok(out)
	}

}

fn only_measures(var: VarId, stmt: &Stmt) -> bool {
	use crate::codec::{IrVisitor, walk_expr};
	struct Bare(VarId, bool);
	impl IrVisitor for Bare {
		fn visit_expr(&mut self, e: &IrExpr) {
			match e {
				IrExpr::Len(inner) if matches!(inner.as_ref(), IrExpr::Var(v) if *v == self.0) => {}
				IrExpr::Var(v) if *v == self.0 => self.1 = true,
				_ => walk_expr(self, e),
			}
		}
	}
	let mut bare = Bare(var, false);
	bare.visit_stmt(stmt);
	!bare.1
}
