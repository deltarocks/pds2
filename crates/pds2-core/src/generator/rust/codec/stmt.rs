use std::collections::BTreeSet;

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::shape::{
	Called, Crossing, ZeroTest, Implicit, decode_crossing, encode_crossing, fixed_scalar, implicit,
	leading_exprs, map_write, only_encodes, packed_widths, reads_on_path, taken_apart, tail_op,
	brief, constant_size, is_message, noted, marked, nests, unsigned_varint, until_empty,
};
use crate::codec::{
	Block, CmpOp, CodecIr, ConstructKind, Endian, FloatTy, IntRange, IrConst, IrExpr, IrPattern, IrType, Op, Stmt, VarId,
	block_is_fail, collect_pattern_vars, const_int_of, expr_uses_param, match_len_encode_stmt,
	var_used_in_stmts_or_expr,
};
use crate::generator::common::resolve_alias;
use crate::generator::layout;
use crate::generator::rust::ahead;
use crate::hir::TypeId;
use crate::specializer::{CodecCx, EncodeCheck, Scalar, Wire};
use crate::struct_ir::{SparseField, SumRepr, Type as StructType};

use super::size::with_lets;
use super::{
	Mode, RustEmitter, RustInt, Val, packed_int, tokens_mention_ident, rust_atom, rust_bit_pattern_literal,
};

/// Statements where one is expected.
fn flat(stmts: Vec<rust::Tokens>) -> rust::Tokens {
	let stmts: Vec<_> = stmts.into_iter().filter(|s| !s.is_empty()).collect();
	quote!($(for s in stmts join($['\r']) => $s))
}

impl<'a> RustEmitter<'_, 'a> {
	pub(super) fn serialize(mut self, ir: &CodecIr) -> Result<rust::Tokens> {
		self.find_keys(&ir.decode);
		if let Some((crossing, val)) = encode_crossing(&ir.encode)
			&& let Some(call) = self.encode_across(&crossing, val)?
		{
			return Ok(call);
		}
		self.reserving = !self.framed
			&& !self.ctx.wire.bit_sized()
			&& matches!(ir.encode.stmts.as_slice(), [Stmt::Do(Op::Match { scrutinee: IrExpr::SelfVal, .. })])
			&& self.composite();
		let reserve = match self.reserving {
			true => quote!(),
			false => self.reserve(&ir.encode),
		};
		let body = self.emit_block_stmts(&ir.encode)?;
		if self.block_diverges(&ir.encode) {
			return Ok(body);
		}
		Ok(flat(vec![reserve, body, quote!(Ok(()))]))
	}

	pub(super) fn size_of(mut self, ir: &CodecIr) -> Result<rust::Tokens> {
		if let Some(n) = constant_size(&self.rt, self.ctx.core.id, self.ctx.codec()) {
			return Ok(quote!($(n.to_string())));
		}
		self.find_keys(&ir.decode);
		if let Some((crossing, val)) = encode_crossing(&ir.encode) {
			let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = &crossing;
			if inner.args.is_empty()
				&& let Some((ty, value)) = self.call_value(inner.ty, val)?
			{
				let size = self.ctx.core.names.codec_fn(ty, "size_of", Some(inner.codec));
				return Ok(match crossing {
					Crossing::BitsInBytes { octets: Some(n), .. } => quote!($(n.to_string())),
					Crossing::BitsInBytes { octets: None, .. } => quote!($size($value).div_ceil(8)),
					Crossing::BytesInBits { .. } => quote!($size($value) * 8),
				});
			}
		}
		if let Some(size) = self.size_by_parts(&ir.encode)? {
			return Ok(size);
		}
		let (mut lets, value) = self.size_of_block(&ir.encode)?;
		lets.push(value);
		Ok(flat(lets))
	}

	pub(super) fn deserialize(mut self, ir: &CodecIr) -> Result<rust::Tokens> {
		if let Some(crossing) = decode_crossing(&ir.decode)
			&& let Some(call) = self.decode_across(&crossing)?
		{
			return Ok(call);
		}
		let expect = self.expect_all(&ir.decode);
		if self.block_diverges(&ir.decode) {
			return self.emit_block_stmts(&ir.decode);
		}
		let (stmts, ret) = self.emit_block_parts(&ir.decode)?;
		if let Some(direct) = self.direct.take() {
			return Ok(flat(vec![expect, stmts, direct]));
		}
		let ret = self.as_owned(ret)?;
		Ok(flat(vec![expect, stmts, quote!(Ok($ret))]))
	}

	fn composite(&self) -> bool {
		matches!(
			self.struct_ir(self.ctx.core.id).ty,
			StructType::Product(_)
				| StructType::Sum {
					repr: SumRepr::Tagged | SumRepr::UntaggedTs,
					..
				}
		)
	}

	/// Fails before reading anything when less is left than the value takes at least.
	fn expect_all(&self, blk: &Block) -> rust::Tokens {
		if self.framed || self.fixed || self.all_fixed(blk) {
			return quote!();
		}
		let reads = |s: &Stmt| matches!(s, Stmt::Let { op, .. } | Stmt::Do(op) if !matches!(op, Op::Eval(_) | Op::Guard { .. } | Op::DecodeFrom { .. }));
		if self.ctx.wire.bit_sized()
			|| !self.composite()
			|| blk.stmts.iter().filter(|s| reads(s)).count() < 2
		{
			return quote!();
		}
		match ahead::least_of(self.ctx, self.ctx.core.id) {
			0 => quote!(),
			n => quote!(input.expect($(n.to_string()))?;),
		}
	}

	fn reserve(&self, blk: &Block) -> rust::Tokens {
		if self.framed || self.fixed || self.all_fixed(blk) {
			return quote!();
		}
		if self.ctx.wire.bit_sized() {
			return quote!();
		}
		if let [Stmt::Let { op: Op::CaptureEncode { wire: Wire::Bits, .. }, .. }, _] = blk.stmts.as_slice() {
			return quote!();
		}
		if self.composite() {
			return ahead::reserve(self.ctx);
		}
		let id = self.ctx.core.id;
		let ty = self.struct_ir(id).ty;
		let counted = ty.as_scalar() == Some(Scalar::String)
			|| matches!(ty, StructType::Seq { .. } | StructType::Map { .. });
		let written_at_once = match blk.stmts.as_slice() {
			[Stmt::Do(Op::ForEach { body, .. })] => self.numbers(body).is_some(),
			[Stmt::Do(Op::WriteBytes(_))] => true,
			[Stmt::Do(Op::Guard { .. }), Stmt::Do(Op::ForEach { body, .. })] => {
				self.numbers(body).is_some()
			}
			[Stmt::Do(Op::Guard { .. }), Stmt::Do(Op::WriteBytes(_))] => true,
			_ => false,
		};
		if !counted || written_at_once {
			return quote!();
		}
		let size = ahead::estimate(self.ctx, id, quote!(value), quote!(value));
		match (size.least, size.more.is_empty()) {
			(0 | 1, true) => quote!(),
			_ => quote!(output.reserve($(size.tokens()));),
		}
	}

	/// The items `body` writes, when they are numbers of a fixed width.
	pub(super) fn numbers(&self, body: &Block) -> Option<crate::codec::shape::FixedScalar> {
		let (called, val) = only_encodes(body)?;
		let IrExpr::Coerce { val, ty } = val else {
			return None;
		};
		if !matches!(val.as_ref(), IrExpr::Var(_)) || self.ctx.core.types.nominal(*ty).is_some() {
			return None;
		}
		if self.target != Wire::Bytes {
			return None;
		}
		fixed_scalar(&self.rt, called.ty, called.codec)
	}

	fn encode_across(
		&mut self,
		crossing: &Crossing<'_>,
		val: &IrExpr,
	) -> Result<Option<rust::Tokens>> {
		let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = crossing;
		let name = match crossing {
			Crossing::BitsInBytes { octets: Some(_), .. } => "bits_serialize_to",
			Crossing::BitsInBytes { octets: None, .. } => "bits_serialize",
			Crossing::BytesInBits { .. } => "octets_serialize",
		};
		let Some((ty, value)) = self.call_value(inner.ty, val)? else {
			return Ok(None);
		};
		if self.fixed || self.fixable(self.ctx.core.id, self.ctx.codec()) {
			return self.encode_across_fixed(crossing, ty, value).map(Some);
		}
		let ser = self.ctx.core.names.codec_fn(ty, self.guarded(ty, "serialize"), Some(inner.codec));
		let mut args = vec![value, quote!(output)];
		if let Crossing::BitsInBytes {
			octets: Some(n), ..
		} = crossing
		{
			args.push(quote!($(n.to_string())));
		}
		args.push(quote!(|v, o| $ser(v, o)));
		let across = rust::import("crate::pds::bits::cross", name);
		Ok(Some(layout::call_at(quote!($across), args, layout::TAB)))
	}

	fn decode_across(&mut self, crossing: &Crossing<'_>) -> Result<Option<rust::Tokens>> {
		let (Crossing::BitsInBytes { inner, .. } | Crossing::BytesInBits { inner }) = crossing;
		let name = match crossing {
			Crossing::BitsInBytes { octets: Some(_), .. } => "bits_deserialize_to",
			Crossing::BitsInBytes { octets: None, .. } => "bits_deserialize",
			Crossing::BytesInBits { .. } => "octets_deserialize",
		};
		if self.fixed || self.fixable(self.ctx.core.id, self.ctx.codec()) {
			return self.decode_across_fixed(crossing).map(Some);
		}
		let read = self.decode_call(inner, quote!(i))?;
		let mut args = vec![quote!(input)];
		if let Crossing::BitsInBytes {
			octets: Some(n), ..
		} = crossing
		{
			args.push(quote!($(n.to_string())));
		}
		args.push(quote!(|i| $read));
		let across = rust::import("crate::pds::bits::cross", name);
		Ok(Some(layout::call_at(quote!($across), args, layout::TAB)))
	}

	pub(super) fn guarded(&self, ty: TypeId, name: &'static str) -> &'static str {
		match (self.ctx.core.names.guarded(ty), name) {
			(true, "serialize") => "serialize_guarded",
			(true, "deserialize") => "deserialize_guarded",
			(_, name) => name,
		}
	}

	/// The call reading a value, without its `?`.
	pub(super) fn decode_call(&mut self, called: &Called<'_>, io: rust::Tokens) -> Result<rust::Tokens> {
		if self.fixed {
			let read = self.read_fixed(called, false)?;
			return Ok(match layout::text(&read).strip_suffix('?') {
				Some(call) => quote!($call),
				None => quote!(Ok($read)),
			});
		}
		let ty = called.nominal.unwrap_or(called.ty);
		let names = self.ctx.core.names;
		let callee = if called.codec == self.ctx.codec() {
			names.deserialize(ty)
		} else {
			names.codec_fn(ty, self.guarded(ty, "deserialize"), Some(called.codec))
		};
		let mut args = vec![io];
		if let Some(passed) = self.passed_args(ty, called.args)? {
			args.push(passed);
		}
		Ok(layout::call(callee, args))
	}

	pub(super) fn passed_args(
		&mut self,
		ty: TypeId,
		args: &[(Ident, IrExpr)],
	) -> Result<Option<rust::Tokens>> {
		let params = &self.ctx.core.types[ty].params;
		if params.is_empty() {
			return Ok(None);
		}
		let head = self.ctx.core.names.item(ty, "Args");
		let mut fields = Vec::with_capacity(params.len());
		for (name, param) in params {
			let (_, e) = (args.iter())
				.find(|(n, _)| n == name)
				.ok_or_else(|| anyhow!("missing arg {name:?} for decode call"))?;
			let value = self.emit_arg(e, *param)?;
			fields.push(layout::field(&self.ctx.core.names.arg(ty, name.as_str()), value));
		}
		Ok(Some(layout::record_within(head, fields, 44)))
	}

	/// A reference to an argument of type `param`.
	fn emit_arg(&mut self, e: &IrExpr, param: TypeId) -> Result<rust::Tokens> {
		if !param.is_valid() {
			let n = self.emit_usize_len(e, true)?;
			return Ok(quote!(&$(rust_atom(n))));
		}
		if let Some(n) = const_int_of(e)
			&& self.ctx.core.types.nominal(param).is_none()
		{
			return Ok(quote!(&$(n.to_string())));
		}
		let v = self.emit_expr(e)?;
		let v = self.coerce_rust_val(v, param)?;
		Ok(self.as_ref(v))
	}

	pub(super) fn emit_bool(&mut self, e: &IrExpr) -> Result<rust::Tokens> {
		let v = self.emit_expr(e)?;
		self.as_owned(v)
	}

	/// The type and the reference a call writing `val` takes.
	pub(super) fn call_value(
		&mut self,
		ty: TypeId,
		val: &IrExpr,
	) -> Result<Option<(TypeId, rust::Tokens)>> {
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
		let number = match val {
			IrExpr::Number { val, .. } => val.as_ref(),
			other => other,
		};
		if let Some(n) = const_int_of(number)
			&& self.ctx.core.types.nominal(ty).is_none()
			&& self.is_number(ty)
		{
			return Ok(Some((ty, quote!(&$(n.to_string())))));
		}
		let v = self.emit_expr(val)?;
		let v = self.coerce_rust_val(v, ty)?;
		Ok(Some((ty, self.as_ref(v))))
	}

	pub(super) fn is_number(&self, ty: TypeId) -> bool {
		let ty = self.unwrap_transparent(ty);
		(self.struct_ir(ty).ty.as_scalar()).is_some_and(|s| s.is_number() && !s.is_float())
	}

	pub(super) fn not_zero(&mut self, part: &Implicit<'_>) -> Result<rust::Tokens> {
		let val = match part.val {
			IrExpr::Coerce { val, .. } => val.as_ref(),
			val => val,
		};
		let (recv, _) = self.emit_recv(val)?;
		let nominal = self.ctx.core.types.nominal(part.ty).is_some();
		let scalar = (self.struct_ir(self.unwrap_transparent(part.ty)).ty.as_scalar())
			.filter(|_| !nominal);
		let place = match self.emit_expr(val)? {
			v if v.is_ref && scalar.is_some() => {
				let t = rust_atom(v.tokens);
				quote!(*$t)
			}
			v => v.tokens,
		};
		Ok(match (part.test, scalar) {
			(ZeroTest::Empty, _) => quote!(!$recv.is_empty()),
			(_, Some(Scalar::Bool)) => place,
			(_, Some(Scalar::F32 | Scalar::F64)) => quote!($recv.to_bits() != 0),
			(_, Some(s)) if s.is_number() => quote!($place != 0),
			_ => {
				let ty = self.ctx.core.names.ty(part.ty);
				quote!($recv != $ty::default())
			}
		})
	}

	/// Of a match on what may be absent, the head it is entered by and what it does then.
	pub(super) fn present_arm<'i>(
		&mut self,
		scrutinee: &IrExpr,
		arms: &'i [(IrPattern, Block)],
	) -> Result<Option<(Option<rust::Tokens>, &'i Block)>> {
		let [(pat, some), (IrPattern::None | IrPattern::Wildcard, none)] = arms else {
			return Ok(None);
		};
		let (var, ty) = match pat {
			IrPattern::Some(p) => match p.as_ref() {
				IrPattern::Bind(var, ty) => (*var, ty),
				_ => return Ok(None),
			},
			_ => return Ok(None),
		};
		let IrExpr::OptRecordField { base, field } = scrutinee else {
			return Ok(None);
		};
		if !none.stmts.iter().all(|s| matches!(s, Stmt::Do(Op::Fail(_)))) {
			return Ok(None);
		}
		let base = self.emit_expr(base)?;
		let IrType::Pds(owner) = base.ty else {
			bail!("absent fields of {:?}", base.ty);
		};
		let owner = self.unwrap_transparent(owner);
		let names = self.ctx.core.names;
		let sir = self.struct_ir(owner);
		let shape = (sir.ty.find_sparse_field(field))
			.ok_or_else(|| anyhow!("{field:?} is no field of {:?}", self.ctx.core.types[owner].name))?;
		let recv = super::rust_recv(base.tokens);
		let boxed = names.boxed(owner, field);
		if let SparseField::Direct { .. } | SparseField::Repeated { .. } = shape {
			let place = quote!($recv.$(names.field(owner, field.as_str())));
			self.places.insert(var, (place, ty.clone(), boxed));
			return Ok(Some((None, some)));
		}
		if !none.stmts.is_empty() {
			return Ok(None);
		}
		let ident = self.bind_ref(var, "v", ty);
		let head = match shape {
			SparseField::Oneof { group, .. } => {
				let group_ty = names.member_type(owner, group.as_str());
				let group_ty = match owner == self.ctx.core.id {
					true => quote!($group_ty),
					false => names.item(owner, &group_ty),
				};
				let variant = names.variant(owner, field.as_str());
				let group = names.field(owner, group.as_str());
				quote!(if let Some($group_ty::$variant($ident)) = &$recv.$group)
			}
			_ => quote!(if let Some($ident) = &$recv.$(names.field(owner, field.as_str()))),
		};
		Ok(Some((Some(head), some)))
	}

	pub(super) fn emit_block_stmts(&mut self, blk: &Block) -> Result<rust::Tokens> {
		self.scoped(|em| em.stmts_of(blk))
	}

	/// The head of a test for a field without a name nothing reads.
	pub(super) fn prune_head(
		&self,
		head: rust::Tokens,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		body: &rust::Tokens,
	) -> rust::Tokens {
		let ident = match arms.first() {
			Some((IrPattern::Some(p), _)) => match p.as_ref() {
				IrPattern::Bind(var, _) => self.vars.get(var).map(|v| v.ident.clone()),
				_ => None,
			},
			_ => None,
		};
		let IrExpr::OptRecordField { .. } = scrutinee else {
			return head;
		};
		match ident {
			Some(ident) if !tokens_mention_ident(body, &ident) => {
				quote!($(layout::text(&head).replace(&format!("({ident})"), "(_)")))
			}
			_ => head,
		}
	}

	pub(super) fn stmts_of(&mut self, blk: &Block) -> Result<rust::Tokens> {
		let mut out = Vec::new();
		let mut declared: Vec<VarId> = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
			let stmt = &blk.stmts[i];
			let rest = &blk.stmts[i + 1..];
			for var in &declared {
				if !var_used_in_stmts_or_expr(*var, rest, &blk.ret) && reads_on_path(*var, stmt) == 1 {
					self.movable.insert(*var);
				}
			}
			if let Some(taken) = self.emit_idiom(blk, i, &mut out)? {
				for stmt in &blk.stmts[i..i + taken] {
					if let Stmt::Let { var, .. } | Stmt::LetMut { var, .. } = stmt {
						declared.push(*var);
					}
				}
				i += taken;
				continue;
			}
			if let Stmt::Let { var, ty, op, .. } = stmt {
				if self.is_never_type(ty) {
					let val = self.emit_op(op, Some(ty))?;
					let owned = self.as_owned(val)?;
					out.push(quote!(match $owned {}));
					break;
				}
				if self.op_diverges(op) {
					out.push(self.emit_stmt(&Stmt::Do(op.clone()))?);
					break;
				}
				declared.push(*var);
				if self.reads_next(*var, op, rest, &blk.ret) {
					if matches!(op, Op::Remaining) {
						let io = self.io_ident.as_str();
						self.inlined_usizes.insert(*var, quote!($io.remaining()));
					} else {
						let val = self.emit_op(op, Some(ty))?;
						self.inlined.insert(*var, val);
					}
					i += 1;
					continue;
				}
			}
			if let Stmt::LetMut { var, .. } = stmt {
				declared.push(*var);
			}
			if let Stmt::Let {
				var,
				op: Op::Extern { op, .. },
				..
			} = stmt
				&& let Some((on, patterns)) = op.rust_arms(&self.io_ident)
			{
				let second = |e: &IrExpr| {
					matches!(e, IrExpr::TupleGet { tuple, index: 1 }
						if matches!(tuple.as_ref(), IrExpr::Var(v) if v == var))
				};
				let read = rest.iter().any(|s| {
					crate::codec::shape::stmt_mentions(s, second)
				});
				let on = match read {
					true => {
						let ident = self.declare("tag");
						out.push(quote!(let $(&ident) = $on;));
						quote!($ident)
					}
					false => on,
				};
				let val = Val {
					tokens: on,
					ty: IrType::INT,
					is_ref: false,
				};
				self.tuples.insert(*var, vec![val.clone(), val]);
				self.alternatives.insert(*var, patterns);
				i += 1;
				continue;
			}
			out.push(self.emit_stmt(stmt)?);
			i += 1;
		}
		for var in &declared {
			let last = Stmt::Do(Op::Eval(blk.ret.clone()));
			if reads_on_path(*var, &last) == 1 || taken_apart(*var, &[], &blk.ret) {
				self.movable.insert(*var);
			}
		}
		Ok(flat(out))
	}

	/// True if all that reads `var` is what is evaluated first after `op`.
	fn reads_next(&self, var: VarId, op: &Op, rest: &[Stmt], ret: &IrExpr) -> bool {
		let branches = matches!(op, Op::If { .. } | Op::Match { .. });
		if !branches
			&& (!matches!(
			op,
			Op::CallDecode { .. }
				| Op::ReadBytes(_)
				| Op::ReadRestBytes
				| Op::ReadBits(_)
				| Op::ReadFixed { .. }
				| Op::Utf8Decode(_)
				| Op::ChooseBitPattern(_)
				| Op::Remaining
				| Op::Extern { .. }
		) || matches!(op, Op::Extern { op, .. } if op.rust_arms(&self.io_ident).is_some()))
		{
			return false;
		}
		if branches
			&& matches!(ret, IrExpr::Construct { kind: ConstructKind::SparseRecord(_), .. })
		{
			return false;
		}
		let once = |e: &IrExpr| reads_on_path(var, &Stmt::Do(Op::Eval(e.clone()))) == 1;
		match rest {
			[] => {
				let one_of_many = matches!(op, Op::CallDecode { .. })
					&& matches!(ret, IrExpr::Construct {
						kind: ConstructKind::Record(fields),
						..
					} if fields.len() > 1)
					|| matches!(op, Op::CallDecode { .. })
						&& matches!(ret, IrExpr::Construct {
							kind: ConstructKind::SparseRecord(fields),
							..
						} if fields.len() > 1);
				!self.opened && !one_of_many && once(ret)
			}
			_ if branches => false,
			[next, more @ ..] => {
				let total = reads_on_path(var, next);
				let reads_too = matches!(
					next,
					Stmt::Let { op, .. } | Stmt::Do(op)
						if matches!(op, Op::ReadBytes(_) | Op::SubInput { .. } | Op::Repeat { .. })
				);
				total == 1 && !reads_too
					&& !var_used_in_stmts_or_expr(var, more, ret)
					&& leading_exprs(next).into_iter().any(once)
			}
		}
	}

	/// Several statements which have a shorter form together; returns how many.
	fn emit_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		if self.mode != Mode::Size {
			if let Some(taken) = self.emit_fixed_run(blk, i, out)? {
				return Ok(Some(taken));
			}
			if let Some(taken) = self.emit_short(blk, i, out)? {
				return Ok(Some(taken));
			}
		}
		match self.mode {
			Mode::Decode => self.decode_idiom(blk, i, out),
			_ => self.encode_idiom(blk, i, out),
		}
	}

	/// Makes room for a repeated field of strings or bytes, unless it was made for the message.
	fn reserve_all(&mut self, list: &IrExpr, item: VarId, body: &Block) -> Result<Option<rust::Tokens>> {
		if self.mode != Mode::Encode || self.keys.is_none() || self.nests || self.is_map_expr(list)? {
			return Ok(None);
		}
		let key = body.stmts.iter().find_map(|stmt| match stmt {
			Stmt::Do(Op::CallEncode { ty, codec, val: IrExpr::Coerce { val, .. }, .. }) => match val.as_ref() {
				IrExpr::Number { val, .. } => self.varint_size(*ty, codec, const_int_of(val)?),
				_ => None,
			},
			_ => None,
		});
		let framed = body.stmts.iter().find_map(|stmt| match stmt {
			Stmt::Let { op: Op::CaptureEncode { wire: Wire::Bytes, body }, .. } => only_encodes(body),
			_ => None,
		});
		let (Some(key), Some((called, val))) = (key, framed) else {
			return Ok(None);
		};
		let val = match val {
			IrExpr::Coerce { val, .. } => val.as_ref(),
			val => val,
		};
		let sir = self.struct_ir(called.ty).ty;
		let bytes = sir.as_scalar() == Some(Scalar::String)
			|| matches!(&sir, StructType::Seq { elem, .. } if elem.as_scalar() == Some(Scalar::U8));
		let names = self.ctx.core.names;
		if !bytes || names.sized_in_context(called.ty) || !matches!(val, IrExpr::Var(v) if *v == item) {
			return Ok(None);
		}
		let (items, _) = self.emit_recv(list)?;
		let reserve = rust::import("crate::pds::protobuf", "reserve_all");
		let size = names.codec_fn(called.ty, "size_of", Some(called.codec));
		let io = self.io_ident.as_str();
		Ok(Some(quote!($reserve($io, $(key.to_string()), &$items, $size);)))
	}

	fn encode_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let stmts = &blk.stmts[i..];
		if let Stmt::Do(Op::ForEach { list, item, body, .. }) = &stmts[0]
			&& let Some(reserve) = self.reserve_all(list, *item, body)?
		{
			out.push(reserve);
		}
		if let Stmt::Do(Op::ForEach { list, item, body, .. }) = &stmts[0]
			&& self.mode == Mode::Encode
			&& let Some((called, IrExpr::Coerce { val, .. })) = only_encodes(body)
			&& matches!(val.as_ref(), IrExpr::Var(v) if v == item)
			&& let Some((size, write)) = self.fixed_item(&called)
			&& !self.is_map_expr(list)?
		{
			let (items, _) = self.emit_recv(list)?;
			let own = self.struct_ir(self.ctx.core.id).ty;
			let items = match (layout::text(&items) == "value", own.as_fixed_array()) {
				(true, Some((_, _, true))) => quote!(&$items[..]),
				(true, _) => items,
				(false, _) => quote!(&$items),
			};
			let io = self.io_ident.as_str();
			out.push(quote!($io.fixed_list::<$(size.to_string()), _, _>($items, $write)?;));
			return Ok(Some(1));
		}
		if let [capture, branch, ..] = stmts
			&& let Some(part) = implicit(capture, branch)
		{
			let cond = self.not_zero(&part)?;
			let then = self.emit_block_stmts(&part.then)?;
			out.push(quote!(if $cond $(layout::block(vec![then]))));
			return Ok(Some(2));
		}
		if let [Stmt::LetMut { .. }, Stmt::Do(Op::ForEach { list, body, .. }), ..] = stmts
			&& map_write(body).is_some()
			&& self.is_map_expr(list)?
		{
			return Ok(Some(1));
		}
		if let Stmt::Let {
			var,
			op: Op::CaptureEncode {
				wire: Wire::Bytes,
				body,
			},
			..
		} = &stmts[0]
			&& let Some((called, IrExpr::Coerce { val, .. })) = only_encodes(body)
			&& let IrExpr::Const(IrConst::Pds(value)) = val.as_ref()
			&& value.ty.is_some()
			&& let Ok(bytes) = self.rt.encode_val(called.codec, value)
		{
			self.constants.insert(*var, bytes);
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
		let written_at = stmts.iter().position(|s| {
			matches!(s, Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if v == var)
		});
		match (wire, written_at) {
			(Wire::Bits, _) => self.emit_packed(blk, i, *var, body, out),
			(Wire::Bytes, Some(at)) if self.target == Wire::Bytes => {
				if var_used_in_stmts_or_expr(*var, &stmts[at + 1..], &blk.ret) {
					let after = Stmt::Do(Op::Eval(blk.ret.clone()));
					let only_len = |s: &Stmt| self.only_measures(*var, s);
					if !stmts[at + 1..].iter().all(only_len) || !only_len(&after) {
						return Ok(None);
					}
				}
				self.emit_captured(blk, i, at, *var, name, body, out)
			}
			_ => Ok(None),
		}
	}

	fn only_measures(&self, var: VarId, stmt: &Stmt) -> bool {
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
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let stmts = &blk.stmts[i..];
		let between = &stmts[1..at];
		let reads: Vec<&Stmt> = between.iter().filter(|s| reads_on_path(var, s) > 0).collect();
		let writes_before = |s: &Stmt| !matches!(s, Stmt::Do(Op::Guard { .. }));
		if let [len] = reads.as_slice()
			&& let Some((ty, codec)) = match_len_encode_stmt(len, var)
			&& between.last().is_some_and(|s| std::ptr::eq(s, *len))
		{
			for stmt in &between[..between.len() - 1] {
				out.push(self.emit_stmt(stmt)?);
			}
			if unsigned_varint(&self.rt, ty, codec)
				&& let Some(packed) = self.emit_packed_items(body)?
			{
				out.push(packed);
				return Ok(Some(at + 1));
			}
			if unsigned_varint(&self.rt, ty, codec)
				&& self.ctx.core.types.nominal(ty).is_none()
				&& only_encodes(body).is_some_and(|(called, _)| {
					is_message(&self.rt, called.ty, called.codec)
						&& constant_size(&self.rt, called.ty, called.codec).is_none()
				}) && brief(&self.rt, body)
			{
				let start = self.scoped(|em| Ok(em.declare("start")))?;
				let io = self.io_ident.clone();
				out.push(quote!(let $(&start) = $(&io).short_len();));
				out.push(self.emit_block_stmts(body)?);
				out.push(quote!($io.end_short_len($start);));
				return Ok(Some(at + 1));
			}
			if self.nests
				&& let Some((called, val)) = only_encodes(body)
				&& noted(&self.rt, called.ty, called.codec)
			{
				out.push(self.emit_len(ty, codec, quote!(sizes.take()))?);
				out.push(match nests(&self.rt, called.ty, called.codec) {
					true => self.emit_measured(&called, val)?,
					false => self.emit_block_stmts(body)?,
				});
				return Ok(Some(at + 1));
			}
			let sink = match self.io_ident.as_str() {
				"output" => self.ctx.sink(),
				io => quote!($io.sink_mut()),
			};
			let prev = self.size_ctx.replace(sink);
			let (mut lets, size) = self.size_of_block(body)?;
			self.size_ctx = prev;
			let size = self.one_line(size, &mut lets);
			out.extend(lets);
			out.push(self.emit_len(ty, codec, size)?);
			out.push(self.emit_block_stmts(body)?);
			return Ok(Some(at + 1));
		}
		if between.iter().any(writes_before) {
			return Ok(None);
		}
		if reads.is_empty() && !var_used_in_stmts_or_expr(var, &stmts[at + 1..], &blk.ret) {
			out.push(self.emit_block_stmts(body)?);
			return Ok(Some(at + 1));
		}
		let io = self.io_ident.clone();
		let start = self.declare("start");
		out.push(quote!(let $(&start) = $(&io).len();));
		out.push(self.emit_block_stmts(body)?);
		self.regions.insert(var, start.clone());
		let measured = stmts[1..].iter().any(|s| {
			let mut len = false;
			for e in leading_exprs(s) {
				len |= crate::codec::shape::mentions(e, |e| {
					matches!(e, IrExpr::Len(b) if matches!(b.as_ref(), IrExpr::Var(v) if *v == var))
				});
			}
			len
		});
		if measured {
			let written = self.declare(if name == "buf" { "written" } else { name });
			out.push(quote!(let $(&written) = $io.len() - $start;));
			self.sized.insert(var, written);
		}
		for stmt in between {
			out.push(self.emit_stmt(stmt)?);
		}
		Ok(Some(at + 1))
	}

	/// Writes a message whose sizes are known.
	fn emit_measured(&mut self, called: &Called<'_>, val: &IrExpr) -> Result<rust::Tokens> {
		let Some((ty, value)) = self.call_value(called.ty, val)? else {
			return Ok(quote!());
		};
		let names = self.ctx.core.names;
		let check = names.guarded(ty).then(|| {
			let check = rust::import("crate::pds::stack", "check").qualified();
			quote!($check()?;)
		});
		let callee = names.codec_fn(ty, "serialize_measured", Some(called.codec));
		let io = self.io_ident.as_str();
		let call = layout::call(callee, vec![value, quote!($io), quote!(sizes)]);
		Ok(flat(vec![check.unwrap_or_default(), quote!($call?;)]))
	}

	fn emit_len(&mut self, ty: TypeId, codec: &'static str, size: rust::Tokens) -> Result<rust::Tokens> {
		let io = self.io_ident.clone();
		if unsigned_varint(&self.rt, ty, codec) && self.ctx.core.types.nominal(ty).is_none() {
			let write_len = rust::import("crate::pds::protobuf", "write_len");
			if layout::text(&size).contains("sink_mut()") {
				let ident = &self.declare("size");
				return Ok(quote! {
					let $ident = $size;
					$write_len($io, $ident);
				});
			}
			let call = layout::call(quote!($write_len), vec![quote!($io), size]);
			return Ok(quote!($call;));
		}
		let len = self.narrowed(size, ty)?;
		let len = self.wrap_nominal(ty, len);
		let ser = self.ctx.core.names.codec_fn(ty, self.guarded(ty, "serialize"), Some(codec));
		let call = layout::call(ser, vec![quote!(&$(rust_atom(len))), quote!($io)]);
		Ok(quote!($call?;))
	}

	/// Bits of fixed widths are put together as a number.
	fn emit_packed(
		&mut self,
		blk: &Block,
		i: usize,
		var: VarId,
		body: &Block,
		out: &mut Vec<rust::Tokens>,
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
		let (int, int_width) = packed_int(total);
		let mut left = total;
		let mut parts = Vec::new();
		let mut widths = widths.into_iter();
		let mut stmts = Vec::new();
		self.scoped(|em| {
			for stmt in &body.stmts {
				let Stmt::Do(Op::WriteBits { val, .. }) = stmt else {
					stmts.push(em.emit_stmt(stmt)?);
					continue;
				};
				let width = widths.next().expect("a width for every value");
				left -= width;
				let signed = em.expr_range(val).min < 0;
				let v = em.emit_expr(val)?;
				let same = Self::val_rust_int(&v).is_some_and(|i| i.name() == int);
				let value = em.as_owned(v)?;
				let value = match same {
					true => value,
					false => quote!($(rust_atom(value)) as $int),
				};
				let value = match signed && width < int_width {
					true => {
						let mask = format!("{:#x}", (1u128 << width) - 1);
						quote!(($(rust_atom(value)) & $mask))
					}
					false => rust_atom(value),
				};
				parts.push(match left {
					0 => value,
					n => quote!($value << $(n.to_string())),
				});
			}
			Ok(())
		})?;
		out.extend(stmts);
		let io = self.io_ident.clone();
		let bits = self.declare("bits");
		let value = layout::binary(
			parts,
			"|",
			100 - layout::TAB - "let bits: u64 = ;".len(),
			quote!(;),
		);
		out.push(quote!(let $(&bits): $int = $value));
		let whole = int_width / 8;
		let bytes = total / 8;
		out.push(if whole == bytes {
			quote!($io.write(&$bits.to_be_bytes());)
		} else {
			quote!($io.write(&$bits.to_be_bytes()[$((whole - bytes).to_string())..]);)
		});
		Ok(Some(2))
	}

	pub(super) fn is_never_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, *pid)).is_never())
	}

	fn op_diverges(&self, op: &Op) -> bool {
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

	pub(super) fn emit_block_parts(&mut self, blk: &Block) -> Result<(rust::Tokens, Val)> {
		self.scoped(|em| {
			if let Some(op) = tail_op(blk)
				&& let Stmt::Let { ty, .. } = &blk.stmts[0]
			{
				let val = em.emit_op(op, Some(ty))?;
				return Ok((quote!(), val));
			}
			let stmts = em.stmts_of(blk)?;
			let ret = em.emit_expr(&blk.ret)?;
			Ok((stmts, ret))
		})
	}

	pub(super) fn emit_block_expr(&mut self, blk: &Block) -> Result<Val> {
		if self.block_diverges(blk) {
			let stmts = self.emit_block_stmts(blk)?;
			return Ok(Val {
				tokens: quote!($stmts),
				ty: IrType::Unit,
				is_ref: false,
			});
		}
		let (stmts, ret) = self.emit_block_parts(blk)?;
		if stmts.is_empty() {
			return Ok(ret);
		}
		let owned = self.as_owned(Val {
			tokens: ret.tokens,
			ty: ret.ty.clone(),
			is_ref: ret.is_ref,
		})?;
		Ok(Val {
			tokens: with_lets(vec![stmts], owned),
			ty: ret.ty,
			is_ref: false,
		})
	}

	pub(super) fn emit_let(
		&mut self,
		var: VarId,
		name: &str,
		ty: &IrType,
		op: &Op,
	) -> Result<rust::Tokens> {
		let val = self.emit_op(op, Some(ty))?;
		let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
			|| self.is_map_type(&val.ty) && matches!(ty, IrType::List(_))
			|| matches!(val.ty, IrType::Int(_) | IrType::Float(_) | IrType::Tuple(_))
		{
			val.ty.clone()
		} else {
			ty.clone()
		};
		let range = match ty {
			IrType::Int(declared) => {
				let inferred = self.op_range(op);
				Some(inferred.intersect(*declared).unwrap_or(inferred))
			}
			_ => None,
		};
		if let Op::CallDecode {
			ty, nominal, args, ..
		} = op
			&& let Some(EncodeCheck::CheckCount { arg } | EncodeCheck::AssertTag { arg }) =
				self.struct_ir(nominal.unwrap_or(*ty)).encode_check
			&& let Some((_, IrExpr::Var(by))) = args.iter().find(|(n, _)| *n == arg)
		{
			self.selected_by.insert(var, *by);
		}
		let ident = self.declare(name);
		self.bind(var, ident.clone(), actual_ty, val.is_ref);
		if let Some(range) = range {
			self.range_env.set_var(var, range);
		}
		let head = match self.marked.contains(&var) {
			true => quote!(let mut $ident),
			false => quote!(let $ident),
		};
		Ok(layout::assign(head, val.tokens, 1, quote!(;)))
	}

	pub(super) fn emit_stmt(&mut self, stmt: &Stmt) -> Result<rust::Tokens> {
		match stmt {
			Stmt::Let { var, name, ty, op } => {
				if self.mode != Mode::Decode
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(quote!());
				}
				if let Some(stmts) = self.emit_flat_let(*var, name, op)? {
					return Ok(stmts);
				}
				self.emit_let(*var, name, ty, op)
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let (owned, ty) = match ty {
					IrType::Int(r) => {
						let target = RustInt::from_range(*r);
						(
							self.emit_int_as(init, target, true)?,
							IrType::Int(target.range()),
						)
					}
					IrType::Float(ft) => (self.emit_float_as(init, *ft)?, IrType::Float(*ft)),
					_ => {
						let val = self.emit_expr(init)?;
						(self.as_owned(val)?, ty.clone())
					}
				};
				let ident = self.declare(name);
				let inferred =
					matches!(init, IrExpr::Const(IrConst::EmptyList(_) | IrConst::None(_)));
				let borrowed = self.framed
					&& matches!(&ty, IrType::Option(t) if **t == IrType::Bytes);
				let typed = match inferred {
					true if borrowed => quote!(: Option<&[u8]>),
					true => quote!(),
					false => quote!(: $(self.rust_ty(&ty))),
				};
				let owned = match init {
					IrExpr::Const(IrConst::EmptyList(_)) => quote!(Vec::new()),
					_ => owned,
				};
				self.bind(*var, ident.clone(), ty, false);
				Ok(quote!(let mut $ident$typed = $owned;))
			}
			Stmt::Assign { var, val } => {
				let info = (self.vars.get(var).cloned())
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				let ident = &info.ident;
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if v == var)
				{
					let item = self.emit_expr(item)?;
					let item = self.as_owned(item)?;
					return Ok(quote!($ident.push($item);));
				}
				if let IrExpr::IntBin { op, lhs, rhs } = val
					&& matches!(lhs.as_ref(), IrExpr::Var(v) if v == var)
					&& let IrType::Int(r) = info.ty
					&& let Some(sym) = super::expr::assign_sym(*op)
				{
					let rhs = match sym {
						"<<=" | ">>=" => self.emit_int_as(rhs, RustInt::U32, true)?,
						_ => self.emit_int_as(rhs, RustInt::from_range(r), true)?,
					};
					return Ok(quote!($ident $sym $rhs;));
				}
				if self.framed
					&& let IrExpr::Some(e) = val
					&& matches!(&info.ty, IrType::Option(t) if **t == IrType::Bytes)
				{
					let v = self.emit_expr(e)?;
					return Ok(quote!($ident = Some($(v.tokens));));
				}
				let owned = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, RustInt::from_range(r), true)?,
					IrType::Float(ft) => self.emit_float_as(val, ft)?,
					_ => {
						let v = self.emit_expr(val)?;
						self.as_owned(v)?
					}
				};
				Ok(quote!($ident = $owned;))
			}
			Stmt::Do(op) => self.emit_op_stmt(op),
			Stmt::Break(expr) => {
				let v = self.emit_expr(expr)?;
				if matches!(v.ty, IrType::Unit) {
					Ok(quote!(break;))
				} else {
					let owned = self.as_owned(v)?;
					Ok(quote!(break $owned;))
				}
			}
			Stmt::Continue => Ok(quote!(continue;)),
		}
	}

	pub(super) fn with_param_pattern(
		&mut self,
		pat: &IrPattern,
		f: impl FnOnce(&mut Self) -> Result<()>,
	) -> Result<()> {
		let mut added = BTreeSet::new();
		collect_pattern_vars(pat, &mut added);
		let prev = self.param_vars.clone();
		self.param_vars.extend(added);
		f(self)?;
		self.param_vars = prev;
		Ok(())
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

	/// True if values of the type can't break the guard.
	fn holds_by_type(&self, cond: &IrExpr) -> bool {
		let IrExpr::IntCmp {
			op: CmpOp::Eq,
			lhs,
			rhs,
		} = cond
		else {
			return false;
		};
		let IrExpr::Len(list) = lhs.as_ref() else {
			return false;
		};
		let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		matches!(list.as_ref(), IrExpr::AsList(e) if matches!(e.as_ref(), IrExpr::SelfVal))
			&& (self.struct_ir(own).ty.as_fixed_array())
				.is_some_and(|(_, n, _)| const_int_of(rhs) == i128::try_from(n).ok())
	}

	/// True if nothing is written for the statement in Rust.
	pub(super) fn is_silent(&self, stmt: &Stmt) -> bool {
		matches!(stmt, Stmt::Do(Op::Guard { cond, .. })
			if self.mode == Mode::Encode && expr_uses_param(cond, &self.param_vars))
	}

	pub(super) fn emit_op_stmt(&mut self, op: &Op) -> Result<rust::Tokens> {
		let io = self.io_ident.clone();
		let io = &io;
		match op {
			Op::Eval(IrExpr::Const(IrConst::Unit)) | Op::NoteSkip(_) => Ok(quote!()),
			Op::Guard { cond, err } => {
				if self.mode == Mode::Encode && expr_uses_param(cond, &self.param_vars)
					|| self.holds_by_reading(cond)
					|| self.holds_by_type(cond)
				{
					return Ok(quote!());
				}
				let (types, reg) = (self.ctx.core.types, self.ctx.core.elab.reg);
				if self.range_env.eval_bool(cond, types, reg) == Some(true) {
					self.range_env.narrow(cond, types, reg);
					return Ok(quote!());
				}
				let e = self.emit_error(err)?;
				let neg_cond = self.emit_negated_bool(cond)?;
				self.range_env.narrow(cond, types, reg);
				Ok(quote! {
					if $neg_cond {
						return Err($e);
					}
				})
			}
			Op::Fail(err) => {
				let e = self.emit_error(err)?;
				Ok(quote!(return Err($e);))
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if self.mode != Mode::Decode && expr_uses_param(cond, &self.param_vars) {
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
				let cb = self.emit_bool(cond)?;
				let saved_env = self.range_env.clone();
				let (types, reg) = (self.ctx.core.types, self.ctx.core.elab.reg);
				self.range_env.narrow(cond, types, reg);
				let tb = self.emit_block_stmts(then_blk)?;
				self.range_env = saved_env.clone();
				self.range_env.narrow_not(cond, types, reg);
				let eb = self.emit_block_stmts(else_blk)?;
				self.range_env = saved_env;
				let tb = layout::block(vec![tb]);
				Ok(if eb.is_empty() {
					quote!(if $cb $tb)
				} else {
					quote!(if $cb $tb else $(layout::block(vec![eb])))
				})
			}
			Op::Match { scrutinee, arms } => {
				if self.mode != Mode::Decode && expr_uses_param(scrutinee, &self.param_vars) {
					let live: Vec<_> = arms.iter().filter(|(_, blk)| !block_is_fail(blk)).collect();
					let mut out = quote!();
					if let [(pat, blk)] = live.as_slice() {
						self.with_param_pattern(pat, |em| {
							out = em.emit_block_stmts(blk)?;
							Ok(())
						})?;
					}
					return Ok(out);
				}
				if matches!(scrutinee, IrExpr::OptRecordField { .. }) {
					return self.scoped(|em| {
						let Some((head, some)) = em.present_arm(scrutinee, arms)? else {
							bail!("a field is matched by {arms:?}");
						};
						let body = em.emit_block_stmts(some)?;
						let head = head.map(|head| em.prune_head(head, scrutinee, arms, &body));
						Ok(match head {
							Some(head) => quote!($head $(layout::block(vec![body]))),
							None => body,
						})
					});
				}
				self.emit_match_stmt(scrutinee, arms)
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
				let fixed_array = self.fixed_array(list);
				let view = self.ctx.view;
				let (recv, _) = self.emit_recv(list)?;
				if let Some(number) = self.numbers(body).filter(|_| !mapped) {
					let slice = match (fixed_array, view && number.bytes == 1) {
						(_, true) => quote!(*$recv),
						(Some(true), _) => quote!($recv.as_slice()),
						_ if is_name(&recv) => recv,
						_ => quote!(&$recv),
					};
					let write = match (number.scalar, number.endian) {
						(Scalar::U8, _) => "write",
						(_, Endian::Be) => "write_be_slice",
						(_, Endian::Le) => "write_le_slice",
					};
					return Ok(quote!($io.$write($slice);));
				}
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let (head, stmts) = self.scoped(|em| {
					if mapped {
						let head = em.bind_entry(*item, item_ty);
						let stmts = match map_write(body) {
							Some((key, value)) => {
								let key = em.emit_block_stmts(key)?;
								let value = Block {
									stmts: value.to_vec(),
									ret: body.ret.clone(),
								};
								flat(vec![key, em.emit_block_stmts(&value)?])
							}
							None => em.emit_block_stmts(body)?,
						};
						return Ok((head, stmts));
					}
					let i = indexed.then(|| {
						let i = em.declare("i");
						em.bind(*index, i.clone(), IrType::Int(IntRange::U63), false);
						em.usizes.insert(*index, i.clone());
						i
					});
					let ident = em.bind_ref(*item, item_name, item_ty);
					let head = match i {
						Some(i) => quote!(($i, $ident)),
						None => quote!($ident),
					};
					Ok((head, em.emit_block_stmts(body)?))
				})?;
				self.range_env = saved_env;
				let items = match indexed && !mapped {
					true => quote!($recv.iter().enumerate()),
					false => quote!($recv.iter()),
				};
				Ok(quote!(for $head in $items $(layout::block(vec![stmts]))))
			}
			Op::Repeat { count, index, body } => {
				let count_r = self.expr_range(count);
				let count = self.emit_usize_len(count, true)?;
				let used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let (head, stmts) = self.scoped(|em| {
					let head = match used {
						true => {
							let ident = em.declare("i");
							let range = IntRange::new(0, count_r.max.saturating_sub(1).max(0));
							em.bind(*index, ident.clone(), IrType::Int(IntRange::U63), false);
							em.usizes.insert(*index, ident.clone());
							em.range_env.set_var(*index, range);
							quote!($ident)
						}
						false => quote!(_),
					};
					Ok((head, em.emit_block_stmts(body)?))
				})?;
				self.range_env = saved_env;
				Ok(quote!(for $head in 0..$(rust_atom(count)) $(layout::block(vec![stmts]))))
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let cb = self.emit_bool(cond)?;
				(self.range_env).narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote!(while $cb $(layout::block(vec![body]))))
			}
			Op::Loop { body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let out = match until_empty(body) {
					Some(rest) => {
						match (self.emit_packed_field(rest), self.emit_fields(rest)?) {
							(Some(read), _) | (None, Some(read)) => read,
							(None, None) => {
								let stmts = self.emit_stream(rest, &body.ret)?;
								quote!(while $io.remaining() > 0 $(layout::block(vec![stmts])))
							}
						}
					}
					None => {
						let stmts = self.emit_block_stmts(body)?;
						quote!(loop $(layout::block(vec![stmts])))
					}
				};
				self.range_env = saved_env;
				Ok(out)
			}
			Op::WithContext { body, .. } => self.emit_block_stmts(body),
			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => {
				let (mut out, call) = self.emit_call_encode(*ty, codec, val, args)?;
				out.extend(call.map(|call| quote!($call;)));
				Ok(flat(out))
			}
			Op::WriteBytes(IrExpr::ZeroBytes(n)) => {
				let n = self.emit_usize_len(n, false)?;
				Ok(quote!(for _ in 0..$(rust_atom(n)) $(layout::block(vec![quote!($io.write(&[0]);)]))))
			}
			Op::WriteBytes(IrExpr::Const(IrConst::Bytes(bytes))) => {
				let bytes = bytes.iter().map(|b| quote!($(format!("{b:#04x}")))).collect();
				Ok(quote!($io.write($(layout::array("&[", bytes)));))
			}
			Op::WriteBytes(e)
				if let Some(marked) = marked(e)
					&& self.marked.contains(&marked.bytes) =>
			{
				let cond = self.emit_bool(marked.cond)?;
				let bytes = &(self.vars.get(&marked.bytes))
					.ok_or_else(|| anyhow!("unbound IR variable {:?}", marked.bytes))?
					.ident;
				let bits = format!("{:#x}", marked.bits);
				Ok(quote! {
					if $cond {
						$bytes[0] |= $bits;
					}
					$io.write(&$bytes);
				})
			}
			Op::WriteBytes(e) => {
				let v = self.emit_expr(e)?;
				let r = self.as_ref(v);
				Ok(quote!($io.write($r);))
			}
			Op::WriteFixed {
				scalar,
				endian,
				val,
			} => {
				let cast_val = match scalar {
					Scalar::F32 => self.emit_float_as(val, FloatTy::F32)?,
					Scalar::F64 => self.emit_float_as(val, FloatTy::F64)?,
					Scalar::Bool => {
						let owned = rust_atom(self.emit_bool(val)?);
						quote!($owned as u8)
					}
					s => {
						let ri = RustInt::from_scalar(*s)
							.ok_or_else(|| anyhow!("non-numeric scalar {s:?}"))?;
						self.emit_int_as(val, ri, false)?
					}
				};
				let method = match endian {
					Endian::Be => "to_be_bytes",
					Endian::Le => "to_le_bytes",
				};
				Ok(quote!($io.write(&$(rust_atom(cast_val)).$method());))
			}
			Op::WriteBits { val, count } => {
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let v_u64 = self.emit_int_as(val, RustInt::U64, false)?;
				Ok(quote!($io.write($v_u64, $c_u32);))
			}
			Op::WriteZeroBits(count) => {
				let n = self.emit_usize_len(count, true)?;
				let wz = rust::import("crate::pds::bits::csn1", "write_zeros");
				Ok(quote!($wz($io, $n);))
			}
			Op::SkipBits(count) => {
				let n = self.emit_usize_len(count, true)?;
				Ok(quote!($io.skip($n)?;))
			}
			Op::ReadRestBits => {
				let skip = rust::import("crate::pds::bits::csn1", "skip_padding");
				Ok(quote!($skip($io);))
			}
			Op::ReadBytes(n) => {
				let n = self.emit_usize_len(n, true)?;
				Ok(quote!($io.u8_slice($n)?;))
			}
			Op::MapErr {
				body,
				match_runtime: "NoArmMatched",
				new_err,
			} if matches!(tail_op(body), Some(Op::ChooseBitPattern(p)) if p.len() == 1) => {
				let Some(Op::ChooseBitPattern(patterns)) = tail_op(body) else {
					unreachable!("the guard matched it");
				};
				let pat = &patterns[0];
				let accept = rust::import(
					"crate::pds::bits::csn1",
					if pat.lh { "accept_lh" } else { "accept" },
				);
				let err = self.emit_error(new_err)?;
				let lit = rust_bit_pattern_literal(pat);
				Ok(quote! {
					if !$accept($io, $lit)? {
						return Err($err);
					}
				})
			}
			Op::WriteBitPattern(pat) => {
				let writer = rust::import(
					"crate::pds::bits::csn1",
					if pat.lh { "write_lh" } else { "write_bits" },
				);
				let lit = rust_bit_pattern_literal(pat);
				Ok(quote!($writer($io, $lit);))
			}
			Op::WriteCsn1Padding { extra_bits } => match extra_bits {
				None => {
					let wp = rust::import("crate::pds::bits::csn1", "write_padding");
					Ok(quote!($wp($io);))
				}
				Some(extra) => {
					let n = self.emit_usize_len(extra, true)?;
					let wpt = rust::import("crate::pds::bits::csn1", "write_padding_to");
					Ok(quote!($wpt($io, $io.len() + $n);))
				}
			},
			Op::SubInput { len, body } => {
				let n = self.emit_usize_len(len, true)?;
				let sub = self.declare("sub");
				let prev = std::mem::replace(&mut self.io_ident, sub.clone());
				let stmts = self.emit_block_stmts(body)?;
				self.io_ident = prev;
				Ok(flat(vec![quote!(let $sub = &mut $io.take($n)?;), stmts]))
			}
			Op::CallDecode { .. }
			| Op::ReadFixed { .. }
			| Op::ReadBits(_)
			| Op::Extern { .. } => {
				let v = self.emit_op(op, None)?;
				Ok(quote!($(v.tokens);))
			}
			_ => {
				let v = self.emit_op(op, None)?;
				Ok(quote!(let _ = $(v.tokens);))
			}
		}
	}

	pub(super) fn fixed_len(&self, list: &IrExpr) -> Option<usize> {
		self.fixed_array(list)?;
		let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
		self.struct_ir(own).ty.as_fixed_array().map(|(_, n, _)| n)
	}

	pub(super) fn fixed_array(&self, list: &IrExpr) -> Option<bool> {
		match list {
			IrExpr::AsList(e) => self.fixed_array(e),
			IrExpr::SelfVal => {
				let id = resolve_alias(self.ctx.core.types, self.ctx.core.id);
				self.struct_ir(id).ty.as_fixed_array().map(|(_, _, boxed)| boxed)
			}
			_ => None,
		}
	}

	/// The checks before a call writing a value and the call.
	pub(super) fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<(Vec<rust::Tokens>, Option<rust::Tokens>)> {
		let io = self.io_ident.clone();
		if self.keys == Some(ty)
			&& let IrExpr::Coerce { val: number, .. } = val
			&& let IrExpr::Number { val: key, .. } = number.as_ref()
			&& let Some(key) = const_int_of(key)
		{
			let write_key = rust::import("crate::pds::protobuf", "write_key");
			let (number, wire) = ((key >> 3).to_string(), (key & 7).to_string());
			return Ok((vec![], Some(quote!($write_key($io, $number, $wire)))));
		}
		if self.fixed {
			return Ok((vec![], self.write_fixed(ty, codec, val)?));
		}
		let Some((ty, value)) = self.call_value(ty, val)? else {
			return Ok((vec![], None));
		};
		let mut out = Vec::new();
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
				let call = |f| layout::call(self.ctx.core.names.item(ty, f), vec![value.clone(), arg]);
				out.push(match check {
					EncodeCheck::CheckCount { .. } => quote!($(call("check_count"))?;),
					EncodeCheck::AssertTag { .. } => quote!($(call("debug_assert_tag"));),
				});
			}
		}
		let ser = if codec == self.ctx.codec() {
			self.ctx.core.names.serialize(ty)
		} else {
			self.ctx.core.names.codec_fn(ty, self.guarded(ty, "serialize"), Some(codec))
		};
		let call = layout::call(ser, vec![value, quote!($io)]);
		Ok((out, Some(quote!($call?))))
	}

	pub(super) fn is_map_expr(&mut self, list: &IrExpr) -> Result<bool> {
		let (_, ty) = self.emit_recv(list)?;
		Ok(self.is_map_type(&ty))
	}

}

fn is_name(t: &rust::Tokens) -> bool {
	layout::text(t).chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

