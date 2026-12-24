use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::shape::{Called, Crossing, FixedScalar, Part, constant_size, fixable, fixed_write, short};
use crate::codec::{Block, CodecIr, ConstructKind, Endian, FloatTy, IrExpr, IrType, Op, Stmt, VarId};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::specializer::{CodecCx as _, Direction, Scalar, Wire};

use super::{Mode, RustEmitter, RustInt, Val};

/// The most bytes and bits handled at once.
const RUN_BYTES: usize = 1024;
const RUN_BITS: usize = 64;

/// A field which always takes the same bytes or bits.
struct FixedField<'i> {
	called: Called<'i>,
	size: usize,
	scalars: usize,
	/// What is written, or read into.
	value: Result<&'i IrExpr, (VarId, &'i str, &'i IrType)>,
}

impl RustEmitter<'_, '_> {
	/// If a type has functions for buffers of its size.
	pub(super) fn fixable(&self, ty: TypeId, codec: &'static str) -> bool {
		let names = self.ctx.core.names;
		!self.ctx.view && fixable(&self.rt, ty, codec, &|id, codec| names.from_ir(id, codec))
	}

	/// The function of a type for buffers of its size.
	fn fixed_fn(&self, ty: TypeId, codec: &'static str) -> rust::Tokens {
		let name = match self.mode {
			Mode::Decode => "deserialize_fixed",
			_ => "serialize_fixed",
		};
		self.ctx.core.names.codec_fn(ty, name, Some(codec))
	}

	/// The size of a value and how many scalars of it are written out where it is used.
	fn fixed_size(&self, ty: TypeId, codec: &'static str) -> Option<(usize, usize)> {
		if let Some(number) = fixed_write(&self.rt, ty, codec) {
			return Some((number.bytes, 1));
		}
		if let Some(parts) = short(&self.rt, ty, codec) {
			return (parts.iter()).try_fold((0, 0), |(size, scalars), part| {
				let of = self.fixed_size(part.ty, part.codec)?;
				Some((size + of.0, scalars + of.1))
			});
		}
		let size = constant_size(&self.rt, ty, codec)?;
		let scalars = (self.struct_ir(ty).ty.as_fixed_array()).map_or(1, |(_, count, _)| count);
		self.fixable(ty, codec).then_some((size, scalars))
	}

	fn fixed_field<'i>(&self, stmt: &'i Stmt) -> Option<FixedField<'i>> {
		let (ty, nominal, codec, args, value) = match stmt {
			Stmt::Do(Op::CallEncode { ty, codec, val, args }) => {
				let IrExpr::Coerce { val: of, ty: to } = val else {
					return None;
				};
				if !matches!(of.as_ref(), IrExpr::RecordField { base, .. } if matches!(base.as_ref(), IrExpr::SelfVal)) {
					return None;
				}
				let nominal = self.ctx.core.types.nominal(*to).is_some().then_some(*to);
				(*ty, nominal, *codec, args, Ok(val))
			}
			Stmt::Let {
				var,
				name,
				ty: as_ty,
				op: Op::CallDecode { ty, nominal, codec, args },
			} => (*ty, *nominal, *codec, args, Err((*var, name.as_str(), as_ty))),
			_ => return None,
		};
		if !args.is_empty() || !self.plain(ty) {
			return None;
		}
		let (size, scalars) = self.fixed_size(ty, codec)?;
		if nominal.is_some() && fixed_write(&self.rt, ty, codec).is_none() {
			return None;
		}
		Some(FixedField {
			called: Called { ty, nominal, codec, args },
			size,
			scalars,
			value,
		})
	}

	/// Leading fields which take the same bytes whatever they are, if it is worth it to have
	/// them handled together.
	fn fixed_run<'i>(&self, stmts: &'i [Stmt]) -> Option<Vec<FixedField<'i>>> {
		if self.fixed || self.target != self.ctx.wire {
			return None;
		}
		let most = match self.target {
			Wire::Bytes => RUN_BYTES,
			Wire::Bits => RUN_BITS,
		};
		let mut size = 0;
		let run: Vec<_> = (stmts.iter())
			.map_while(|s| {
				let field = self.fixed_field(s)?;
				size += field.size;
				(size <= most).then_some(field)
			})
			.collect();
		(run.iter().map(|f| f.scalars).sum::<usize>() > 1).then_some(run)
	}

	/// If all of a block is handled at once.
	pub(super) fn all_fixed(&self, blk: &Block) -> bool {
		(self.fixed_run(&blk.stmts)).is_some_and(|run| run.len() == blk.stmts.len())
	}

	pub(super) fn emit_fixed_run(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		let Some(run) = self.fixed_run(&blk.stmts[i..]) else {
			return Ok(None);
		};
		let io = self.io_ident.clone();
		let size = run.iter().map(|f| f.size).sum::<usize>().to_string();
		if run[0].value.is_ok() {
			let writes = self.scoped(|em| {
				let fixed = em.declare("fixed");
				em.fixed = true;
				em.io_ident = fixed;
				let writes = (run.iter())
					.map(|field| {
						let Ok(val) = field.value else {
							bail!("a value is read while others are written");
						};
						let mut writes = Vec::new();
						em.write_field(field.called.ty, field.called.codec, val, &mut writes)?;
						Ok(writes)
					})
					.collect::<Result<Vec<_>>>();
				em.fixed = false;
				let fixed = std::mem::replace(&mut em.io_ident, io.clone());
				let mut writes = writes?.concat();
				let fails = writes.iter().any(|w| layout::text(w).ends_with("?;"));
				if !fails {
					return Ok(quote!($(&io).fixed::<$size>(|$fixed| $(layout::block(writes)));));
				}
				writes.push(quote!(Ok(())));
				let error = em.ctx.core.names.error();
				Ok(quote!($(&io).try_fixed::<$size, $error>(|$fixed| $(layout::block(writes)))?;))
			})?;
			out.push(writes);
			return Ok(Some(run.len()));
		}
		let fixed = self.declare("fixed");
		out.push(quote!(let mut $(&fixed) = $(&io).fixed::<$size>()?;));
		self.fixed = true;
		for field in &run {
			let Err((var, name, ty)) = field.value else {
				bail!("a value is written while others are read");
			};
			self.io_ident = format!("&mut {fixed}");
			let value = self.read_field(&field.called, true)?;
			let ident = self.declare(name);
			self.bind(var, ident.clone(), ty.clone(), false);
			out.push(layout::assign(quote!(let $ident), value, 1, quote!(;)));
		}
		self.used.remove(&fixed);
		self.fixed = false;
		self.io_ident = io;
		Ok(Some(run.len()))
	}

	/// Writes a value to a buffer of its size, short records as their fields.
	fn write_field(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		out: &mut Vec<rust::Tokens>,
	) -> Result<()> {
		if let Some(parts) = short(&self.rt, ty, codec) {
			for part in parts {
				self.write_field(part.ty, part.codec, &part.of(val), out)?;
			}
			return Ok(());
		}
		if let Some(write) = self.write_fixed(ty, codec, val)? {
			out.push(quote!($write;));
		}
		Ok(())
	}

	/// The statement writing a value to a buffer of its size.
	pub(super) fn write_fixed(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
	) -> Result<Option<rust::Tokens>> {
		let io = self.io_ident.clone();
		let Some(number) = fixed_write(&self.rt, ty, codec) else {
			let Some((ty, value)) = self.call_value(ty, val)? else {
				return Ok(None);
			};
			let write = layout::call(self.fixed_fn(ty, codec), vec![value, quote!($io)]);
			return Ok(Some(quote!($write?)));
		};
		let of = Box::new(match val {
			IrExpr::Coerce { val, .. } => val.as_ref().clone(),
			val => val.clone(),
		});
		let value = match number.scalar {
			Scalar::Bool => self.emit_bool(&IrExpr::AsBool(of))?,
			Scalar::F32 => self.emit_float_as(&IrExpr::AsFloat(of), FloatTy::F32)?,
			Scalar::F64 => self.emit_float_as(&IrExpr::AsFloat(of), FloatTy::F64)?,
			scalar => match RustInt::from_scalar(scalar) {
				Some(int) => self.emit_int_as(&IrExpr::AsInt(of), int, false)?,
				None => bail!("{scalar:?} is no number"),
			},
		};
		Ok(Some(quote!($io.$(method(&number))($value))))
	}

	/// The value read from a buffer of its size, a number being `typed` when nothing else tells
	/// its type.
	pub(super) fn read_fixed(&mut self, called: &Called<'_>, typed: bool) -> Result<rust::Tokens> {
		let io = self.io_ident.clone();
		let Some(number) = fixed_write(&self.rt, called.ty, called.codec) else {
			return Ok(quote!($(self.fixed_fn(called.ty, called.codec))($io)?));
		};
		let of = match (number.scalar, called.nominal) {
			(Scalar::Bool, _) => quote!(),
			(_, None) if typed => {
				let ty = match number.scalar {
					Scalar::F32 => "f32",
					Scalar::F64 => "f64",
					scalar => match RustInt::from_scalar(scalar) {
						Some(int) => int.name(),
						None => bail!("{scalar:?} is no number"),
					},
				};
				quote!(::<$ty>)
			}
			_ => quote!(),
		};
		let io = io.trim_start_matches("&mut ");
		let read = quote!($io.$(method(&number))$of());
		Ok(match called.nominal {
			Some(nominal) => self.wrap_nominal(nominal, read),
			None => read,
		})
	}

	fn read_field(&mut self, called: &Called<'_>, typed: bool) -> Result<rust::Tokens> {
		match short(&self.rt, called.ty, called.codec) {
			Some(_) => self.build(called, |em, part| em.read_field(part, false)),
			None => self.read_fixed(called, typed),
		}
	}

	/// Items which are read from or written to buffers of their size.
	pub(super) fn fixed_item(&self, called: &Called<'_>) -> Option<(usize, rust::Tokens)> {
		let usable = self.target == Wire::Bytes
			&& !self.fixed && called.nominal.is_none()
			&& called.args.is_empty()
			&& self.plain(called.ty)
			&& fixed_write(&self.rt, called.ty, called.codec).is_none()
			&& self.fixable(called.ty, called.codec);
		let size = constant_size(&self.rt, called.ty, called.codec)?;
		usable.then(|| (size, self.fixed_fn(called.ty, called.codec)))
	}

	pub(super) fn encode_across_fixed(
		&mut self,
		crossing: &Crossing<'_>,
		ty: TypeId,
		value: rust::Tokens,
	) -> Result<rust::Tokens> {
		let (name, sizes, inner) = match crossing {
			Crossing::BitsInBytes { inner, .. } => {
				let bits = self.size_in(inner)?;
				let octets = self.own_size()?;
				("bits_serialize_fixed", format!("{bits}, {octets}"), inner)
			}
			Crossing::BytesInBits { inner } => {
				("octets_serialize_fixed", self.size_in(inner)?.to_string(), inner)
			}
		};
		let ser = match fixed_write(&self.rt, inner.ty, inner.codec) {
			Some(number) => {
				let error = self.ctx.core.names.error();
				quote!(|v, o| Ok::<_, $error>(o.$(method(&number))(*v)))
			}
			None => self.fixed_fn(ty, inner.codec),
		};
		let across = rust::import("crate::pds::bits::cross", name);
		let write = |io: &str| {
			let args = vec![value.clone(), quote!($io), ser.clone()];
			layout::call(quote!($(&across)::<$(&sizes), _, _, _>), args)
		};
		if self.fixed {
			return Ok(write("output"));
		}
		let error = self.ctx.core.names.error();
		Ok(quote!(output.try_fixed::<$(self.own_size()?.to_string()), $error>(|fixed| $(write("fixed")))))
	}

	pub(super) fn decode_across_fixed(&mut self, crossing: &Crossing<'_>) -> Result<rust::Tokens> {
		let own = self.own_size()?;
		let (name, size, inner) = match crossing {
			Crossing::BitsInBytes { inner, .. } => ("bits_deserialize_fixed", own, inner),
			Crossing::BytesInBits { inner } => {
				("octets_deserialize_fixed", self.size_in(inner)?, inner)
			}
		};
		let across = rust::import("crate::pds::bits::cross", name);
		let io = match self.fixed {
			true => quote!(input),
			false => quote!(&mut input.fixed::<$(own.to_string())>()?),
		};
		let read = match fixed_write(&self.rt, inner.ty, inner.codec) {
			Some(number) => {
				let error = self.ctx.core.names.error();
				quote!(|i| Ok::<_, $error>(i.$(method(&number))()))
			}
			None => self.fixed_fn(inner.ty, inner.codec),
		};
		Ok(layout::call(quote!($across::<$(size.to_string()), _, _, _>), vec![io, read]))
	}

	fn size_in(&self, called: &Called<'_>) -> Result<usize> {
		constant_size(&self.rt, called.ty, called.codec)
			.ok_or_else(|| anyhow!("a fixed value has no fixed size"))
	}

	fn own_size(&self) -> Result<usize> {
		constant_size(&self.rt, self.ctx.core.id, self.ctx.codec())
			.ok_or_else(|| anyhow!("a fixed value has no fixed size"))
	}

	/// Functions of the type itself for buffers of its size.
	pub(super) fn own_fixed(&self, ir: &CodecIr) -> Result<Vec<rust::Tokens>> {
		let ctx = self.ctx;
		let (id, codec) = (ctx.core.id, ctx.codec());
		let plain = [Direction::Input, Direction::Output]
			.into_iter()
			.all(|direction| !ctx.core.names.requires(id, direction));
		if !plain || !self.fixable(id, codec) {
			return Ok(Vec::new());
		}
		let module = match ctx.wire.bit_sized() {
			true => "crate::pds::bits",
			false => "crate::pds",
		};
		let of = |mode: Mode, blk: &Block| {
			let mut em = RustEmitter::new(ctx, mode, blk);
			em.fixed = true;
			em
		};
		let ser = of(Mode::Encode, &ir.encode).serialize(ir)?;
		let de = of(Mode::Decode, &ir.decode).deserialize(ir)?;
		let result = &ctx.core.names.result();
		let this = &ctx.this();
		let define = |name: &str, function| ctx.core.names.define(&ctx.func(name), function);
		Ok(vec![
			define("serialize_fixed", quote! {
				#[inline]
				pub fn $(ctx.func("serialize_fixed"))($(super::param(&ser)): &$this, output: &mut $(rust::import(module, "FixedOutput"))) -> $result<()> {
					$ser
				}
			}),
			define("deserialize_fixed", quote! {
				#[inline]
				pub fn $(ctx.func("deserialize_fixed"))(input: &mut $(rust::import(module, "FixedInput"))) -> $result<$this> {
					$de
				}
			}),
		])
	}

	/// If nothing is required of the output or input of a type.
	fn plain(&self, ty: TypeId) -> bool {
		let direction = match self.mode {
			Mode::Decode => Direction::Input,
			_ => Direction::Output,
		};
		!self.ctx.core.names.requires(ty, direction)
	}

	/// A short record made of its parts.
	fn build(
		&mut self,
		called: &Called<'_>,
		mut read: impl FnMut(&mut Self, &Called<'_>) -> Result<rust::Tokens>,
	) -> Result<rust::Tokens> {
		let parts = short(&self.rt, called.ty, called.codec).unwrap_or_default();
		let mut fields = Vec::with_capacity(parts.len());
		for Part { name, ty, nominal, codec } in &parts {
			let value = read(self, &Called {
				ty: *ty,
				nominal: *nominal,
				codec,
				args: &[],
			})?;
			let var = VarId(u32::MAX - fields.len() as u32);
			let ty = IrType::Pds(nominal.unwrap_or(*ty));
			fields.push((name.clone(), var, Val { tokens: value, ty, is_ref: false }));
		}
		let record = fields.iter().map(|(name, var, _)| (name.clone(), IrExpr::Var(*var))).collect();
		for (_, var, value) in fields {
			self.inlined.insert(var, value);
		}
		let built = self.emit_expr(&IrExpr::Construct {
			ty: called.ty,
			kind: ConstructKind::Record(record),
		})?;
		self.as_owned(built)
	}

	/// Records of a few scalars are read and written where they are used.
	pub(super) fn emit_short(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
	) -> Result<Option<usize>> {
		match &blk.stmts[i] {
			Stmt::Do(Op::CallEncode { ty, codec, val, args })
				if args.is_empty()
					&& self.plain(*ty)
					&& let IrExpr::Coerce { val: of, ty: to } = val
					&& matches!(of.as_ref(), IrExpr::RecordField { base, .. } if matches!(base.as_ref(), IrExpr::SelfVal))
					&& self.ctx.core.types.nominal(*to).is_none()
					&& let Some(parts) = short(&self.rt, *ty, codec) =>
			{
				self.write_short(&parts, val, out)?;
			}
			Stmt::Let {
				var,
				name,
				ty: as_ty,
				op: Op::CallDecode { ty, nominal: None, codec, args },
			} if args.is_empty()
				&& self.plain(*ty)
				&& matches!(&blk.ret, IrExpr::Construct { kind: ConstructKind::Record(_), .. })
				&& short(&self.rt, *ty, codec).is_some() =>
			{
				let called = Called { ty: *ty, nominal: None, codec, args };
				let value = self.read_short(&called)?;
				let ident = self.declare(name);
				self.bind(*var, ident.clone(), as_ty.clone(), false);
				out.push(layout::assign(quote!(let $ident), value, 1, quote!(;)));
			}
			_ => return Ok(None),
		}
		Ok(Some(1))
	}

	fn write_short(&mut self, parts: &[Part], val: &IrExpr, out: &mut Vec<rust::Tokens>) -> Result<()> {
		for part in parts {
			let val = part.of(val);
			if let Some(parts) = short(&self.rt, part.ty, part.codec) {
				self.write_short(&parts, &val, out)?;
				continue;
			}
			let (stmts, call) = self.emit_call_encode(part.ty, part.codec, &val, &[])?;
			out.extend(stmts);
			out.extend(call.map(|call| quote!($call;)));
		}
		Ok(())
	}

	fn read_short(&mut self, called: &Called<'_>) -> Result<rust::Tokens> {
		if short(&self.rt, called.ty, called.codec).is_some() {
			return self.build(called, |em, part| em.read_short(part));
		}
		if self.fixed {
			return self.read_fixed(called, false);
		}
		let io = self.io_ident.clone();
		let call = self.decode_call(called, quote!($io))?;
		Ok(quote!($call?))
	}
}

fn method(number: &FixedScalar) -> &'static str {
	match (number.scalar, number.endian) {
		(Scalar::Bool, _) => "bool",
		(_, Endian::Be) => "be",
		(_, Endian::Le) => "le",
	}
}
