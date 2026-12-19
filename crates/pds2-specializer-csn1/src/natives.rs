use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds_bits_runtime::csn1;
use pds2_core::ast::Ident;
use pds2_core::generator::layout;
use pds2_core::hir::TypeId;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val, bits_of, int_of, signed, width};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::reflect::{list_of, use_of};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, Embed, FunctionCodegen, LowerCx, Names, StructCodegen, TsCx,
	NativeLayout, Scalar, SlotVisitor, VALUE, construct_vec, list_value, specialization_use, vec_of_value,
	visit_specialization, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx, TsDefault, TsWireCodec,
};

use crate::pattern::{Pattern, pattern_arg, prefix_free, size_arg};
use crate::wire::{Encoder, Encoding, Input, Output, choose, read, skip};

pub fn runtime(item: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds::bits::csn1", item)))
}

pub fn invalid(error: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {}).into())
}

pub fn no_view(ctx: &RustCx) -> Result<()> {
	ensure!(!ctx.view, "CSN.1 natives have no views");
	Ok(())
}

fn unit_value(cx: &Elaborator, id: TypeId, value: &Expr) -> Result<Construction> {
	match value {
		Expr::Record(fields) if fields.is_empty() => Ok(Construction::Record(vec![])),
		v => bail!(
			"{} carries no data, write it as `()`, got {}",
			cx.name(id),
			describe(v)
		),
	}
}

pub struct Uint;

pub(crate) struct UintShape {
	pub(crate) size: u32,
	pub(crate) scalar: Scalar,
}

pub(crate) fn uint_shape(native: &mir::NativeType) -> Result<UintShape> {
	let size = size_arg(native, "size")?;
	let scalar = native
		.scalar
		.as_ref()
		.and_then(|s| Scalar::parse(s.as_str()))
		.ok_or_else(|| anyhow!("uint needs `@scalar` of an integer or bool"))?;
	let max = match scalar {
		Scalar::Bool => 1,
		Scalar::F32 | Scalar::F64 | Scalar::String | Scalar::Bytes => {
			bail!("uint can't hold a {scalar:?}")
		}
		s => width(s).expect("integer scalar"),
	};
	ensure!(
		(1..=max as usize).contains(&size),
		"uint of {size} bits doesn't fit {scalar:?}"
	);
	Ok(UintShape {
		size: size as u32,
		scalar,
	})
}

fn prim(s: Scalar) -> &'static str {
	match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::Bool => "bool",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		Scalar::String => "String",
		Scalar::Bytes => "Vec<u8>",
	}
}

pub(crate) fn uint_range(shape: &UintShape) -> (i128, i128) {
	let size = shape.size;
	if signed(shape.scalar) {
		(-(1i128 << (size - 1)), (1i128 << (size - 1)) - 1)
	} else {
		(0, (1i128 << size) - 1)
	}
}

impl AstHir for Uint {}

impl NativeLayout for Uint {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Uint {
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Uint {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Uint {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let shape = uint_shape(ctx.core.native)?;
		let ty = prim(shape.scalar);
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $ty;
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let shape = uint_shape(ctx.core.native)?;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let n = &shape.size.to_string();
		let ty = prim(shape.scalar);
		let fits = match shape.scalar {
			Scalar::Bool => true,
			s => Some(shape.size) == width(s),
		};
		let (lo, hi) = uint_range(&shape);
		let out_of_range = &ctx.core.thrown("ValueOutOfRange")?;
		let check = (!fits).then(|| {
			quote! {
				if !($(lo.to_string())..=$(hi.to_string())).contains(&(*_0 as i128)) {
					return Err($out_of_range {}.into());
				}
			}
		});
		let mask = format!("{:#x}", bits_of(-1, shape.size));
		let (write, read) = match shape.scalar {
			Scalar::Bool => (
				quote!(output.write(u64::from(*_0), 1);),
				quote!(Ok(input.read(1)? == 1)),
			),
			s if signed(s) => {
				let shift = &(64 - shape.size).to_string();
				(
					quote!(output.write(*_0 as i64 as u64 & $(&mask), $n);),
					quote!(Ok((((input.read($n)? << $shift) as i64) >> $shift) as $ty)),
				)
			}
			_ => (
				quote!(output.write(*_0 as u64, $n);),
				quote!(Ok(input.read($n)? as $ty)),
			),
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$check
				$write
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				$read
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$n
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Uint {
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Uint {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Uint {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let shape = uint_shape(ctx.core.native)?;
		let ty = match shape.scalar {
			Scalar::Bool => "boolean",
			Scalar::U64 | Scalar::I64 => "bigint",
			_ => "number",
		};
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $ty;
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let shape = uint_shape(ctx.core.native)?;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let n = &shape.size.to_string();
		let (lo, hi) = uint_range(&shape);
		let (check, write, read) = match shape.scalar {
			Scalar::Bool => (
				quote!(),
				quote!(output.write_bit(_0);),
				quote!(return input.read_bit();),
			),
			Scalar::U64 => {
				let fits = shape.size == 64;
				let check = if fits {
					quote!(if (_0 < 0n || _0 > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); })
				} else {
					quote!(if (_0 < 0n || _0 > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); })
				};
				(
					check,
					quote!(output.write_u64(_0, $n);),
					quote!(return input.read_u64($n);),
				)
			}
			Scalar::I64 => {
				let check = quote!(if (_0 < $(format!("{lo}n")) || _0 > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
				(
					check,
					quote!(output.write_u64(BigInt.asUintN($n, _0), $n);),
					quote!(return BigInt.asIntN($n, input.read_u64($n));),
				)
			}
			s if signed(s) => {
				let check = quote!(if (_0 < $(lo.to_string()) || _0 > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
				let (write, read) = if shape.size == 32 {
					(
						quote!(output.write(_0 >>> 0, 32);),
						quote!(return input.read(32) | 0;),
					)
				} else {
					let mask = format!("{:#x}", bits_of(-1, shape.size));
					let sign = format!("{:#x}", 1u64 << (shape.size - 1));
					let full = format!("{:#x}", 1u64 << shape.size);
					(
						quote!(output.write(_0 & $mask, $n);),
						quote! {
							const raw = input.read($n);
							return raw >= $sign ? raw - $full : raw;
						},
					)
				};
				(check, write, read)
			}
			_ => {
				let check = quote!(if (_0 < 0 || _0 > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange")?, "Error"))(); });
				(
					check,
					quote!(output.write(_0, $n);),
					quote!(return input.read($n);),
				)
			}
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$check
				$write
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$read
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $n;
			}
		})
	}
}

impl Encoder for Uint {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		uint_shape(native).map_or(0, |s| s.size as usize)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let shape = uint_shape(v.native)?;
		let e = Expr::Construct(v.id, v.c.clone());
		let n = int_of(&e).ok_or_else(|| anyhow!("{} is not a number", describe(&e)))?;
		let (lo, hi) = uint_range(&shape);
		ensure!(
			(lo..=hi).contains(&n),
			"{n} doesn't fit the {} bits of {}",
			shape.size,
			cx.name(v.id)
		);
		out.write(bits_of(n, shape.size), shape.size);
		Ok(())
	}
	fn decode(&self, _cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let shape = uint_shape(t.native)?;
		let raw = read(input, shape.size)?;
		Ok(Construction::Literal(match shape.scalar {
			Scalar::Bool => Value::Bool(raw != 0),
			s if signed(s) && raw >> (shape.size - 1) == 1 => {
				Value::Signed(i128::from(raw) - (1i128 << shape.size))
			}
			_ => Value::Signed(i128::from(raw)),
		}))
	}
}

pub struct Optional;

fn optional_patterns(native: &mir::NativeType) -> Result<(Pattern, Pattern)> {
	let present = pattern_arg(native, "present")?;
	let absent = pattern_arg(native, "absent")?;
	prefix_free(&[
		(&Ident::new("present"), &present),
		(&Ident::new("absent"), &absent),
	])?;
	Ok((present, absent))
}

impl AstHir for Optional {}

impl NativeLayout for Optional {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Boxable(BoxCost::Low), v);
	}
}

impl ValueModel for Optional {
	fn construct(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		if matches!(value, Expr::Const(Value::UnionDescriminator(n)) if n.as_str() == "none") {
			return Ok(Construction::Variant(Ident::new("none"), vec![]));
		}
		let inner = use_of(native, VALUE)?.target;
		Ok(Construction::Wrap(Box::new(
			cx.coerce(value.clone(), inner)?,
		)))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Optional {
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		let value = specialization_use(native, VALUE)?.target;
		Some(quote!(Option<$(names.slot_ty(id, &Ident::new(VALUE), value))>))
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let Construction::Wrap(inner) = c else {
			return Ok(quote!(None));
		};
		let value = cx
			.names
			.slot_new(id, &Ident::new(VALUE), (cx.lower)(inner)?);
		Ok(quote!(Some($value)))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Optional {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Optional {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		optional_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("optional value type")?;
		let value = value_use.target;
		let slot = Ident::new(VALUE);
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = Option<$(ctx.core.slot_ty(&slot, value))>;
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let (present, absent) = optional_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("optional value type")?;
		let value = value_use.target;
		let slot = Ident::new(VALUE);
		let read_value = ctx.core.slot_new(&slot, quote!($(ctx.deserialize_call(value_use))?));
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let (p, a) = (&present.literal(), &absent.literal());
		let write = &present.writer();
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				match _0 {
					Some(v) => {
						$write(output, $p);
						$(ctx.core.names.serialize(value))(v, output)
					}
					None => {
						$write(output, $a);
						Ok(())
					}
				}
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				Ok(match $(present.chooser())(input, &[$p, $a])? {
					0 => Some($read_value),
					_ => None,
				})
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				match _0 {
					Some(v) => $(present.len().to_string()) + $(ctx.core.names.sized(value, quote!(v))),
					None => $(absent.len().to_string()),
				}
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Optional {
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		let value = specialization_use(native, VALUE)?.target;
		Some(quote!($(names.slot_ty(id, &Ident::new(VALUE), value)) | null))
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let Construction::Wrap(inner) = c else {
			return Ok(quote!(null));
		};
		Ok(cx.names.slot_new(id, &Ident::new(VALUE), (cx.lower)(inner)?))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Optional {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Optional {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		optional_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("optional value type")?;
		let value = value_use.target;
		let slot = Ident::new(VALUE);
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(ctx.core.slot_ty(&slot, value)) | null;
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let (present, absent) = optional_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("optional value type")?;
		let value = value_use.target;
		let slot = Ident::new(VALUE);
		let read_value = ctx.core.slot_new(&slot, ctx.deserialize_call(value_use));
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let (p, a) = (&present.ts_literal(), &absent.ts_literal());
		let write = &present.ts_writer(ctx);
		let choose = &present.ts_chooser(ctx);
		let v_ref = if ctx.core.boxed(&slot) {
			quote!(_0.value)
		} else {
			quote!(_0)
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				if (_0 !== null) {
					$write(output, $p);
					$(ctx.core.names.serialize(value))($(&v_ref), output);
				} else {
					$write(output, $a);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				return $choose(input, [$p, $a]) === 0 ? $read_value : null;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return _0 !== null ? $(present.len().to_string()) + $(ctx.core.names.sized(value, quote!($v_ref))) : $(absent.len().to_string());
			}
		})
	}
}

impl Encoder for Optional {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		let Ok((present, absent)) = optional_patterns(native) else {
			return 0;
		};
		let value = specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target));
		absent.len().min(present.len() + value)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let (present, absent) = optional_patterns(v.native)?;
		match v.c {
			Construction::Wrap(inner) => {
				present.write(out);
				cx.encode_use(use_of(v.native, VALUE)?, inner, &v.scope(), out)
			}
			_ => {
				absent.write(out);
				Ok(())
			}
		}
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let (present, absent) = optional_patterns(t.native)?;
		Ok(match choose(input, &[&present, &absent])? {
			0 => Construction::Wrap(Box::new(cx.decode_use(
				use_of(t.native, VALUE)?,
				&t.scope(),
				input,
			)?)),
			_ => Construction::Variant(Ident::new("none"), vec![]),
		})
	}
}

pub struct Repeated;

fn repeated_patterns(native: &mir::NativeType) -> Result<(Pattern, Pattern)> {
	let more = pattern_arg(native, "more")?;
	let end = pattern_arg(native, "end")?;
	prefix_free(&[(&Ident::new("more"), &more), (&Ident::new("end"), &end)])?;
	Ok((more, end))
}

impl AstHir for Repeated {}

impl NativeLayout for Repeated {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Indirect, v);
	}
}

impl ValueModel for Repeated {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		list_value(cx, id, native, value)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Repeated {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		vec_of_value(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		construct_vec(cx, c)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Repeated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Repeated {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		repeated_patterns(ctx.core.native)?;
		ctx.core
			.specialization_use(VALUE)
			.context("repeated value type")?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $(vec_of_value(ctx.core.native, ctx.core.names).context("repeated type")?);
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let (more, end) = repeated_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("repeated value type")?;
		let value = value_use.target;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let (m, e) = (&more.literal(), &end.literal());
		let write = &more.writer();
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				for v in _0.iter() {
					$write(output, $m);
					$(ctx.core.names.serialize(value))(v, output)?;
				}
				$write(output, $e);
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				let mut out = Vec::new();
				while $(more.chooser())(input, &[$m, $e])? == 0 {
					out.push($(ctx.deserialize_call(value_use))?);
				}
				Ok(out)
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				let mut n = $(end.len().to_string());
				for v in _0.iter() {
					n += $(more.len().to_string()) + $(ctx.core.names.sized(value, quote!(v)));
				}
				n
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Repeated {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		let value = specialization_use(native, VALUE)?.target;
		Some(quote!(($(names.ty(value)))[]))
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let items = list_of(c)?
			.iter()
			.map(|e| (cx.lower)(e))
			.collect::<Result<Vec<_>>>()?;
		Ok(layout::array("[", items))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Repeated {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Repeated {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		repeated_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("repeated value type")?;
		let value = value_use.target;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = ($(ctx.core.names.ty(value)))[];
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let (more, end) = repeated_patterns(ctx.core.native)?;
		let value_use = ctx
			.core
			.specialization_use(VALUE)
			.context("repeated value type")?;
		let value = value_use.target;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let (m, e) = (&more.ts_literal(), &end.ts_literal());
		let write = &more.ts_writer(ctx);
		let choose = &more.ts_chooser(ctx);
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				for (const v of _0) {
					$write(output, $m);
					$(ctx.core.names.serialize(value))(v, output);
				}
				$write(output, $e);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				const out: Ty = [];
				while ($choose(input, [$m, $e]) === 0) {
					out.push($(ctx.deserialize_call(value_use)));
				}
				return out;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				let n = $(end.len().to_string());
				for (const v of _0) {
					n += $(more.len().to_string()) + $(ctx.core.names.sized(value, quote!(v)));
				}
				return n;
			}
		})
	}
}

impl Encoder for Repeated {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		repeated_patterns(native).map_or(0, |(_, end)| end.len())
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let (more, end) = repeated_patterns(v.native)?;
		let value = use_of(v.native, VALUE)?;
		for (i, item) in list_of(v.c)?.iter().enumerate() {
			more.write(out);
			cx.encode_use(value, item, &v.scope(), out)
				.with_context(|| format!("item {i}"))?;
		}
		end.write(out);
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let (more, end) = repeated_patterns(t.native)?;
		let value = use_of(t.native, VALUE)?;
		let mut items = Vec::new();
		while choose(input, &[&more, &end])? == 0 {
			let item = cx
				.decode_use(value, &t.scope(), input)
				.with_context(|| format!("item {}", items.len()))?;
			items.push(item);
		}
		Ok(Construction::List(items))
	}
}

pub struct Fixed;

impl AstHir for Fixed {}

impl NativeLayout for Fixed {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl ValueModel for Fixed {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		unit_value(cx, id, value)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Fixed {
	fn construct(
		&self,
		_cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		_c: &Construction,
	) -> Result<rust::Tokens> {
		Ok(quote!(()))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Fixed {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Fixed {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		pattern_arg(ctx.core.native, "bits")?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = ();
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let bits = pattern_arg(ctx.core.native, "bits")?;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let p = &bits.literal();
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(bits.writer())(output, $p);
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				if $(bits.acceptor())(input, $p)? {
					Ok(())
				} else {
					Err($(ctx.core.thrown("FixedBitsMismatch")?) {}.into())
				}
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(bits.len().to_string())
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Fixed {
	fn construct(
		&self,
		_cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		_c: &Construction,
	) -> Result<js::Tokens> {
		Ok(quote!(null))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Fixed {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Fixed {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		pattern_arg(ctx.core.native, "bits")?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = null;
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let bits = pattern_arg(ctx.core.native, "bits")?;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let p = &bits.ts_literal();
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(bits.ts_writer(ctx))(output, $p);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				if ($(bits.ts_acceptor(ctx))(input, $p)) {
					return null;
				}
				throw new $(ctx.core.names.item(ctx.core.thrown_id("FixedBitsMismatch")?, "Error"))();
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $(bits.len().to_string());
			}
		})
	}
}

impl Encoder for Fixed {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		pattern_arg(native, "bits").map_or(0, |b| b.len())
	}
	fn encode(&self, _cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		pattern_arg(v.native, "bits")?.write(out);
		Ok(())
	}
	fn decode(&self, _cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		choose(input, &[&pattern_arg(t.native, "bits")?])?;
		Ok(Construction::Record(vec![]))
	}
}

pub struct Spare;

impl AstHir for Spare {}

impl NativeLayout for Spare {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl ValueModel for Spare {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		unit_value(cx, id, value)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Spare {
	fn construct(
		&self,
		_cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		_c: &Construction,
	) -> Result<rust::Tokens> {
		Ok(quote!(()))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Spare {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Spare {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		size_arg(ctx.core.native, "size")?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = ();
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let size = &size_arg(ctx.core.native, "size")?.to_string();
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(runtime("write_zeros"))(output, $size);
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				Ok(input.skip($size)?)
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Spare {
	fn construct(
		&self,
		_cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		_c: &Construction,
	) -> Result<js::Tokens> {
		Ok(quote!(null))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Spare {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Spare {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		size_arg(ctx.core.native, "size")?;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = null;
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let size = &size_arg(ctx.core.native, "size")?.to_string();
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let bits_mod = &ctx.core.runtime("bits");
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$bits_mod.csn1.write_zeros(output, $size);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				input.skip($size);
				return null;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $size;
			}
		})
	}
}

impl Encoder for Spare {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		size_arg(native, "size").unwrap_or(0)
	}
	fn encode(&self, _cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		csn1::write_zeros(out, size_arg(v.native, "size")?);
		Ok(())
	}
	fn decode(&self, _cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		skip(input, size_arg(t.native, "size")?)?;
		Ok(Construction::Record(vec![]))
	}
}

pub struct Padded;

fn padded_octets(native: &mir::NativeType) -> Result<Option<usize>> {
	match native
		.const_args
		.iter()
		.any(|(n, _)| n.as_str() == "octets")
	{
		true => size_arg(native, "octets").map(Some),
		false => Ok(None),
	}
}

impl AstHir for Padded {}

impl NativeLayout for Padded {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Fixed, v);
	}
}

impl ValueModel for Padded {
	fn construct(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let inner = use_of(native, VALUE)?.target;
		Ok(Construction::Wrap(Box::new(
			cx.coerce(value.clone(), inner)?,
		)))
	}
	fn unwrap_type(
		&self,
		_cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
	) -> Option<TypeId> {
		use_of(native, VALUE).ok().map(|u| u.target)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Padded {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		Some(names.ty(specialization_use(native, VALUE)?.target))
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let Construction::Wrap(inner) = c else {
			bail!("padded is constructed from its value, got {c:?}");
		};
		(cx.lower)(inner)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Padded {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Padded {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		padded_octets(ctx.core.native)?;
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $(ctx.core.names.ty(value));
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let octets = padded_octets(ctx.core.native)?;
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let read_value = ctx.deserialize_call(value_use);
		let (serialize, deserialize, size_of) = match octets {
			None => (
				quote! {
					$(ctx.core.names.serialize(value))(_0, output)?;
					$(runtime("write_padding"))(output);
					Ok(())
				},
				quote! {
					let v = $read_value?;
					$(runtime("skip_padding"))(input);
					Ok(v)
				},
				quote!($(ctx.core.names.sized(value, quote!(_0))).next_multiple_of(8)),
			),
			Some(octets) => {
				let bits = &(octets * 8).to_string();
				(
					quote! {
						let end = output.len() + $bits;
						$(ctx.core.names.serialize(value))(_0, output)?;
						if output.len() > end {
							return Err($(invalid("ExceedsFixedSize")));
						}
						$(runtime("write_padding_to"))(output, end);
						Ok(())
					},
					quote! {
						let input = &mut input.take($bits)?;
						$read_value
					},
					quote!($bits),
				)
			}
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$serialize
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				$deserialize
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size_of
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Padded {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		Some(names.ty(specialization_use(native, VALUE)?.target))
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let Construction::Wrap(inner) = c else {
			bail!("padded is constructed from its value, got {c:?}");
		};
		(cx.lower)(inner)
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Padded {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Padded {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		padded_octets(ctx.core.native)?;
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(ctx.core.names.ty(value));
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let octets = padded_octets(ctx.core.native)?;
		if octets.is_some() {
			ctx.own_io(pds2_core::specializer::Direction::Input)?;
		}
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("errors");
		let bits_mod = &ctx.core.runtime("bits");
		let read_value = ctx.deserialize_call(value_use);
		let (serialize, deserialize, size_of) = match octets {
			None => (
				quote! {
					$(ctx.core.names.serialize(value))(_0, output);
					$bits_mod.csn1.write_padding(output);
				},
				quote! {
					const v = $read_value;
					$bits_mod.csn1.skip_padding(input);
					return v;
				},
				quote!(Math.ceil($(ctx.core.names.sized(value, quote!(_0))) / 8) * 8),
			),
			Some(octets) => {
				let bits = &(octets * 8).to_string();
				(
					quote! {
						const end = output.length + $bits;
						$(ctx.core.names.serialize(value))(_0, output);
						if (output.length > end) {
							throw new $perror.ExceedsFixedSize.Error();
						}
						$bits_mod.csn1.write_padding_to(output, end);
					},
					quote! {
						const sub = input.take($bits);
						return $(ctx.deserialize_from(value_use, quote!(sub)));
					},
					quote!($bits),
				)
			}
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$serialize
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$deserialize
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $size_of;
			}
		})
	}
}

impl Encoder for Padded {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		match padded_octets(native) {
			Ok(Some(octets)) => octets * 8,
			_ => specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target)),
		}
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let Construction::Wrap(inner) = v.c else {
			bail!("{} is constructed from its value", cx.name(v.id));
		};
		let value = use_of(v.native, VALUE)?;
		match padded_octets(v.native)? {
			None => {
				cx.encode_use(value, inner, &v.scope(), out)?;
				csn1::write_padding(out);
			}
			Some(octets) => {
				let start = out.len();
				cx.encode_use(value, inner, &v.scope(), out)?;
				ensure!(
					out.len() - start <= octets * 8,
					"{} takes {} bits, more than its {octets} octets",
					cx.name(v.id),
					out.len() - start
				);
				csn1::write_padding_to(out, start + octets * 8);
			}
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let value = use_of(t.native, VALUE)?;
		let inner = match padded_octets(t.native)? {
			None => {
				let inner = cx.decode_use(value, &t.scope(), input)?;
				input.rest();
				inner
			}
			Some(octets) => {
				let at = input.position();
				let sub = input.take(octets * 8).map_err(|_| {
					anyhow!(
						"bit {at}: {octets} octets needed, {} bits left",
						input.remaining()
					)
				})?;
				cx.decode_use(value, &t.scope(), &sub)?
			}
		};
		Ok(Construction::Wrap(Box::new(inner)))
	}
}
