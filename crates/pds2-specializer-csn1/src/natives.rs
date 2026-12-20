#[cfg(not(prefer_ir))]
use anyhow::Context as _;
use anyhow::{Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::lang::{Rust, rust};
#[cfg(not(prefer_ir))]
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{in_range, int, int_bin, int_cmp, unit};
use pds2_core::codec::{
	Block, CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IntRange, IrConst,
	IrExpr, IrPattern, IrType, LoweringCx, MirScope, Op, SizeCx,
};
use pds2_core::hir::TypeId;
#[cfg(not(prefer_ir))]
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::eval::bits_of;
use pds2_core::specializer::eval::{signed, width};
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, BoxCost, Scalar, VALUE, specialization_use};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
	TsDefault, TsWireCodec,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::pattern::{Pattern, pattern_arg, prefix_free, size_arg};

#[cfg(not(prefer_ir))]
pub fn runtime(item: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds::bits::csn1", item)))
}

#[cfg(not(prefer_ir))]
pub fn invalid(error: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {}).into())
}

#[cfg(not(prefer_ir))]
pub fn no_view(ctx: &RustCx) -> Result<()> {
	ensure!(!ctx.view, "CSN.1 natives have no views");
	Ok(())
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

#[cfg(not(prefer_ir))]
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

impl StructLowering for Uint {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let shape = uint_shape(env.native)?;
		let ty = if shape.scalar == Scalar::Bool {
			Type::bool()
		} else {
			let (lo, hi) = uint_range(&shape);
			Type::int(shape.scalar, Some(IntRange::new(lo, hi)))
		};
		Ok(StructIr::alias(ty).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Uint);
pds2_core::delegate_lean_struct_ir!(Uint);
pds2_core::delegate_rust_struct_ir!(Uint);
pds2_core::delegate_ts_struct_ir!(Uint);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Uint);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Uint {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Uint {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Uint);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Uint {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Uint {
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

impl StructLowering for Optional {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			optional_patterns(env.native)?;
		}
		let value = use_of(env.native, VALUE)?.target;
		Ok(StructIr::alias(Type::option(Type::ref_boxable(
			value,
			Ident::new(VALUE),
			BoxCost::Low,
		)))
		.with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Optional);
pds2_core::delegate_value_model_ir!(Optional);
pds2_core::delegate_lean_struct_ir!(Optional);
pds2_core::delegate_rust_struct_ir!(Optional);
pds2_core::delegate_ts_struct_ir!(Optional);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Optional);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Optional {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Optional {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Optional);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Optional {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Optional {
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

pub struct Repeated;

fn repeated_patterns(native: &mir::NativeType) -> Result<(Pattern, Pattern)> {
	let more = pattern_arg(native, "more")?;
	let end = pattern_arg(native, "end")?;
	prefix_free(&[(&Ident::new("more"), &more), (&Ident::new("end"), &end)])?;
	Ok((more, end))
}

impl AstHir for Repeated {}

impl StructLowering for Repeated {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			repeated_patterns(env.native)?;
		}
		let elem = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::seq(Type::ref_indirect(elem, Some(Ident::new(VALUE)))))
				.with_supports_view(false),
		)
	}
}

pds2_core::delegate_layout_ir!(Repeated);
pds2_core::delegate_value_model_ir!(Repeated);
pds2_core::delegate_lean_struct_ir!(Repeated);
pds2_core::delegate_rust_struct_ir!(Repeated);
pds2_core::delegate_ts_struct_ir!(Repeated);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Repeated);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Repeated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Repeated {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Repeated);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Repeated {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Repeated {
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

pub struct Fixed;

impl AstHir for Fixed {}

impl StructLowering for Fixed {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			pattern_arg(env.native, "bits")?;
		}
		Ok(StructIr::alias(Type::unit()).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Fixed);
pds2_core::delegate_value_model_ir!(Fixed);
pds2_core::delegate_lean_struct_ir!(Fixed);
pds2_core::delegate_rust_struct_ir!(Fixed);
pds2_core::delegate_ts_struct_ir!(Fixed);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Fixed);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Fixed {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Fixed {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Fixed);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Fixed {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Fixed {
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

pub struct Spare;

impl AstHir for Spare {}

impl StructLowering for Spare {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			size_arg(env.native, "size")?;
		}
		Ok(StructIr::alias(Type::unit()).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Spare);
pds2_core::delegate_value_model_ir!(Spare);
pds2_core::delegate_lean_struct_ir!(Spare);
pds2_core::delegate_rust_struct_ir!(Spare);
pds2_core::delegate_ts_struct_ir!(Spare);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Spare);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Spare {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Spare {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Spare);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Spare {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Spare {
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

impl StructLowering for Padded {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			padded_octets(env.native)?;
		}
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

pds2_core::delegate_layout_ir!(Padded);
pds2_core::delegate_value_model_ir!(Padded);
pds2_core::delegate_lean_struct_ir!(Padded);
pds2_core::delegate_rust_struct_ir!(Padded);
pds2_core::delegate_ts_struct_ir!(Padded);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Padded);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Padded {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Padded {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Padded);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Padded {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Padded {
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

impl CodecLowering for Uint {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		uint_shape(native).map_or(0, |s| s.size as usize)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let shape = uint_shape(cx.native)?;
		let (lo, hi) = uint_range(&shape);
		let mut enc = cx.block();
		let n = enc.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(IrExpr::SelfVal)));
		let range_err = match cx.thrown_id("ValueOutOfRange") {
			Ok(ty) => CodecError::Thrown {
				ty,
				value: None,
				context: Some(format!(
					"value doesn't fit the {} bits of {}",
					shape.size,
					cx.name(cx.id)
				)),
			},
			Err(_) => CodecError::runtime_ctx(
				"IntegerOverflow",
				format!(
					"value doesn't fit the {} bits of {}",
					shape.size,
					cx.name(cx.id)
				),
			),
		};
		enc.guard(in_range(n.clone(), lo, hi), range_err);
		enc.do_(Op::WriteBits {
			val: n,
			count: int(i128::from(shape.size)),
		});

		let mut dec = cx.block();
		let raw = dec.let_("raw", IrType::INT, Op::ReadBits(int(i128::from(shape.size))));
		let ret = match shape.scalar {
			Scalar::Bool => IrExpr::BoolVal {
				ty: cx.id,
				val: Box::new(int_cmp(CmpOp::Ne, raw, int(0))),
			},
			s if signed(s) => IrExpr::Number {
				ty: cx.id,
				val: Box::new(IrExpr::SignExtend {
					val: Box::new(raw),
					bits: shape.size,
				}),
			},
			_ => IrExpr::Number {
				ty: cx.id,
				val: Box::new(raw),
			},
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Optional {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		let Ok((present, absent)) = optional_patterns(native) else {
			return 0;
		};
		let value = specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target));
		absent.len().min(present.len() + value)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let (present, absent) = optional_patterns(cx.native)?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let inner_v = cx.fresh_var();
		let mut some_blk = enc.sub();
		some_blk.do_(Op::WriteBitPattern(present.to_ir()));
		cx.encode_use(&mut some_blk, value, IrExpr::Var(inner_v), &enc_scope)?;
		let mut none_blk = enc.sub();
		none_blk.do_(Op::WriteBitPattern(absent.to_ir()));
		enc.do_(Op::Match {
			scrutinee: IrExpr::SelfVal,
			arms: vec![
				(
					IrPattern::Wrap(Box::new(IrPattern::Bind(inner_v, IrType::Pds(value.target)))),
					some_blk.finish_unit(),
				),
				(IrPattern::Wildcard, none_blk.finish_unit()),
			],
		});

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let chosen = dec.let_(
			"chosen",
			IrType::INT,
			Op::ChooseBitPattern(vec![present.to_ir(), absent.to_ir()]),
		);
		let mut then_blk = dec.sub();
		let inner = cx.decode_use(&mut then_blk, "inner", value, &dec_scope)?;
		let ret = dec.let_(
			"opt",
			IrType::Pds(cx.id),
			Op::If {
				cond: int_cmp(CmpOp::Eq, chosen, int(0)),
				then_blk: then_blk.finish(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Wrap(Box::new(inner)),
				}),
				else_blk: Block::ret(IrExpr::Construct {
					ty: cx.id,
					kind: ConstructKind::Variant(Ident::new("none"), vec![]),
				}),
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Repeated {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		repeated_patterns(native).map_or(0, |(_, end)| end.len())
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let (more, end) = repeated_patterns(cx.native)?;
		let value = cx.specialization_use(VALUE)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		enc.for_each(
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
			"item",
			IrType::Pds(value.target),
			|b, item, _| {
				b.do_(Op::WriteBitPattern(more.to_ir()));
				cx.encode_use(b, value, item, &enc_scope)
			},
		)?;
		enc.do_(Op::WriteBitPattern(end.to_ir()));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let items = dec.let_mut(
			"items",
			IrType::List(Box::new(IrType::Pds(value.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(value.target))),
		);
		let mut loop_blk = dec.sub();
		let chosen = loop_blk.let_(
			"chosen",
			IrType::INT,
			Op::ChooseBitPattern(vec![more.to_ir(), end.to_ir()]),
		);
		loop_blk.if_then(int_cmp(CmpOp::Ne, chosen, int(0)), |b| {
			b.break_(unit());
			Ok(())
		})?;
		let item = cx.decode_use(&mut loop_blk, "item", value, &dec_scope)?;
		loop_blk.assign(
			items,
			IrExpr::ListPush {
				list: Box::new(IrExpr::Var(items)),
				item: Box::new(item),
			},
		);
		dec.do_(Op::Loop {
			body: loop_blk.finish_unit(),
		});
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(items))),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Fixed {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		pattern_arg(native, "bits").map_or(0, |b| b.len())
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let bits = pattern_arg(cx.native, "bits")?;
		let mut enc = cx.block();
		enc.do_(Op::WriteBitPattern(bits.to_ir()));
		let mut dec = cx.block();
		if let Ok(mismatch) = cx.thrown_id("FixedBitsMismatch") {
			let mut try_blk = dec.sub();
			try_blk.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
			dec.do_(Op::MapErr {
				body: try_blk.finish_unit(),
				match_runtime: "NoArmMatched",
				new_err: CodecError::thrown_unit(mismatch),
			});
		} else {
			dec.do_(Op::ChooseBitPattern(vec![bits.to_ir()]));
		}
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(vec![]),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Spare {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		size_arg(native, "size").unwrap_or(0)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let size = size_arg(cx.native, "size")?;
		let mut enc = cx.block();
		enc.do_(Op::WriteZeroBits(int(size as i128)));
		let mut dec = cx.block();
		dec.do_(Op::SkipBits(int(size as i128)));
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(vec![]),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Padded {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		match padded_octets(native) {
			Ok(Some(octets)) => octets * 8,
			_ => specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target)),
		}
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let octets = padded_octets(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		match octets {
			None => {
				cx.encode_use(
					&mut enc,
					value,
					IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
					&enc_scope,
				)?;
				enc.do_(Op::WriteCsn1Padding { extra_bits: None });
			}
			Some(n) => {
				let limit = (n * 8) as i128;
				let mut inner_blk = enc.sub();
				cx.encode_use(
					&mut inner_blk,
					value,
					IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
					&enc_scope,
				)?;
				let written = enc.let_(
					"written",
					IrType::INT,
					Op::MeasureWriteLen {
						body: inner_blk.finish_unit(),
					},
				);
				enc.guard(
					int_cmp(CmpOp::Le, written.clone(), int(limit)),
					CodecError::runtime_ctx(
						"ExceedsFixedSize",
						format!("{} takes more bits than its {n} octets", cx.name(cx.id)),
					),
				);
				enc.do_(Op::WriteCsn1Padding {
					extra_bits: Some(int_bin(IntBinOp::Sub, int(limit), written)),
				});
			}
		}

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let inner = match octets {
			None => {
				let v = cx.decode_use(&mut dec, "inner", value, &dec_scope)?;
				dec.do_(Op::ReadRestBits);
				v
			}
			Some(n) => {
				let mut sub = dec.sub();
				let v = cx.decode_use(&mut sub, "inner", value, &dec_scope)?;
				dec.let_(
					"inner",
					IrType::Pds(value.target),
					Op::SubInput {
						len: int((n * 8) as i128),
						body: sub.finish(v),
					},
				)
			}
		};
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
