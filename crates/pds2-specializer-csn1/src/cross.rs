use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::hir::TypeId;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{
	AstHir, CodecCx, Direction, Embed, FunctionCodegen, LowerCx, Names, StructCodegen, TsCx, NativeLayout,
	SlotVisitor, VALUE, specialization_use, visit_specialization, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx,
	TsDefault, TsWireCodec,
};
use pds2_specializer_bytes as bytes;

use crate::packed;
use crate::pattern::size_arg;
use crate::wire::{self, Encoding, Input, Output};

#[derive(Clone, Copy)]
pub struct Bits;

#[derive(Clone, Copy)]
pub struct Octets;

fn octets_arg(native: &mir::NativeType) -> Result<Option<usize>> {
	match native
		.const_args
		.iter()
		.any(|(n, _)| n.as_str() == "octets")
	{
		true => size_arg(native, "octets").map(Some),
		false => Ok(None),
	}
}

fn wrapped(c: &Construction) -> Result<&Expr> {
	match c {
		Construction::Wrap(inner) => Ok(inner),
		c => bail!("a crossing is constructed from its value, got {c:?}"),
	}
}

fn cross(item: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds::bits::cross", item)))
}

fn construct_wrap(cx: &Elaborator, native: &mir::NativeType, value: &Expr) -> Result<Construction> {
	let inner = use_of(native, VALUE)?.target;
	Ok(Construction::Wrap(Box::new(
		cx.coerce(value.clone(), inner)?,
	)))
}

macro_rules! transparent {
	($ty:ty) => {
		impl AstHir for $ty {}

		impl NativeLayout for $ty {
			fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
				visit_specialization(native, VALUE, Embed::Fixed, v);
			}
		}

		impl ValueModel for $ty {
			fn construct(
				&self,
				cx: &Elaborator,
				_id: TypeId,
				native: &mir::NativeType,
				value: &Expr,
			) -> Result<Construction> {
				construct_wrap(cx, native, value)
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
	};
}

transparent!(Bits);
transparent!(Octets);

fn declaration(ctx: &RustCx) -> Result<rust::Tokens> {
	ensure!(!ctx.view, "crossings between bits and bytes have no views");
	let value = ctx.core.specialization(VALUE)?;
	Ok(quote! {
		$((ctx.code.args_struct)())

		pub type Ty = $(ctx.core.names.ty(value));
	})
}

fn codec_functions(
	ctx: &RustCodecCx,
	serialize: rust::Tokens,
	deserialize: rust::Tokens,
	size: rust::Tokens,
) -> Result<rust::Tokens> {
	ensure!(!ctx.view, "crossings between bits and bytes have no views");
	let (pinput, poutput, presult) = ctx.io();
	Ok(quote! {
		pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $(&presult)<()>$(ctx.ser_where()) {
			$serialize
		}

		pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $(&presult)<Ty>$(ctx.de_where()) {
			$deserialize
		}

		pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
			$size
		}
	})
}

fn inline<L: genco::lang::Lang>(
	native: &mir::NativeType,
	names: &dyn Names<L>,
) -> Option<Tokens<L>> {
	Some(names.ty(specialization_use(native, VALUE)?.target))
}

impl<R: RustRepr> StructCodegen<Rust, R> for Bits {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		inline(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		(cx.lower)(wrapped(c)?)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bits {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Bits {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		ctx.core.specialization_use(VALUE)?;
		octets_arg(ctx.core.native)?;
		declaration(ctx)
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx.core.specialization_use(VALUE)?;
		let value = value_use.target;
		let ser = quote!(|v, o| $(ctx.core.names.serialize(value))(v, o));
		let de = quote!(|i| $(ctx.deserialize_from(value_use, quote!(i))));
		let inner_size = quote!($(ctx.core.names.sized(value, quote!(_0))));
		match octets_arg(ctx.core.native)? {
			None => codec_functions(
				ctx,
				quote!($(cross("bits_serialize"))(_0, output, $ser)),
				quote!($(cross("bits_deserialize"))(input, $de)),
				quote!($inner_size.div_ceil(8)),
			),
			Some(n) => {
				if value_use.args.is_empty()
					&& let Some(plan) = packed::plan_rust(ctx, n, value)
				{
					let (s, d, sz) = packed::gen_rust(ctx, &plan)?;
					return codec_functions(ctx, s, d, sz);
				}
				let n = &n.to_string();
				codec_functions(
					ctx,
					quote!($(cross("bits_serialize_to"))(_0, output, $n, $ser)),
					quote!($(cross("bits_deserialize_to"))(input, $n, $de)),
					quote!($n),
				)
			}
		}
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Octets {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		inline(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		(cx.lower)(wrapped(c)?)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Octets {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Octets {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		ctx.core.specialization_use(VALUE)?;
		declaration(ctx)
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx.core.specialization_use(VALUE)?;
		let value = value_use.target;
		codec_functions(
			ctx,
			quote!($(cross("octets_serialize"))(_0, output, |v, o| $(ctx.core.names.serialize(value))(v, o))),
			quote!($(cross("octets_deserialize"))(input, |i| $(ctx.deserialize_from(value_use, quote!(i))))),
			quote!($(ctx.core.names.sized(value, quote!(_0))) * 8),
		)
	}
}

fn ts_declaration(ctx: &TsCx) -> Result<js::Tokens> {
	let value = ctx.core.specialization(VALUE)?;
	Ok(quote! {
		$((ctx.code.args_struct)())

		export type Ty = $(ctx.core.names.ty(value));
	})
}

fn ts_codec_functions(
	ctx: &TsCodecCx,
	serialize: js::Tokens,
	deserialize: js::Tokens,
	size: js::Tokens,
) -> Result<js::Tokens> {
	ctx.own_io(Direction::Input)?;
	ctx.own_io(Direction::Output)?;
	let pinput = &ctx.input();
	let poutput = &ctx.output();
	Ok(quote! {
		export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
			$serialize
		}

		export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
			$deserialize
		}

		export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
			return $size;
		}
	})
}

impl StructCodegen<JavaScript, TsDefault> for Bits {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		inline(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		(cx.lower)(wrapped(c)?)
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Bits {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Bits {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		ctx.core.specialization_use(VALUE)?;
		octets_arg(ctx.core.native)?;
		ts_declaration(ctx)
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let value_use = ctx.core.specialization_use(VALUE)?;
		let value = value_use.target;
		let bits_mod = &ctx.core.runtime("bits");
		let ser = quote!((v, o) => $(ctx.core.names.serialize(value))(v, o));
		let de = quote!((i) => $(ctx.deserialize_from(value_use, quote!(i))));
		let inner_size = quote!($(ctx.core.names.sized(value, quote!(_0))));
		match octets_arg(ctx.core.native)? {
			None => ts_codec_functions(
				ctx,
				quote!($bits_mod.cross.bits_serialize(_0, output, $ser);),
				quote!(return $bits_mod.cross.bits_deserialize(input, $de);),
				quote!(Math.ceil($inner_size / 8)),
			),
			Some(n) => {
				if value_use.args.is_empty()
					&& let Some(plan) = packed::plan_ts(ctx, n, value)
				{
					let (s, d, sz) = packed::gen_ts(ctx, &plan)?;
					return ts_codec_functions(ctx, s, d, sz);
				}
				let n = &n.to_string();
				ts_codec_functions(
					ctx,
					quote!($bits_mod.cross.bits_serialize_to(_0, output, $n, $ser);),
					quote!(return $bits_mod.cross.bits_deserialize_to(input, $n, $de);),
					quote!($n),
				)
			}
		}
	}
}

impl StructCodegen<JavaScript, TsDefault> for Octets {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		inline(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		(cx.lower)(wrapped(c)?)
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Octets {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Octets {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		ctx.core.specialization_use(VALUE)?;
		ts_declaration(ctx)
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let value_use = ctx.core.specialization_use(VALUE)?;
		let value = value_use.target;
		let bits_mod = &ctx.core.runtime("bits");
		ts_codec_functions(
			ctx,
			quote!($bits_mod.cross.octets_serialize(_0, output, (v, o) => $(ctx.core.names.serialize(value))(v, o));),
			quote!(return $bits_mod.cross.octets_deserialize(input, (i) => $(ctx.deserialize_from(value_use, quote!(i))));),
			quote!($(ctx.core.names.sized(value, quote!(_0))) * 8),
		)
	}
}

impl bytes::Encoder for Bits {
	fn encode(&self, cx: &bytes::Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let bits_cx = Encoding::new(cx.elab);
		let mut bits = Output::new();
		bits_cx.encode_use(
			use_of(v.native, VALUE)?,
			wrapped(v.c)?,
			&v.scope(),
			&mut bits,
		)?;
		let written = bits.len();
		let mut octets = bits.into_inner();
		if let Some(n) = octets_arg(v.native)? {
			ensure!(
				written <= n * 8,
				"{} takes {written} bits, more than its {n} octets",
				cx.name(v.id)
			);
			octets.resize(n, 0);
		}
		out.extend(octets);
		Ok(())
	}

	fn decode(
		&self,
		cx: &bytes::Encoding,
		t: &Target,
		input: &mut bytes::Input,
	) -> Result<Construction> {
		let bits_cx = Encoding::new(cx.elab);
		let value = use_of(t.native, VALUE)?;
		let inner = match octets_arg(t.native)? {
			Some(n) => {
				let region = input.take(n)?;
				bits_cx.decode_use(value, &t.scope(), &Input::new(region))?
			}
			None => {
				let bits = Input::new(input.peek());
				let inner = bits_cx.decode_use(value, &t.scope(), &bits)?;
				input.take(bits.offset().div_ceil(8))?;
				inner
			}
		};
		Ok(Construction::Wrap(Box::new(inner)))
	}
}

impl wire::Encoder for Octets {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let bytes_cx = <bytes::Encoding>::new(cx.elab);
		let mut octets = Vec::new();
		bytes_cx.encode_use(
			use_of(v.native, VALUE)?,
			wrapped(v.c)?,
			&v.scope(),
			&mut octets,
		)?;
		for b in octets {
			out.write(u64::from(b), 8);
		}
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let bytes_cx = <bytes::Encoding>::new(cx.elab);
		let start = input.offset();
		let whole = input.remaining() / 8;
		let realigned = (0..whole)
			.map(|_| input.read(8).map(|b| b as u8))
			.collect::<std::result::Result<Vec<u8>, _>>()
			.map_err(|e| anyhow!("bit {start}: {e}"))?;
		input.rewind(start);
		let mut octets = bytes::Input::at(&realigned, 0);
		let inner = bytes_cx
			.decode_use(use_of(t.native, VALUE)?, &t.scope(), &mut octets)
			.with_context(|| format!("octets from bit {start}"))?;
		input
			.skip(octets.offset() * 8)
			.map_err(|e| anyhow!("bit {start}: {e}"))?;
		Ok(Construction::Wrap(Box::new(inner)))
	}
}
