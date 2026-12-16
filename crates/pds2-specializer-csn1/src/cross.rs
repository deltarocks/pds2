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
	AstHir, Embed, LowerCx, Names, NativeCodegen, NativeCodegenCtx, NativeLayout, SlotVisitor,
	VALUE, specialization_use, visit_specialization,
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

fn module(
	ctx: &NativeCodegenCtx<Rust>,
	serialize: rust::Tokens,
	deserialize: rust::Tokens,
	size: rust::Tokens,
) -> Result<rust::Tokens> {
	ensure!(!ctx.view, "crossings between bits and bytes have no views");
	let value = ctx.specialization(VALUE)?;
	let (pinput, poutput, presult) = ctx.io();
	Ok(quote! {
		$((ctx.args_struct)())

		pub type Ty = $(ctx.names.ty(value));

		pub fn serialize(_0: &Ty, output: &mut $poutput) -> $(&presult)<()> {
			$serialize
		}

		pub fn deserialize$(ctx.de_params(quote!(input: &mut $pinput))) -> $(&presult)<Ty> {
			$deserialize
		}

		pub fn size_of(_0: &Ty) -> usize {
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

impl NativeCodegen<Rust> for Bits {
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
	fn generate(&self, ctx: &NativeCodegenCtx<Rust>) -> Result<rust::Tokens> {
		let value_use = ctx.specialization_use(VALUE)?;
		let value = value_use.target;
		let ser = quote!(|v, o| $(ctx.names.serialize(value))(v, o));
		let de = quote!(|i| $(ctx.deserialize_from(value_use, quote!(i))));
		let inner_size = quote!($(ctx.names.size_of(value))(_0));
		match octets_arg(ctx.native)? {
			None => module(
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
					return module(ctx, s, d, sz);
				}
				let n = &n.to_string();
				module(
					ctx,
					quote!($(cross("bits_serialize_to"))(_0, output, $n, $ser)),
					quote!($(cross("bits_deserialize_to"))(input, $n, $de)),
					quote!($n),
				)
			}
		}
	}
}

impl NativeCodegen<Rust> for Octets {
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
	fn generate(&self, ctx: &NativeCodegenCtx<Rust>) -> Result<rust::Tokens> {
		let value_use = ctx.specialization_use(VALUE)?;
		let value = value_use.target;
		module(
			ctx,
			quote!($(cross("octets_serialize"))(_0, output, |v, o| $(ctx.names.serialize(value))(v, o))),
			quote!($(cross("octets_deserialize"))(input, |i| $(ctx.deserialize_from(value_use, quote!(i))))),
			quote!($(ctx.names.size_of(value))(_0) * 8),
		)
	}
}

fn ts_module(
	ctx: &NativeCodegenCtx<JavaScript>,
	serialize: js::Tokens,
	deserialize: js::Tokens,
	size: js::Tokens,
) -> Result<js::Tokens> {
	let value = ctx.specialization(VALUE)?;
	let pinput = &ctx.runtime_type("Input");
	let poutput = &ctx.runtime_type("Output");
	Ok(quote! {
		$((ctx.args_struct)())

		export type Ty = $(ctx.names.ty(value));

		export function serialize(_0: Ty, output: $poutput): void {
			$serialize
		}

		export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
			$deserialize
		}

		export function size_of(_0: Ty): number {
			return $size;
		}
	})
}

impl NativeCodegen<JavaScript> for Bits {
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
	fn generate(&self, ctx: &NativeCodegenCtx<JavaScript>) -> Result<js::Tokens> {
		let value_use = ctx.specialization_use(VALUE)?;
		let value = value_use.target;
		let bits_mod = &ctx.runtime("bits");
		let ser = quote!((v, o) => $(ctx.names.serialize(value))(v, o));
		let de = quote!((i) => $(ctx.deserialize_from(value_use, quote!(i))));
		let inner_size = quote!($(ctx.names.size_of(value))(_0));
		match octets_arg(ctx.native)? {
			None => ts_module(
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
					return ts_module(ctx, s, d, sz);
				}
				let n = &n.to_string();
				ts_module(
					ctx,
					quote!($bits_mod.cross.bits_serialize_to(_0, output, $n, $ser);),
					quote!(return $bits_mod.cross.bits_deserialize_to(input, $n, $de);),
					quote!($n),
				)
			}
		}
	}
}

impl NativeCodegen<JavaScript> for Octets {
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
	fn generate(&self, ctx: &NativeCodegenCtx<JavaScript>) -> Result<js::Tokens> {
		let value_use = ctx.specialization_use(VALUE)?;
		let value = value_use.target;
		let bits_mod = &ctx.runtime("bits");
		ts_module(
			ctx,
			quote!($bits_mod.cross.octets_serialize(_0, output, (v, o) => $(ctx.names.serialize(value))(v, o));),
			quote!(return $bits_mod.cross.octets_deserialize(input, (i) => $(ctx.deserialize_from(value_use, quote!(i))));),
			quote!($(ctx.names.size_of(value))(_0) * 8),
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
		let bytes_cx = bytes::Encoding::new(cx.elab);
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
		let bytes_cx = bytes::Encoding::new(cx.elab);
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
