use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use pds2_core::hir::{self, TypeId};
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{
	AstHir, CodecCx, Direction, Embed, FunctionCodegen, LowerCx, Names, NativeLayout, RustCodecCx, RustCx, RustRepr,
	RustWireCodec, SlotVisitor, StructCodegen, TsCodecCx, TsCx, TsDefault, TsWireCodec, VALUE, specialization_use,
	visit_specialization,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

pub struct Padded;

#[derive(Clone, Copy)]
enum Padding {
	To(usize),
	Multiple(usize),
}

impl Padding {
	fn after(self, written: usize) -> Option<usize> {
		match self {
			Padding::To(octets) => octets.checked_sub(written),
			Padding::Multiple(of) => Some(written.next_multiple_of(of) - written),
		}
	}
}

fn padding(native: &mir::NativeType) -> Result<Padding> {
	let arg = |name: &str| -> Result<Option<usize>> {
		match native.const_args.iter().find(|(n, _)| n.as_str() == name) {
			None => Ok(None),
			Some((_, hir::Value::Number(n))) => usize::try_from(*n)
				.map(Some)
				.map_err(|_| anyhow!("`{name}` should not be negative, got {n}")),
			Some((_, v)) => bail!("`{name}` should be a number, got {v:?}"),
		}
	};
	match (arg("octets")?, arg("multiple")?) {
		(Some(octets), None) => Ok(Padding::To(octets)),
		(None, Some(of)) => {
			ensure!(of > 0, "`multiple` should not be 0");
			Ok(Padding::Multiple(of))
		}
		_ => bail!("padding takes a constant `octets` or `multiple`"),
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
		Ok(Construction::Wrap(Box::new(cx.coerce(value.clone(), inner)?)))
	}
	fn unwrap_type(&self, _cx: &Elaborator, _id: TypeId, native: &mir::NativeType) -> Option<TypeId> {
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
		ensure!(!ctx.view, "padded values have no views");
		padding(ctx.core.native)?;
		let value = ctx.core.specialization_use(VALUE).context("padded value type")?.target;
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $(ctx.core.names.ty(value));
		})
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Padded {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Padded {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		ensure!(!ctx.view, "padded values have no views");
		let padding = padding(ctx.core.native)?;
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let invalid = &quote!($(ctx.core.thrown("InvalidPadding")?) {}.into());
		let read_value = ctx.deserialize_call(value_use);
		let sized = ctx.core.names.sized(value, quote!(_0));
		let (pad, deserialize, size_of) = match padding {
			Padding::To(octets) => {
				let octets = &octets.to_string();
				(
					quote! {
						if written > $octets {
							return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "ExceedsFixedSize")) {}).into());
						}
						let pad = $octets - written;
					},
					quote! {
						let input = &mut input.take($octets)?;
						let v = $read_value.map_err(|e| match $(rust::import("crate::pds", "CodecError"))::is_not_enough_data(&e) {
							true => $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "ExceedsFixedSize")) {}).into(),
							false => e,
						})?;
						let pad = input.remaining();
					},
					quote!($octets),
				)
			}
			Padding::Multiple(of) => {
				let of = &of.to_string();
				(
					quote!(let pad = written.next_multiple_of($of) - written;),
					quote! {
						let start = input.offset();
						let v = $read_value?;
						let read = input.offset() - start;
						let pad = read.next_multiple_of($of) - read;
					},
					quote!($sized.next_multiple_of($of)),
				)
			}
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				let start = output.len();
				$(ctx.core.names.serialize(value))(_0, output)?;
				let written = output.len() - start;
				$pad
				for _ in 0..pad {
					output.write(&[0]);
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				$deserialize
				if input.u8_slice(pad)?.iter().any(|b| *b != 0) {
					return Err($invalid);
				}
				Ok(v)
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
		padding(ctx.core.native)?;
		let value = ctx.core.specialization_use(VALUE).context("padded value type")?.target;
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(ctx.core.names.ty(value));
		})
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Padded {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Padded {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let padding = padding(ctx.core.native)?;
		if matches!(padding, Padding::To(_)) {
			ctx.own_io(Direction::Input)?;
		}
		let value_use = ctx.core.specialization_use(VALUE).context("padded value type")?;
		let value = value_use.target;
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		let perror = &ctx.core.runtime("errors");
		let sized = ctx.core.names.sized(value, quote!(_0));
		let (pad, deserialize, size_of) = match padding {
			Padding::To(octets) => {
				let octets = &octets.to_string();
				(
					quote! {
						if (written > $octets) {
							throw new $perror.ExceedsFixedSize.Error();
						}
						const pad = $octets - written;
					},
					quote! {
						const sub = input.take($octets);
						let v;
						try {
							v = $(ctx.deserialize_from(value_use, quote!(sub)));
						} catch (e) {
							if (e instanceof $perror.NotEnoughData.Error) {
								throw new $perror.ExceedsFixedSize.Error();
							}
							throw e;
						}
						const padding = sub.read_rest();
					},
					quote!($octets),
				)
			}
			Padding::Multiple(of) => {
				let of = &of.to_string();
				(
					quote!(const pad = ($of - written % $of) % $of;),
					quote! {
						const start = input.offset;
						const v = $(ctx.deserialize_call(value_use));
						const padding = input.read_bytes(($of - (input.offset - start) % $of) % $of);
					},
					quote!(Math.ceil($sized / $of) * $of),
				)
			}
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				const start = output.length;
				$(ctx.core.names.serialize(value))(_0, output);
				const written = output.length - start;
				$pad
				for (let i = 0; i < pad; i++) {
					output.write_byte(0);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$deserialize
				if (padding.some((b) => b !== 0)) {
					throw new $(ctx.core.names.item(ctx.core.thrown_id("InvalidPadding")?, "Error"))();
				}
				return v;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $size_of;
			}
		})
	}
}

impl Encoder for Padded {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		let value = specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target));
		match padding(native) {
			Ok(Padding::To(octets)) => octets,
			Ok(Padding::Multiple(of)) => value.next_multiple_of(of),
			Err(_) => value,
		}
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let Construction::Wrap(inner) = v.c else {
			bail!("{} is constructed from its value", cx.name(v.id));
		};
		let start = out.len();
		cx.encode_use(use_of(v.native, VALUE)?, inner, &v.scope(), out)?;
		let written = out.len() - start;
		let pad = padding(v.native)?.after(written).ok_or_else(|| {
			anyhow!("{} takes {written} bytes, more than it is padded to", cx.name(v.id))
		})?;
		out.resize(out.len() + pad, 0);
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let value = use_of(t.native, VALUE)?;
		let at = input.position();
		let (inner, pad) = match padding(t.native)? {
			Padding::To(octets) => {
				let mut sub = input.sub(octets)?;
				let inner = cx.decode_use(value, &t.scope(), &mut sub).map_err(|e| {
					match e.root_cause().downcast_ref::<pds_bytes_runtime::Error>() {
						Some(pds_bytes_runtime::Error::NotEnoughData(_)) => {
							cx.elab.throw_runtime("ExceedsFixedSize").context(format!("{e:#}"))
						}
						_ => e,
					}
				})?;
				(inner, sub.rest())
			}
			Padding::Multiple(of) => {
				let start = input.offset();
				let inner = cx.decode_use(value, &t.scope(), input)?;
				let read = input.offset() - start;
				(inner, input.take(read.next_multiple_of(of) - read)?)
			}
		};
		if pad.iter().any(|b| *b != 0) {
			return Err(cx.elab.throw(t.native, "InvalidPadding", vec![]).context(format!("byte {at}")));
		}
		Ok(Construction::Wrap(Box::new(inner)))
	}
}
