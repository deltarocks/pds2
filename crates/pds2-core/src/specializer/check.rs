use anyhow::{Result, anyhow, bail};
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use crate::hir::TypeId;
use crate::lang::{JavaScript, js};
use crate::mir::{Expr, Value};

use super::expr::Traced;
use super::{
	CheckCx, Direction, RustDefault, RustIo, RustShared, RustView, RustWireCodec, TsWireCodec,
	repr_name,
};

fn provided<L: Lang>(
	cx: &CheckCx<L>,
	ty: TypeId,
	codec: Option<&str>,
	direction: Direction,
) -> Result<()> {
	if let Some(bound) = (cx.requirement)(ty, codec, direction) {
		bail!(
			"{} requires `{bound}` of its {}, a test has no such {} to check it with",
			cx.elab.name(ty),
			direction.subject(),
			direction.subject()
		);
	}
	Ok(())
}

fn bytes_of(e: &Expr) -> Option<Vec<u8>> {
	e.as_value()?.bytes()
}

fn plain<L: Lang>(cx: &CheckCx<L>, ty: TypeId) -> bool {
	cx.elab.types[cx.elab.resolve(ty)].params.is_empty()
}

fn listed(bytes: &[u8]) -> String {
	bytes
		.iter()
		.map(|b| format!("{b:#04x}"))
		.collect::<Vec<_>>()
		.join(", ")
}

pub fn codec_name(e: &Expr) -> Result<String> {
	match e {
		Expr::Const(Value::UnionDescriminator(name)) => Ok(name.as_str().to_owned()),
		Expr::Const(Value::String(name)) => Ok(name.clone()),
		e => bail!("a codec is written as its name, got {e:?}"),
	}
}

fn codec_arg(rest: &[Expr]) -> Result<Option<Option<String>>> {
	Ok(match rest {
		[] => Some(None),
		[codec] => Some(Some(codec_name(codec)?)),
		_ => None,
	})
}

struct Encoded {
	value: Expr,
	ty: TypeId,
	bytes: Option<Vec<u8>>,
	codec: Option<String>,
}

fn serialized<L: Lang>(cx: &CheckCx<L>, call: &Traced) -> Result<Option<Encoded>> {
	let Some((value, rest)) = call.args.split_first() else {
		return Ok(None);
	};
	let Some(codec) = codec_arg(rest)? else {
		return Ok(None);
	};
	let bytes = match &call.result {
		Ok(result) => match bytes_of(result) {
			Some(bytes) => Some(bytes),
			None => return Ok(None),
		},
		Err(_) => None,
	};
	let value = match (cx.elab.elaborate(value.clone()), &bytes) {
		(Ok(value), _) => value,
		(Err(_), None) => return Ok(None),
		(Err(e), Some(_)) => return Err(e),
	};
	Ok(value
		.ty()
		.filter(|ty| plain(cx, *ty))
		.map(|ty| Encoded {
			value,
			ty,
			bytes,
			codec,
		}))
}

type Decoded = (TypeId, Vec<u8>, Option<String>);

fn deserialized<L: Lang>(cx: &CheckCx<L>, call: &Traced) -> Result<Option<Decoded>> {
	let (Some((bytes, rest)), Some(ty)) = (call.args.split_first(), call.ty) else {
		return Ok(None);
	};
	let Some(codec) = codec_arg(rest)? else {
		return Ok(None);
	};
	let bytes = match bytes {
		Expr::Const(_) => bytes.clone(),
		e => cx.elab.elaborate(e.clone())?,
	};
	Ok(bytes_of(&bytes)
		.filter(|_| plain(cx, ty))
		.map(|b| (ty, b, codec)))
}

pub trait RustCheckCodec:
	RustWireCodec<RustDefault> + RustWireCodec<RustShared> + RustWireCodec<RustView>
{
}

impl<C> RustCheckCodec for C where
	C: RustWireCodec<RustDefault> + RustWireCodec<RustShared> + RustWireCodec<RustView>
{
}

fn rust_io<C: RustCheckCodec>(cx: &CheckCx<Rust>) -> Result<RustIo> {
	[
		(repr_name::<RustDefault>(), <C as RustWireCodec<RustDefault>>::IO),
		(repr_name::<RustShared>(), <C as RustWireCodec<RustShared>>::IO),
		(repr_name::<RustView>(), <C as RustWireCodec<RustView>>::IO),
	]
	.into_iter()
	.find(|(repr, _)| repr == cx.repr)
	.map(|(_, io)| io)
	.ok_or_else(|| anyhow!("{} has no {} wire", cx.repr, C::WIRE.name()))
}

pub fn rust_serialized<C: RustCheckCodec>(
	cx: &CheckCx<Rust>,
	call: &Traced,
) -> Result<Option<rust::Tokens>> {
	let Some(Encoded {
		value,
		ty,
		bytes,
		codec,
	}) = serialized(cx, call)?
	else {
		return Ok(None);
	};
	provided(cx, ty, codec.as_deref(), Direction::Size)?;
	provided(cx, ty, codec.as_deref(), Direction::Output)?;
	let (serialize, size_of) = match codec.as_deref() {
		Some(codec) => (
			cx.names.codec_fn(ty, "serialize", Some(codec)),
			cx.names.codec_fn(ty, "size_of", Some(codec)),
		),
		None => (cx.names.serialize(ty), cx.names.size_of(ty)),
	};
	let output = rust_io::<C>(cx)?.output();
	let message = format!("{}: {}", cx.label, call.callee);
	let check = match bytes {
		Some(bytes) => {
			let n = bytes.len();
			let size = match C::WIRE.bit_sized() {
				false => quote!($size_of(&value)),
				true => quote!($size_of(&value).div_ceil(8)),
			};
			quote! {
				let expected: [u8; $n] = [$(listed(&bytes))];
				$serialize(&value, &mut output).unwrap();
				assert_eq!(output.into_inner(), expected, $(quoted(&message)));
				assert_eq!($size, $n, $(quoted(&message)));
			}
		}
		None => match &call.thrown {
			Some(thrown) => {
				let fmt = rust::import("std", "fmt");
				quote! {
					fn thrown<E: $fmt::Debug + From<X>, X>(result: Result<(), E>, error: X) -> bool {
						match result {
							Err(e) => format!("{e:?}") == format!("{:?}", E::from(error)),
							Ok(()) => false,
						}
					}
					assert!(thrown($serialize(&value, &mut output), $((cx.lower)(thrown)?)), $(quoted(&message)));
				}
			}
			None => quote! {
				assert!($serialize(&value, &mut output).is_err(), $(quoted(&message)));
			},
		},
	};
	Ok(Some(quote! {
		{
			let value = $((cx.lower)(&value)?);
			let mut output = $output::new();
			$check
		}
	}))
}

fn rust_consumed(bit_sized: bool) -> rust::Tokens {
	match bit_sized {
		false => quote!(input.remaining() == 0),
		true => quote! {
			(input.remaining() == 0
				|| (input.remaining() < 8 && bytes[bytes.len() - 1] & ((1u8 << input.remaining()) - 1) == 0))
		},
	}
}

pub fn rust_deserialized<C: RustCheckCodec>(
	cx: &CheckCx<Rust>,
	call: &Traced,
) -> Result<Option<rust::Tokens>> {
	let Some((ty, bytes, codec)) = deserialized(cx, call)? else {
		return Ok(None);
	};
	provided(cx, ty, codec.as_deref(), Direction::Input)?;
	let deserialize = &match codec.as_deref() {
		Some(codec) => cx.names.codec_fn(ty, "deserialize", Some(codec)),
		None => cx.names.deserialize(ty),
	};
	let io = rust_io::<C>(cx)?;
	let over = quote!($(io.over_slice())::$(io.from_slice)(&bytes));
	let n = bytes.len();
	let message = format!("{}: {}", cx.label, call.callee);
	let consumed = rust_consumed(C::WIRE.bit_sized());
	let check = match (&call.result, &call.thrown) {
		(Ok(value), _) => quote! {
			let value = $deserialize(&mut input).unwrap();
			assert!($(&consumed), $(quoted(&message)));
			assert_eq!(value, $((cx.lower)(value)?), $(quoted(&message)));
		},
		(Err(_), Some(thrown)) => {
			let fmt = rust::import("std", "fmt");
			quote! {
				fn thrown<T, E: $fmt::Debug + From<X>, X>(result: Result<T, E>, error: X) -> bool {
					match result {
						Err(e) => format!("{e:?}") == format!("{:?}", E::from(error)),
						Ok(_) => false,
					}
				}
				assert!(thrown($deserialize(&mut input), $((cx.lower)(thrown)?)), $(quoted(&message)));
			}
		}
		(Err(_), None) => quote! {
			let accepted = $deserialize(&mut input).is_ok() && $(&consumed);
			assert!(!accepted, $(quoted(&message)));
		},
	};
	Ok(Some(quote! {
		{
			let bytes: [u8; $n] = [$(listed(&bytes))];
			let mut input = $over;
			$check
		}
	}))
}

fn assert(name: &str) -> js::Tokens {
	quote!($(js::import("@std/assert", name)))
}

pub fn ts_serialized<C: TsWireCodec>(
	cx: &CheckCx<JavaScript>,
	call: &Traced,
) -> Result<Option<js::Tokens>> {
	let Some(Encoded { value, ty, bytes, codec: None }) = serialized(cx, call)? else {
		return Ok(None);
	};
	provided(cx, ty, None, Direction::Size)?;
	provided(cx, ty, None, Direction::Output)?;
	let message = format!("{}: {}", cx.label, call.callee);
	let output_ctor = match C::IO.namespace {
		None => cx.names.runtime("Output"),
		Some(namespace) => quote!($(cx.names.runtime(namespace)).Output),
	};
	let check = match bytes {
		Some(bytes) => {
			let size = match C::WIRE.bit_sized() {
				false => quote!($(cx.names.size_of(ty))(value)),
				true => quote!(Math.ceil($(cx.names.size_of(ty))(value) / 8)),
			};
			quote! {
				$(cx.names.serialize(ty))(value, output);
				$(assert("assertEquals"))(output.into_inner(), new Uint8Array([$(listed(&bytes))]), $(quoted(&message)));
				$(assert("assertEquals"))($size, $(bytes.len()), $(quoted(&message)));
			}
		}
		None => quote! {
			$(assert("assertThrows"))(() => $(cx.names.serialize(ty))(value, output), $(quoted(&message)));
		},
	};
	Ok(Some(quote! {
		{
			const value: $(cx.names.ty(ty)) = $((cx.lower)(&value)?);
			const output = new $output_ctor();
			$check
		}
	}))
}

pub fn ts_deserialized<C: TsWireCodec>(
	cx: &CheckCx<JavaScript>,
	call: &Traced,
) -> Result<Option<js::Tokens>> {
	let Some((ty, bytes, None)) = deserialized(cx, call)? else {
		return Ok(None);
	};
	provided(cx, ty, None, Direction::Input)?;
	let message = format!("{}: {}", cx.label, call.callee);
	let bit_sized = C::WIRE.bit_sized();
	let input_ctor = match C::IO.namespace {
		None => cx.names.runtime("Input"),
		Some(namespace) => quote!($(cx.names.runtime(namespace)).Input),
	};
	let consumed = match bit_sized {
		false => quote!(input.remaining() === 0),
		true => quote! {
			(input.remaining() === 0 || (input.remaining() < 8 && (bytes[bytes.length - 1] & ((1 << input.remaining()) - 1)) === 0))
		},
	};
	let check = match (&call.result, bit_sized) {
		(Err(_), _) if call.thrown.is_some() => {
			let thrown = call.thrown.as_ref().expect("checked");
			quote! {
				const thrown = $(assert("assertThrows"))(() => $(cx.names.deserialize(ty))(input), $(quoted(&message)));
				$(assert("assertEquals"))((thrown as { data?: unknown }).data, $((cx.lower)(thrown)?), $(quoted(&message)));
			}
		}
		(Ok(value), false) => quote! {
			$(assert("assertEquals"))($(cx.names.deserialize(ty))(input), $((cx.lower)(value)?), $(quoted(&message)));
			$(assert("assertEquals"))(input.remaining(), 0, $(quoted(&message)));
		},
		(Ok(value), true) => quote! {
			$(assert("assertEquals"))($(cx.names.deserialize(ty))(input), $((cx.lower)(value)?), $(quoted(&message)));
			$(assert("assert"))($(&consumed), $(quoted(&message)));
		},
		(Err(_), false) => quote! {
			$(assert("assertThrows"))(() => {
				$(cx.names.deserialize(ty))(input);
				if (input.remaining() !== 0) throw new Error("input is left over");
			}, $(quoted(&message)));
		},
		(Err(_), true) => quote! {
			$(assert("assertThrows"))(() => {
				$(cx.names.deserialize(ty))(input);
				if (!($(&consumed))) throw new Error("input is left over");
			}, $(quoted(&message)));
		},
	};
	Ok(Some(match bit_sized {
		false => quote! {
			{
				const input = new $input_ctor(new Uint8Array([$(listed(&bytes))]));
				$check
			}
		},
		true => quote! {
			{
				const bytes = new Uint8Array([$(listed(&bytes))]);
				const input = new $input_ctor(bytes);
				$check
			}
		},
	}))
}
