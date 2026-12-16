use anyhow::Result;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use crate::hir::TypeId;
use crate::lang::{JavaScript, js};
use crate::mir::{Construction, Expr};

use super::expr::Traced;
use super::{CheckCx, Wire, io};

fn bytes_of(e: &Expr) -> Option<Vec<u8>> {
	match e {
		Expr::Const(v) | Expr::Construct(_, Construction::Literal(v)) => v.bytes(),
		_ => None,
	}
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

struct Encoded {
	value: Expr,
	ty: TypeId,
	bytes: Option<Vec<u8>>,
}

fn serialized<L: Lang>(cx: &CheckCx<L>, call: &Traced) -> Result<Option<Encoded>> {
	let [value] = call.args.as_slice() else {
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
		.map(|ty| Encoded { value, ty, bytes }))
}

fn deserialized<L: Lang>(cx: &CheckCx<L>, call: &Traced) -> Result<Option<(TypeId, Vec<u8>)>> {
	let ([bytes], Some(ty)) = (call.args.as_slice(), call.ty) else {
		return Ok(None);
	};
	let bytes = match bytes {
		Expr::Const(_) => bytes.clone(),
		e => cx.elab.elaborate(e.clone())?,
	};
	Ok(bytes_of(&bytes).filter(|_| plain(cx, ty)).map(|b| (ty, b)))
}

pub fn rust_serialized(
	cx: &CheckCx<Rust>,
	call: &Traced,
	wire: Wire,
) -> Result<Option<rust::Tokens>> {
	let Some(Encoded { value, ty, bytes }) = serialized(cx, call)? else {
		return Ok(None);
	};
	let (_, output, _) = io(wire);
	let message = format!("{}: {}", cx.label, call.callee);
	let check = match bytes {
		Some(bytes) => {
			let n = bytes.len();
			let size = match wire {
				Wire::Bytes => quote!($(cx.names.size_of(ty))(&value)),
				Wire::Bits => quote!($(cx.names.size_of(ty))(&value).div_ceil(8)),
			};
			quote! {
				let expected: [u8; $n] = [$(listed(&bytes))];
				$(cx.names.serialize(ty))(&value, &mut output).unwrap();
				assert_eq!(output.into_inner(), expected, $(quoted(&message)));
				assert_eq!($size, $n, $(quoted(&message)));
			}
		}
		None => quote! {
			assert!($(cx.names.serialize(ty))(&value, &mut output).is_err(), $(quoted(&message)));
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

fn rust_consumed(wire: Wire) -> rust::Tokens {
	match wire {
		Wire::Bytes => quote!(input.remaining() == 0),
		Wire::Bits => quote! {
			(input.remaining() == 0
				|| (input.remaining() < 8 && bytes[bytes.len() - 1] & ((1u8 << input.remaining()) - 1) == 0))
		},
	}
}

pub fn rust_deserialized(
	cx: &CheckCx<Rust>,
	call: &Traced,
	wire: Wire,
) -> Result<Option<rust::Tokens>> {
	let Some((ty, bytes)) = deserialized(cx, call)? else {
		return Ok(None);
	};
	let (input, _, _) = io(wire);
	let n = bytes.len();
	let message = format!("{}: {}", cx.label, call.callee);
	let consumed = rust_consumed(wire);
	let check = match &call.result {
		Ok(value) => quote! {
			let value = $(cx.names.deserialize(ty))(&mut input).unwrap();
			assert!($(&consumed), $(quoted(&message)));
			assert_eq!(value, $((cx.lower)(value)?), $(quoted(&message)));
		},
		Err(_) => quote! {
			let accepted = $(cx.names.deserialize(ty))(&mut input).is_ok() && $(&consumed);
			assert!(!accepted, $(quoted(&message)));
		},
	};
	Ok(Some(quote! {
		{
			let bytes: [u8; $n] = [$(listed(&bytes))];
			let mut input = $input::new(&bytes);
			$check
		}
	}))
}

fn assert(name: &str) -> js::Tokens {
	quote!($(js::import("@std/assert", name)))
}

pub fn ts_serialized(cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
	ts_serialized_wire(cx, call, Wire::Bytes)
}

pub fn ts_serialized_wire(
	cx: &CheckCx<JavaScript>,
	call: &Traced,
	wire: Wire,
) -> Result<Option<js::Tokens>> {
	let Some(Encoded { value, ty, bytes }) = serialized(cx, call)? else {
		return Ok(None);
	};
	let message = format!("{}: {}", cx.label, call.callee);
	let output_ctor = match wire {
		Wire::Bytes => cx.names.runtime("Output"),
		Wire::Bits => quote!($(cx.names.runtime("bits")).Output),
	};
	let check = match bytes {
		Some(bytes) => {
			let size = match wire {
				Wire::Bytes => quote!($(cx.names.size_of(ty))(value)),
				Wire::Bits => quote!(Math.ceil($(cx.names.size_of(ty))(value) / 8)),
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

pub fn ts_deserialized(cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
	ts_deserialized_wire(cx, call, Wire::Bytes)
}

pub fn ts_deserialized_wire(
	cx: &CheckCx<JavaScript>,
	call: &Traced,
	wire: Wire,
) -> Result<Option<js::Tokens>> {
	let Some((ty, bytes)) = deserialized(cx, call)? else {
		return Ok(None);
	};
	let message = format!("{}: {}", cx.label, call.callee);
	let input_ctor = match wire {
		Wire::Bytes => cx.names.runtime("Input"),
		Wire::Bits => quote!($(cx.names.runtime("bits")).Input),
	};
	let consumed = match wire {
		Wire::Bytes => quote!(input.remaining() === 0),
		Wire::Bits => quote! {
			(input.remaining() === 0 || (input.remaining() < 8 && (bytes[bytes.length - 1] & ((1 << input.remaining()) - 1)) === 0))
		},
	};
	let check = match (&call.result, wire) {
		(Ok(value), Wire::Bytes) => quote! {
			$(assert("assertEquals"))($(cx.names.deserialize(ty))(input), $((cx.lower)(value)?), $(quoted(&message)));
			$(assert("assertEquals"))(input.remaining(), 0, $(quoted(&message)));
		},
		(Ok(value), Wire::Bits) => quote! {
			$(assert("assertEquals"))($(cx.names.deserialize(ty))(input), $((cx.lower)(value)?), $(quoted(&message)));
			$(assert("assert"))($(&consumed), $(quoted(&message)));
		},
		(Err(_), Wire::Bytes) => quote! {
			$(assert("assertThrows"))(() => {
				$(cx.names.deserialize(ty))(input);
				if (input.remaining() !== 0) throw new Error("input is left over");
			}, $(quoted(&message)));
		},
		(Err(_), Wire::Bits) => quote! {
			$(assert("assertThrows"))(() => {
				$(cx.names.deserialize(ty))(input);
				if (!($(&consumed))) throw new Error("input is left over");
			}, $(quoted(&message)));
		},
	};
	Ok(Some(match wire {
		Wire::Bytes => quote! {
			{
				const input = new $input_ctor(new Uint8Array([$(listed(&bytes))]));
				$check
			}
		},
		Wire::Bits => quote! {
			{
				const bytes = new Uint8Array([$(listed(&bytes))]);
				const input = new $input_ctor(bytes);
				$check
			}
		},
	}))
}
