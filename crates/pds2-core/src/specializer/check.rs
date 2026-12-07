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

fn serialized<L: Lang>(cx: &CheckCx<L>, call: &Traced) -> Result<Option<(Expr, TypeId, Vec<u8>)>> {
	let ([value], Ok(result)) = (call.args.as_slice(), &call.result) else {
		return Ok(None);
	};
	let Some(bytes) = bytes_of(result) else {
		return Ok(None);
	};
	let value = cx.elab.elaborate(value.clone())?;
	Ok(value
		.ty()
		.filter(|ty| plain(cx, *ty))
		.map(|ty| (value, ty, bytes)))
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
	let Some((value, ty, bytes)) = serialized(cx, call)? else {
		return Ok(None);
	};
	let (_, output, _) = io(wire);
	let n = bytes.len();
	let size = match wire {
		Wire::Bytes => quote!($(cx.names.size_of(ty))(&value)),
		Wire::Bits => quote!($(cx.names.size_of(ty))(&value).div_ceil(8)),
	};
	let message = format!("{}: {}", cx.label, call.callee);
	Ok(Some(quote! {
		{
			let value = $((cx.lower)(&value)?);
			let expected: [u8; $n] = [$(listed(&bytes))];
			let mut output = $output::new();
			$(cx.names.serialize(ty))(&value, &mut output).unwrap();
			assert_eq!(output.into_inner(), expected, $(quoted(&message)));
			assert_eq!($size, $n, $(quoted(&message)));
		}
	}))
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
	let check = match &call.result {
		Ok(value) => quote! {
			assert_eq!(
				$(cx.names.deserialize(ty))(&mut input).unwrap(),
				$((cx.lower)(value)?),
				$(quoted(&message)),
			);
		},
		Err(_) => quote! {
			assert!($(cx.names.deserialize(ty))(&mut input).is_err(), $(quoted(&message)));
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
	let Some((value, ty, bytes)) = serialized(cx, call)? else {
		return Ok(None);
	};
	let message = format!("{}: {}", cx.label, call.callee);
	Ok(Some(quote! {
		{
			const value: $(cx.names.ty(ty)) = $((cx.lower)(&value)?);
			const output = new $(cx.names.runtime("Output"))();
			$(cx.names.serialize(ty))(value, output);
			$(assert("assertEquals"))(output.into_inner(), new Uint8Array([$(listed(&bytes))]), $(quoted(&message)));
			$(assert("assertEquals"))($(cx.names.size_of(ty))(value), $(bytes.len()), $(quoted(&message)));
		}
	}))
}

pub fn ts_deserialized(cx: &CheckCx<JavaScript>, call: &Traced) -> Result<Option<js::Tokens>> {
	let Some((ty, bytes)) = deserialized(cx, call)? else {
		return Ok(None);
	};
	let message = format!("{}: {}", cx.label, call.callee);
	let input = quote!(new $(cx.names.runtime("Input"))(new Uint8Array([$(listed(&bytes))])));
	Ok(Some(match &call.result {
		Ok(value) => quote! {
			$(assert("assertEquals"))($(cx.names.deserialize(ty))($input), $((cx.lower)(value)?), $(quoted(&message)));
		},
		Err(_) => quote! {
			$(assert("assertThrows"))(() => $(cx.names.deserialize(ty))($input), $(quoted(&message)));
		},
	}))
}
