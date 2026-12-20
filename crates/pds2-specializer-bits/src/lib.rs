use anyhow::{Context as _, Result, bail};
use pds2_core::hir::TypeId;
use pds2_core::mir::{Construction, Expr, Value};
use pds2_core::specializer::expr::{Elaborator, Traced, describe};
use pds2_core::specializer::{
	CheckCx, Function, Registry, RustDefault, RustIo, RustShared, RustView, RustWireCodec, TsIo,
	TsWireCodec, Wire, check,
};

pub struct Bits;

impl pds2_core::specializer::WireCodec for Bits {
	const NAME: &'static str = "bits";
	const WIRE: Wire = Wire::Bits;
}

const IO: RustIo = RustIo {
	input: ("crate::pds::bits", "Input"),
	output: ("crate::pds::bits", "Output"),
	from_slice: "new",
	backing: None,
};

impl RustWireCodec<RustDefault> for Bits {
	const IO: RustIo = IO;
}

impl RustWireCodec<RustShared> for Bits {
	const IO: RustIo = IO;
}

impl RustWireCodec<RustView> for Bits {
	const IO: RustIo = IO;
}

impl TsWireCodec for Bits {
	const IO: TsIo = TsIo {
		namespace: Some("bits"),
	};
}

impl pds2_core::specializer::Codec<pds2_core::specializer::RustDefault> for Bits {
	const NAME: &'static str = <Self as pds2_core::specializer::WireCodec>::NAME;
}

impl pds2_core::specializer::Codec<pds2_core::specializer::RustShared> for Bits {
	const NAME: &'static str = <Self as pds2_core::specializer::WireCodec>::NAME;
}

impl pds2_core::specializer::Codec<pds2_core::specializer::RustView> for Bits {
	const NAME: &'static str = <Self as pds2_core::specializer::WireCodec>::NAME;
}

impl pds2_core::specializer::Codec<pds2_core::specializer::TsDefault> for Bits {
	const NAME: &'static str = <Self as pds2_core::specializer::WireCodec>::NAME;
}

pub struct Serialized;

impl Function for Serialized {
	fn call(&self, cx: &Elaborator, _ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let [value] = args else {
			bail!("`bits::serialized(value)` takes one value");
		};
		let value = cx.elaborate(value.clone())?;
		let bytes = pds2_core::codec::CodecRuntime::new(cx)
			.encode_root("bits", &value)
			.context("bits::serialized(...)")?;
		Ok(Some(Expr::Const(Value::Bytes(bytes))))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<genco::lang::rust::Tokens>> {
		check::rust_serialized::<Bits>(cx, call)
	}
	fn ts_check(
		&self,
		cx: &CheckCx<pds2_core::lang::JavaScript>,
		call: &Traced,
	) -> Result<Option<pds2_core::lang::js::Tokens>> {
		check::ts_serialized::<Bits>(cx, call)
	}
}

pub struct Deserialized;

impl Function for Deserialized {
	fn call(&self, cx: &Elaborator, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let Some(ty) = ty else {
			return Ok(None);
		};
		let [bytes] = args else {
			bail!("`bits::deserialized(bytes)` takes one value");
		};
		let bytes = match bytes {
			Expr::Call(..) => cx.elaborate(bytes.clone())?,
			e => cx.operand(e.clone())?,
		};
		let bytes = match bytes {
			Expr::Const(v) | Expr::Construct(_, Construction::Literal(v))
				if let Some(b) = v.bytes() =>
			{
				b
			}
			e => bail!("bits::deserialized(...) takes bytes, got {}", describe(&e)),
		};
		let (value, _) = pds2_core::codec::CodecRuntime::new(cx)
			.decode_root("bits", ty, &bytes)
			.with_context(|| format!("bits::deserialized(...) as {}", cx.name(ty)))?;
		Ok(Some(value))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<genco::lang::rust::Tokens>> {
		check::rust_deserialized::<Bits>(cx, call)
	}
	fn ts_check(
		&self,
		cx: &CheckCx<pds2_core::lang::JavaScript>,
		call: &Traced,
	) -> Result<Option<pds2_core::lang::js::Tokens>> {
		check::ts_deserialized::<Bits>(cx, call)
	}
}

pub fn register(reg: &mut Registry) {
	reg.register_codec_wire::<Bits>();
	reg.register_rust_wire_codec::<Bits, RustDefault>();
	reg.register_rust_wire_codec::<Bits, RustShared>();
	reg.register_rust_wire_codec::<Bits, RustView>();
	reg.register_ts_wire_codec::<Bits>();
	let library = reg.library("bits");
	library
		.set_wire(Wire::Bits)
		.register_function("serialized", Serialized)
		.register_function("deserialized", Deserialized);
	library.register_repr_codec::<pds2_core::specializer::LeanModel>("bits");
}
