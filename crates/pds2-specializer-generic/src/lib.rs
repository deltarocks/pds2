use pds2_core::specializer::{Facets, Registry, TsDefault};
use pds2_core::testing::Test;
use pds2_specializer_bytes::Bytes;

mod assert;
mod constant;
mod padded;
mod quote;
mod terminated;
mod throw;

pub use assert::Assert;
pub use constant::Const;
pub use padded::Padded;
pub use quote::Quote;
pub use terminated::{Limit, Terminated};
pub use throw::Throw;

pub fn register_terminated(reg: &mut Facets, name: &str, limit: Limit) {
	let native = Terminated { limit };
	reg.register_asthir(name, native);
	reg.register_struct_lowering(name, native);
	reg.register_rust_functions::<Bytes>(name, native);
	reg.register_functions::<Bytes, TsDefault>(name, native);
	reg.register_codec_lowering(name, "bytes", native);
}

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("const", Const);
	reg.register_struct_lowering("const", Const);
	reg.register_rust_codegen("const", Const);
	reg.register_codegen::<TsDefault>("const", Const);
	reg.register_rust_functions::<Bytes>("const", Const);
	reg.register_functions::<Bytes, TsDefault>("const", Const);
	reg.register_codec_lowering("const", "bytes", Const);
	reg.set_transparent("const");

	reg.register_asthir("quote", Quote);
	register_terminated(reg, "terminated", |_, _| None);

	reg.register_asthir("throw", Throw);
	reg.register_struct_lowering("throw", Throw);
	reg.register_rust_functions::<Bytes>("throw", Throw);
	reg.register_functions::<Bytes, TsDefault>("throw", Throw);
	reg.register_codec_lowering("throw", "bytes", Throw);

	reg.register_asthir("padded", Padded);
	reg.register_struct_lowering("padded", Padded);
	reg.register_rust_functions::<Bytes>("padded", Padded);
	reg.register_functions::<Bytes, TsDefault>("padded", Padded);
	reg.register_codec_lowering("padded", "bytes", Padded);

	reg.register_asthir("assert", Assert);
	reg.register_struct_lowering("assert", Assert);
	reg.register_rust_functions::<Bytes>("assert", Assert);
	reg.register_functions::<Bytes, TsDefault>("assert", Assert);
	reg.register_codec_lowering("assert", "bytes", Assert);
	reg.set_transparent("assert");
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("generic");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
	reg.register_definition("test", Test);
}
