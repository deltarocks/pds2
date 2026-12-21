use pds2_core::specializer::{Facets, Registry};

mod assert;
mod constant;
mod padded;
mod quote;
mod terminated;
mod throw;
mod ts;

pub use assert::Assert;
pub use constant::Const;
pub use padded::Padded;
pub use quote::Quote;
pub use terminated::Terminated;
pub use throw::Throw;

pub fn register_terminated(reg: &mut Facets, name: &str) {
	reg.register_asthir(name, Terminated);
	reg.register_struct_lowering(name, Terminated);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>(name, Terminated);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>(name, Terminated);
	reg.register_codec_lowering(name, "bytes", Terminated);
}

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("const", Const);
	reg.register_struct_lowering("const", Const);
	reg.register_rust_codegen("const", Const);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("const", Const);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("const", Const);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("const", Const);
	reg.register_codec_lowering("const", "bytes", Const);
	reg.set_transparent("const");

	reg.register_asthir("quote", Quote);
	register_terminated(reg, "terminated");

	reg.register_asthir("throw", Throw);
	reg.register_struct_lowering("throw", Throw);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("throw", Throw);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("throw", Throw);
	reg.register_codec_lowering("throw", "bytes", Throw);

	reg.register_asthir("padded", Padded);
	reg.register_struct_lowering("padded", Padded);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("padded", Padded);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("padded", Padded);
	reg.register_codec_lowering("padded", "bytes", Padded);

	reg.register_asthir("assert", Assert);
	reg.register_struct_lowering("assert", Assert);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("assert", Assert);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("assert", Assert);
	reg.register_codec_lowering("assert", "bytes", Assert);
	reg.set_transparent("assert");
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("generic");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
	reg.register_definition("test", pds2_core::testing::Test);
}
