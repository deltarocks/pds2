use genco::lang::Rust;
use pds2_core::lang::JavaScript;
use pds2_core::specializer::{Facets, Registry};
use pds2_specializer_bytes::register_encoder;

mod convert;
pub mod enumeration;
pub mod message;

pub use convert::convert;
use enumeration::Enum;
use message::Message;

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("message", Message);
	reg.register_layout("message", Message);
	reg.register_codegen::<Rust>("message", Message);
	reg.register_codegen::<JavaScript>("message", Message);
	reg.register_value("message", Message);
	register_encoder(reg, "message", Message);

	reg.register_asthir("enum", Enum);
	reg.register_layout("enum", Enum);
	reg.register_codegen::<Rust>("enum", Enum);
	reg.register_codegen::<JavaScript>("enum", Enum);
	reg.register_value("enum", Enum);
	register_encoder(reg, "enum", Enum);
}

pub fn register(reg: &mut Registry) {
	register_facets(reg);
	let library = reg.library("protobuf");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
}
