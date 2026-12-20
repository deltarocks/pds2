use pds2_core::specializer::{Facets, Registry};

mod convert;
pub mod enumeration;
pub mod message;

pub use convert::convert;
use enumeration::Enum;
use message::Message;

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("message", Message);
	reg.register_layout("message", Message);
	reg.register_struct_lowering("message", Message);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("message", Message);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("message", Message);
	reg.register_codegen::<pds2_core::specializer::RustShared>("message", Message);
	reg.register_codegen::<pds2_core::specializer::RustView>("message", Message);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("message", Message);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("message", Message);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("message", Message);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("message", Message);
	reg.register_value("message", Message);
	reg.register_codec_lowering("message", "bytes", Message);

	reg.register_asthir("enum", Enum);
	reg.register_layout("enum", Enum);
	reg.register_struct_lowering("enum", Enum);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("enum", Enum);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("enum", Enum);
	reg.register_codegen::<pds2_core::specializer::RustShared>("enum", Enum);
	reg.register_codegen::<pds2_core::specializer::RustView>("enum", Enum);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("enum", Enum);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("enum", Enum);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("enum", Enum);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("enum", Enum);
	reg.register_value("enum", Enum);
	reg.register_codec_lowering("enum", "bytes", Enum);
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("protobuf");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
}
