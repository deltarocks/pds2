use pds2_core::specializer::{Facets, Registry};
use pds2_specializer_protodef::Array;
use pds2_specializer_protodef::container::Container;

mod choice;
mod cross;
mod natives;
#[cfg(not(prefer_ir))]
mod packed;
mod pattern;

pub use choice::Choice;
pub use natives::{Fixed, Optional, Padded, Repeated, Spare, Uint};

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("uint", Uint);
	reg.register_struct_lowering("uint", Uint);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("uint", Uint);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("uint", Uint);
	reg.register_codec_lowering("uint", "bits", Uint);

	reg.register_asthir("optional", Optional);
	reg.register_struct_lowering("optional", Optional);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("optional", Optional);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("optional", Optional);
	reg.register_codec_lowering("optional", "bits", Optional);

	reg.register_asthir("repeated", Repeated);
	reg.register_struct_lowering("repeated", Repeated);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("repeated", Repeated);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("repeated", Repeated);
	reg.register_codec_lowering("repeated", "bits", Repeated);

	reg.register_asthir("choice", Choice);
	reg.register_struct_lowering("choice", Choice);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("choice", Choice);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("choice", Choice);
	reg.register_codec_lowering("choice", "bits", Choice);

	reg.register_asthir("fixed", Fixed);
	reg.register_struct_lowering("fixed", Fixed);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("fixed", Fixed);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("fixed", Fixed);
	reg.register_codec_lowering("fixed", "bits", Fixed);

	reg.register_asthir("spare", Spare);
	reg.register_struct_lowering("spare", Spare);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("spare", Spare);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("spare", Spare);
	reg.register_codec_lowering("spare", "bits", Spare);

	reg.register_asthir("padded", Padded);
	reg.register_struct_lowering("padded", Padded);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("padded", Padded);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("padded", Padded);
	reg.register_codec_lowering("padded", "bits", Padded);

	reg.register_codec_lowering("container", "bits", Container);
	reg.register_codec_lowering("array", "bits", Array);

	reg.register_asthir("bits", cross::Bits);
	reg.register_struct_lowering("bits", cross::Bits);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("bits", cross::Bits);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bits", cross::Bits);
	reg.register_codec_lowering("bits", "bytes", cross::Bits);
	reg.set_crossing("bits", "bits");

	reg.register_asthir("octets", cross::Octets);
	reg.register_struct_lowering("octets", cross::Octets);
	reg.register_rust_functions::<pds2_specializer_bits::Bits>("octets", cross::Octets);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("octets", cross::Octets);
	reg.register_codec_lowering("octets", "bits", cross::Octets);
	reg.set_crossing("octets", "bytes");
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("csn1");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);

	library.register_asthir("container", Container);
	library.register_struct_lowering("container", Container);
	library.register_rust_functions::<pds2_specializer_bits::Bits>("container", Container);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("container", Container);
	library.register_value("container", Container);

	library.register_asthir("array", Array);
	library.register_struct_lowering("array", Array);
	library.register_rust_codegen("array", Array);
	library.register_codegen::<pds2_core::specializer::TsDefault>("array", Array);
	library.register_rust_functions::<pds2_specializer_bits::Bits>("array", Array);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("array", Array);
}
