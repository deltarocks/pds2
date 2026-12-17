use pds2_core::specializer::{Facets, Registry};
use pds2_specializer_protodef::Array;
use pds2_specializer_protodef::container::Container;

mod choice;
mod model;
mod cross;
mod natives;
mod packed;
mod pattern;
pub mod wire;

pub use choice::Choice;
pub use natives::{Fixed, Optional, Padded, Repeated, Spare, Uint};
use wire::register_encoder;

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("uint", Uint);
	reg.register_layout("uint", Uint);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("uint", Uint);
	reg.register_codegen::<pds2_core::specializer::RustShared>("uint", Uint);
	reg.register_codegen::<pds2_core::specializer::RustView>("uint", Uint);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("uint", Uint);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("uint", Uint);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("uint", Uint);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("uint", Uint);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("uint", Uint);
	register_encoder(reg, "uint", Uint);

	reg.register_asthir("optional", Optional);
	reg.register_layout("optional", Optional);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("optional", Optional);
	reg.register_codegen::<pds2_core::specializer::RustShared>("optional", Optional);
	reg.register_codegen::<pds2_core::specializer::RustView>("optional", Optional);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("optional", Optional);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("optional", Optional);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("optional", Optional);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("optional", Optional);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("optional", Optional);
	reg.register_value("optional", Optional);
	register_encoder(reg, "optional", Optional);

	reg.register_asthir("repeated", Repeated);
	reg.register_layout("repeated", Repeated);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("repeated", Repeated);
	reg.register_codegen::<pds2_core::specializer::RustShared>("repeated", Repeated);
	reg.register_codegen::<pds2_core::specializer::RustView>("repeated", Repeated);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("repeated", Repeated);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("repeated", Repeated);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("repeated", Repeated);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("repeated", Repeated);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("repeated", Repeated);
	reg.register_value("repeated", Repeated);
	register_encoder(reg, "repeated", Repeated);

	reg.register_asthir("choice", Choice);
	reg.register_layout("choice", Choice);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("choice", pds2_core::specializer::model::Variants);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("spare", pds2_core::specializer::model::Empty);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("uint", Uint);
	for wrapper in ["bits", "octets", "padded"] {
		reg.register_model(wrapper, pds2_core::specializer::model::Wrapper);
		reg.register_codegen::<pds2_core::specializer::LeanModel>(wrapper, pds2_core::specializer::model::Wrapper);
	}
	reg.register_codegen::<pds2_core::specializer::RustDefault>("choice", Choice);
	reg.register_codegen::<pds2_core::specializer::RustShared>("choice", Choice);
	reg.register_codegen::<pds2_core::specializer::RustView>("choice", Choice);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("choice", Choice);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("choice", Choice);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("choice", Choice);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("choice", Choice);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("choice", Choice);
	reg.register_value("choice", Choice);
	register_encoder(reg, "choice", Choice);

	reg.register_asthir("fixed", Fixed);
	reg.register_layout("fixed", Fixed);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("fixed", Fixed);
	reg.register_codegen::<pds2_core::specializer::RustShared>("fixed", Fixed);
	reg.register_codegen::<pds2_core::specializer::RustView>("fixed", Fixed);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("fixed", Fixed);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("fixed", Fixed);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("fixed", Fixed);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("fixed", Fixed);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("fixed", Fixed);
	reg.register_value("fixed", Fixed);
	register_encoder(reg, "fixed", Fixed);

	reg.register_asthir("spare", Spare);
	reg.register_layout("spare", Spare);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("spare", Spare);
	reg.register_codegen::<pds2_core::specializer::RustShared>("spare", Spare);
	reg.register_codegen::<pds2_core::specializer::RustView>("spare", Spare);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("spare", Spare);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("spare", Spare);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("spare", Spare);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("spare", Spare);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("spare", Spare);
	reg.register_value("spare", Spare);
	register_encoder(reg, "spare", Spare);

	reg.register_asthir("padded", Padded);
	reg.register_layout("padded", Padded);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("padded", Padded);
	reg.register_codegen::<pds2_core::specializer::RustShared>("padded", Padded);
	reg.register_codegen::<pds2_core::specializer::RustView>("padded", Padded);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("padded", Padded);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("padded", Padded);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("padded", Padded);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("padded", Padded);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("padded", Padded);
	reg.register_value("padded", Padded);
	register_encoder(reg, "padded", Padded);

	register_encoder(reg, "container", wire::Container);
	register_encoder(reg, "array", wire::Array);

	reg.register_asthir("bits", cross::Bits);
	reg.register_layout("bits", cross::Bits);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("bits", cross::Bits);
	reg.register_codegen::<pds2_core::specializer::RustShared>("bits", cross::Bits);
	reg.register_codegen::<pds2_core::specializer::RustView>("bits", cross::Bits);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("bits", cross::Bits);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("bits", cross::Bits);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("bits", cross::Bits);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("bits", cross::Bits);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bits", cross::Bits);
	reg.register_value("bits", cross::Bits);
	pds2_specializer_bytes::register_encoder(reg, "bits", cross::Bits);
	reg.set_crossing("bits", "bits");

	reg.register_asthir("octets", cross::Octets);
	reg.register_layout("octets", cross::Octets);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("octets", cross::Octets);
	reg.register_codegen::<pds2_core::specializer::RustShared>("octets", cross::Octets);
	reg.register_codegen::<pds2_core::specializer::RustView>("octets", cross::Octets);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("octets", cross::Octets);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("octets", cross::Octets);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("octets", cross::Octets);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("octets", cross::Octets);
	reg.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("octets", cross::Octets);
	reg.register_value("octets", cross::Octets);
	register_encoder(reg, "octets", cross::Octets);
	reg.set_crossing("octets", "bytes");
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("csn1");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
	library.register_asthir("container", Container);
	library.register_layout("container", Container);
	library.register_model("container", Container);
	library.register_codegen::<pds2_core::specializer::LeanModel>("container", Container);
	library.register_functions::<pds2_core::specializer::model::Selection, pds2_core::specializer::LeanModel>("container", Container);
	library.register_codegen::<pds2_core::specializer::RustDefault>("container", Container);
	library.register_codegen::<pds2_core::specializer::RustShared>("container", Container);
	library.register_codegen::<pds2_core::specializer::RustView>("container", Container);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("container", Container);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("container", Container);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("container", Container);
	library.register_codegen::<pds2_core::specializer::TsDefault>("container", Container);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("container", Container);
	library.register_value("container", Container);
	library.register_asthir("array", Array);
	library.register_layout("array", Array);
	library.register_codegen::<pds2_core::specializer::RustDefault>("array", Array);
	library.register_codegen::<pds2_core::specializer::RustShared>("array", Array);
	library.register_codegen::<pds2_core::specializer::RustView>("array", Array);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustDefault>("array", Array);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustShared>("array", Array);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::RustView>("array", Array);
	library.register_codegen::<pds2_core::specializer::TsDefault>("array", Array);
	library.register_functions::<pds2_specializer_bits::Bits, pds2_core::specializer::TsDefault>("array", Array);
	library.register_value("array", Array);
}
