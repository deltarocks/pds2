use genco::lang::Rust;
use pds2_core::lang::JavaScript;
use pds2_core::specializer::{Domain, Facets, Registry, Wire};
use pds2_specializer_protodef::Array;
use pds2_specializer_protodef::container::Container;

mod choice;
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
	reg.register_codegen::<Rust>("uint", Uint);
	reg.register_codegen::<JavaScript>("uint", Uint);
	register_encoder(reg, "uint", Uint);

	reg.register_asthir("optional", Optional);
	reg.register_layout("optional", Optional);
	reg.register_codegen::<Rust>("optional", Optional);
	reg.register_codegen::<JavaScript>("optional", Optional);
	reg.register_value("optional", Optional);
	register_encoder(reg, "optional", Optional);

	reg.register_asthir("repeated", Repeated);
	reg.register_layout("repeated", Repeated);
	reg.register_codegen::<Rust>("repeated", Repeated);
	reg.register_codegen::<JavaScript>("repeated", Repeated);
	reg.register_value("repeated", Repeated);
	register_encoder(reg, "repeated", Repeated);

	reg.register_asthir("choice", Choice);
	reg.register_layout("choice", Choice);
	reg.register_codegen::<Rust>("choice", Choice);
	reg.register_codegen::<JavaScript>("choice", Choice);
	reg.register_value("choice", Choice);
	register_encoder(reg, "choice", Choice);

	reg.register_asthir("fixed", Fixed);
	reg.register_layout("fixed", Fixed);
	reg.register_codegen::<Rust>("fixed", Fixed);
	reg.register_codegen::<JavaScript>("fixed", Fixed);
	reg.register_value("fixed", Fixed);
	register_encoder(reg, "fixed", Fixed);

	reg.register_asthir("spare", Spare);
	reg.register_layout("spare", Spare);
	reg.register_codegen::<Rust>("spare", Spare);
	reg.register_codegen::<JavaScript>("spare", Spare);
	reg.register_value("spare", Spare);
	register_encoder(reg, "spare", Spare);

	reg.register_asthir("padded", Padded);
	reg.register_layout("padded", Padded);
	reg.register_codegen::<Rust>("padded", Padded);
	reg.register_codegen::<JavaScript>("padded", Padded);
	reg.register_value("padded", Padded);
	register_encoder(reg, "padded", Padded);

	register_encoder(reg, "container", wire::Container);
	register_encoder(reg, "array", wire::Array);

	reg.register_asthir("bits", cross::Bits);
	reg.register_layout("bits", cross::Bits);
	reg.register_codegen::<Rust>("bits", cross::Bits);
	reg.register_codegen::<JavaScript>("bits", cross::Bits);
	reg.register_value("bits", cross::Bits);
	pds2_specializer_bytes::register_encoder(reg, "bits", cross::Bits);
	reg.set_domain(
		"bits",
		Domain::Cross {
			outer: Wire::Bytes,
			inner: Wire::Bits,
		},
	);

	reg.register_asthir("octets", cross::Octets);
	reg.register_layout("octets", cross::Octets);
	reg.register_codegen::<Rust>("octets", cross::Octets);
	reg.register_codegen::<JavaScript>("octets", cross::Octets);
	reg.register_value("octets", cross::Octets);
	register_encoder(reg, "octets", cross::Octets);
	reg.set_domain(
		"octets",
		Domain::Cross {
			outer: Wire::Bits,
			inner: Wire::Bytes,
		},
	);
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("csn1");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
	library.register_asthir("container", Container);
	library.register_layout("container", Container);
	library.register_codegen::<Rust>("container", Container);
	library.register_codegen::<JavaScript>("container", Container);
	library.register_value("container", Container);
	library.register_asthir("array", Array);
	library.register_layout("array", Array);
	library.register_codegen::<Rust>("array", Array);
	library.register_codegen::<JavaScript>("array", Array);
	library.register_value("array", Array);
}
