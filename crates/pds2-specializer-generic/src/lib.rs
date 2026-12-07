use genco::lang::Rust;
use pds2_core::lang::JavaScript;
use pds2_core::specializer::{Facets, Registry};
use pds2_specializer_bytes::register_encoder;

mod constant;
mod quote;
mod terminated;
mod ts;

pub use constant::Const;
pub use quote::Quote;
pub use terminated::Terminated;

pub fn register_terminated(reg: &mut Facets, name: &str) {
	reg.register_asthir(name, Terminated);
	reg.register_layout(name, Terminated);
	reg.register_codegen::<Rust>(name, Terminated);
	reg.register_codegen::<JavaScript>(name, Terminated);
	reg.register_value(name, Terminated);
	register_encoder(reg, name, Terminated);
}

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("const", Const);
	reg.register_layout("const", Const);
	reg.register_codegen::<Rust>("const", Const);
	reg.register_codegen::<JavaScript>("const", Const);
	reg.register_value("const", Const);
	register_encoder(reg, "const", Const);
	reg.set_domain("const", pds2_core::specializer::Domain::Inherit);
	reg.register_asthir("quote", Quote);
	register_terminated(reg, "terminated");
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("generic");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
	reg.register_definition("test", pds2_core::testing::Test);
}
