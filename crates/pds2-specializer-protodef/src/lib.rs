use pds2_core::specializer::{Facets, Registry};
use pds2_specializer_bytes::register_encoder;

pub mod container;
mod model;
mod natives;
mod ts;
pub mod union;
pub mod upgrade;
mod upgraders;

use container::Container;
pub use natives::Array;
use natives::{Bitfield, Bitflags, Buffer, MapP, OptionP, PString};
use union::Union;
pub use upgrade::{Upgrade, UpgradeRegistry, upgrade};
use upgraders::*;

fn register_facets(reg: &mut Facets) {
	reg.register_asthir("container", Container);
	reg.register_layout("container", Container);
	reg.register_model("container", Container);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("container", Container);
	reg.register_functions::<pds2_core::specializer::model::Selection, pds2_core::specializer::LeanModel>("container", Container);
	reg.register_model("union", Union);
	reg.register_codegen::<pds2_core::specializer::LeanModel>("union", Union);
	reg.register_functions::<pds2_core::specializer::model::Selection, pds2_core::specializer::LeanModel>("union", Union);
	reg.register_functions::<pds2_core::specializer::model::Totality, pds2_core::specializer::LeanModel>("union", Union);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("container", Container);
	reg.register_codegen::<pds2_core::specializer::RustShared>("container", Container);
	reg.register_codegen::<pds2_core::specializer::RustView>("container", Container);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("container", Container);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("container", Container);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("container", Container);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("container", Container);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("container", Container);
	reg.register_value("container", Container);
	register_encoder(reg, "container", Container);

	reg.register_asthir("union", Union);
	reg.register_layout("union", Union);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("union", Union);
	reg.register_codegen::<pds2_core::specializer::RustShared>("union", Union);
	reg.register_codegen::<pds2_core::specializer::RustView>("union", Union);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("union", Union);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("union", Union);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("union", Union);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("union", Union);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("union", Union);
	reg.register_value("union", Union);
	register_encoder(reg, "union", Union);

	reg.register_asthir("array", Array);
	reg.register_layout("array", Array);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("array", Array);
	reg.register_codegen::<pds2_core::specializer::RustShared>("array", Array);
	reg.register_codegen::<pds2_core::specializer::RustView>("array", Array);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("array", Array);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("array", Array);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("array", Array);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("array", Array);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("array", Array);
	reg.register_value("array", Array);
	register_encoder(reg, "array", Array);

	reg.register_asthir("map", MapP);
	reg.register_layout("map", MapP);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("map", MapP);
	reg.register_codegen::<pds2_core::specializer::RustShared>("map", MapP);
	reg.register_codegen::<pds2_core::specializer::RustView>("map", MapP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("map", MapP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("map", MapP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("map", MapP);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("map", MapP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("map", MapP);
	reg.register_value("map", MapP);
	register_encoder(reg, "map", MapP);

	reg.register_layout("option", OptionP);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("option", OptionP);
	reg.register_codegen::<pds2_core::specializer::RustShared>("option", OptionP);
	reg.register_codegen::<pds2_core::specializer::RustView>("option", OptionP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("option", OptionP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("option", OptionP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("option", OptionP);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("option", OptionP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("option", OptionP);
	reg.register_value("option", OptionP);
	register_encoder(reg, "option", OptionP);

	reg.register_asthir("bitfield", Bitfield);
	reg.register_layout("bitfield", Bitfield);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("bitfield", Bitfield);
	reg.register_codegen::<pds2_core::specializer::RustShared>("bitfield", Bitfield);
	reg.register_codegen::<pds2_core::specializer::RustView>("bitfield", Bitfield);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("bitfield", Bitfield);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("bitfield", Bitfield);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("bitfield", Bitfield);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("bitfield", Bitfield);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bitfield", Bitfield);
	reg.register_value("bitfield", Bitfield);
	register_encoder(reg, "bitfield", Bitfield);

	reg.register_asthir("bitflags", Bitflags);
	reg.register_layout("bitflags", Bitflags);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("bitflags", Bitflags);
	reg.register_codegen::<pds2_core::specializer::RustShared>("bitflags", Bitflags);
	reg.register_codegen::<pds2_core::specializer::RustView>("bitflags", Bitflags);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("bitflags", Bitflags);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("bitflags", Bitflags);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("bitflags", Bitflags);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("bitflags", Bitflags);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bitflags", Bitflags);
	reg.register_value("bitflags", Bitflags);
	register_encoder(reg, "bitflags", Bitflags);

	reg.register_layout("buffer", Buffer);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("buffer", Buffer);
	reg.register_codegen::<pds2_core::specializer::RustShared>("buffer", Buffer);
	reg.register_codegen::<pds2_core::specializer::RustView>("buffer", Buffer);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("buffer", Buffer);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("buffer", Buffer);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("buffer", Buffer);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("buffer", Buffer);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("buffer", Buffer);
	reg.register_value("buffer", Buffer);
	register_encoder(reg, "buffer", Buffer);

	reg.register_layout("pstring", PString);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("pstring", PString);
	reg.register_codegen::<pds2_core::specializer::RustShared>("pstring", PString);
	reg.register_codegen::<pds2_core::specializer::RustView>("pstring", PString);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustDefault>("pstring", PString);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustShared>("pstring", PString);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::RustView>("pstring", PString);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("pstring", PString);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("pstring", PString);
	reg.register_value("pstring", PString);
	register_encoder(reg, "pstring", PString);
}

pub fn register(reg: &mut Registry) {
	let library = reg.library("protodef");
	library.set_prelude(include_str!("../prelude.pds"));
	register_facets(library);
}

pub fn register_upgraders(reg: &mut UpgradeRegistry) {
	reg.register(Union);
	reg.register(Container);
	reg.register(Array);
	reg.register(OptionP);
	reg.register(Bitfield);
	reg.register(Bitflags);
	reg.register(Buffer);
	reg.register(PString);
	reg.register(BoolP);
	reg.register(RestBuffer);
	reg.register(Switch);
	reg.register(Mapper);
	reg.register(Void);
	reg.register(U8P);
	reg.register(U16P);
	reg.register(U32P);
	reg.register(U64P);
	reg.register(I8P);
	reg.register(I16P);
	reg.register(I32P);
	reg.register(I64P);
	reg.register(F32P);
	reg.register(F64P);
	reg.register(Varint);
	reg.register(Varlong);
}
