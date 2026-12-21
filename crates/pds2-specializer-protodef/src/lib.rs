use pds2_core::specializer::{Facets, Registry};

pub mod container;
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
	reg.register_struct_lowering("container", Container);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("container", Container);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("container", Container);
	reg.register_value("container", Container);
	reg.register_codec_lowering("container", "bytes", Container);

	reg.register_asthir("union", Union);
	reg.register_struct_lowering("union", Union);
	reg.register_rust_codegen("union", Union);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("union", Union);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("union", Union);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("union", Union);
	reg.register_value("union", Union);
	reg.register_codec_lowering("union", "bytes", Union);

	reg.register_asthir("array", Array);
	reg.register_struct_lowering("array", Array);
	reg.register_rust_codegen("array", Array);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("array", Array);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("array", Array);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("array", Array);
	reg.register_codec_lowering("array", "bytes", Array);

	reg.register_asthir("map", MapP);
	reg.register_struct_lowering("map", MapP);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("map", MapP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("map", MapP);
	reg.register_codec_lowering("map", "bytes", MapP);

	reg.register_struct_lowering("option", OptionP);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("option", OptionP);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("option", OptionP);
	reg.register_codec_lowering("option", "bytes", OptionP);

	reg.register_asthir("bitfield", Bitfield);
	reg.register_struct_lowering("bitfield", Bitfield);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("bitfield", Bitfield);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bitfield", Bitfield);
	reg.register_codec_lowering("bitfield", "bytes", Bitfield);

	reg.register_asthir("bitflags", Bitflags);
	reg.register_struct_lowering("bitflags", Bitflags);
	#[cfg(not(prefer_ir))]
	{
		reg.register_rust_codegen("bitflags", Bitflags);
		reg.register_codegen::<pds2_core::specializer::TsDefault>("bitflags", Bitflags);
	}
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("bitflags", Bitflags);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("bitflags", Bitflags);
	reg.register_value("bitflags", Bitflags);
	reg.register_codec_lowering("bitflags", "bytes", Bitflags);

	reg.register_struct_lowering("buffer", Buffer);
	reg.register_rust_codegen("buffer", Buffer);
	reg.register_codegen::<pds2_core::specializer::TsDefault>("buffer", Buffer);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("buffer", Buffer);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("buffer", Buffer);
	reg.register_codec_lowering("buffer", "bytes", Buffer);

	reg.register_struct_lowering("pstring", PString);
	reg.register_rust_functions::<pds2_specializer_bytes::Bytes>("pstring", PString);
	reg.register_functions::<pds2_specializer_bytes::Bytes, pds2_core::specializer::TsDefault>("pstring", PString);
	reg.register_codec_lowering("pstring", "bytes", PString);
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
