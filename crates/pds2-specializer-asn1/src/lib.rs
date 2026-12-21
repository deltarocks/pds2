use genco::lang::Rust;
use pds2_core::specializer::expr::ValueModel;
use pds2_core::specializer::{
	AstHir, Codec, Facets, FunctionCodegen, NativeLayout, Registry, RustDefault, RustIo, RustShared, RustWireCodec,
	StructCodegen, WireCodec,
};
use pds2_specializer_bytes::register_codec;

mod choice;
mod code;
mod enumerated;
mod primitive;
mod structured;
mod tagged;
mod tags;
mod wire;

use choice::Choice;
use enumerated::Enumerated;
use primitive::{Prim, Primitive};
use structured::{Sequence, SequenceOf};
use tagged::Tagged;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rules {
	Ber,
	Der,
}

impl Rules {
	fn module(self) -> &'static str {
		match self {
			Rules::Ber => "ber",
			Rules::Der => "der",
		}
	}
}

const IO: RustIo = RustIo {
	input: ("crate::pds", "Input"),
	output: ("crate::pds", "Output"),
	from_slice: "new",
	backing: None,
};

pub struct Der;

impl WireCodec for Der {
	const NAME: &'static str = "der";
	const WIRE: pds2_core::specializer::Wire = pds2_core::specializer::Wire::Bytes;
}

impl Codec<RustDefault> for Der {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustDefault> for Der {
	const IO: RustIo = IO;
}

pub struct Ber;

impl WireCodec for Ber {
	const NAME: &'static str = "ber";
	const WIRE: pds2_core::specializer::Wire = pds2_core::specializer::Wire::Bytes;
}

impl Codec<RustDefault> for Ber {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustDefault> for Ber {
	const IO: RustIo = IO;
}

trait Asn1Codec: WireCodec {
	const RULES: Rules;
}

impl Asn1Codec for Der {
	const RULES: Rules = Rules::Der;
}

impl Asn1Codec for Ber {
	const RULES: Rules = Rules::Ber;
}

trait Specializer:
	AstHir
	+ NativeLayout
	+ StructCodegen<Rust, RustDefault>
	+ StructCodegen<Rust, RustShared>
	+ FunctionCodegen<Rust, Der, RustDefault>
	+ FunctionCodegen<Rust, Ber, RustDefault>
	+ pds2_core::codec::CodecLowering
	+ Clone
	+ 'static
{
}

impl<S> Specializer for S where
	S: AstHir
		+ NativeLayout
		+ StructCodegen<Rust, RustDefault>
		+ StructCodegen<Rust, RustShared>
		+ FunctionCodegen<Rust, Der, RustDefault>
		+ FunctionCodegen<Rust, Ber, RustDefault>
		+ pds2_core::codec::CodecLowering
		+ Clone
		+ 'static
{
}

fn specializer<S: Specializer>(reg: &mut Facets, name: &str, s: S) {
	reg.register_asthir(name, s.clone());
	reg.register_layout(name, s.clone());
	reg.register_codegen::<pds2_core::specializer::RustDefault>(name, s.clone());
	reg.register_codegen::<pds2_core::specializer::RustShared>(name, s.clone());
	reg.register_functions::<Der, pds2_core::specializer::RustDefault>(name, s.clone());
	reg.register_functions::<Ber, pds2_core::specializer::RustDefault>(name, s.clone());
	reg.register_codec_lowering(name, "der", s.clone());
	reg.register_codec_lowering(name, "ber", s);
}

fn valued<S: Specializer + ValueModel>(reg: &mut Facets, name: &str, s: S) {
	specializer(reg, name, s.clone());
	reg.register_value(name, s);
}

fn structured<
	S: AstHir
		+ FunctionCodegen<Rust, Der, RustDefault>
		+ FunctionCodegen<Rust, Ber, RustDefault>
		+ pds2_core::codec::CodecLowering
		+ pds2_core::struct_ir::StructLowering
		+ Clone
		+ 'static,
>(
	reg: &mut Facets,
	name: &str,
	s: S,
) {
	reg.register_asthir(name, s.clone());
	reg.register_struct_lowering(name, s.clone());
	reg.register_functions::<Der, pds2_core::specializer::RustDefault>(name, s.clone());
	reg.register_functions::<Ber, pds2_core::specializer::RustDefault>(name, s.clone());
	reg.register_codec_lowering(name, "der", s.clone());
	reg.register_codec_lowering(name, "ber", s);
}

fn register_natives(reg: &mut Facets) {
	for (name, prim) in [
		("asn1_boolean", Prim::Boolean),
		("asn1_integer", Prim::Integer),
		("asn1_octet_string", Prim::OctetString),
		("asn1_string", Prim::String),
		("asn1_any", Prim::Any),
	] {
		specializer(reg, name, Primitive { prim });
	}
	for (name, prim) in [
		("asn1_object_identifier", Prim::Oid),
		("asn1_relative_oid", Prim::RelativeOid),
		("asn1_utc_time", Prim::UtcTime),
		("asn1_generalized_time", Prim::GeneralizedTime),
	] {
		valued(reg, name, Primitive { prim });
	}
	valued(reg, "asn1_null", Primitive { prim: Prim::Null });
	valued(
		reg,
		"asn1_bit_string",
		Primitive {
			prim: Prim::BitString,
		},
	);

	structured(reg, "asn1_enumerated", Enumerated);
	reg.register_codegen::<pds2_core::specializer::RustDefault>("asn1_enumerated", Enumerated);
	reg.register_codegen::<pds2_core::specializer::RustShared>("asn1_enumerated", Enumerated);

	for (name, set) in [("asn1_sequence", false), ("asn1_set", true)] {
		let s = Sequence { set };
		structured(reg, name, s);
		reg.register_codegen::<pds2_core::specializer::RustDefault>(name, s);
		reg.register_codegen::<pds2_core::specializer::RustShared>(name, s);
		reg.register_value(name, s);
	}

	structured(reg, "asn1_sequence_of", SequenceOf { set: false });
	structured(reg, "asn1_set_of", SequenceOf { set: true });
	structured(reg, "asn1_choice", Choice);
	structured(reg, "asn1_explicit", Tagged { explicit: true });
	structured(reg, "asn1_implicit", Tagged { explicit: false });
}

const PRELUDE: &str = include_str!("../asn1.pds");

pub fn register(reg: &mut Registry) {
	let library = reg.library("asn1");
	library
		.set_prelude(PRELUDE)
		.register_function("oid", primitive::OidFunction);
	register_natives(library);
	register_codec::<Der>(reg);
	register_codec::<Ber>(reg);
}
