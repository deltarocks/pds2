use genco::lang::Rust;
use pds2_core::specializer::expr::ValueModel;
use pds2_core::specializer::{AstHir, Facets, NativeCodegen, NativeLayout, Registry};
use pds2_specializer_bytes::{Encoder, register_encoder};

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
	fn der(self) -> bool {
		self == Rules::Der
	}
	fn module(self) -> &'static str {
		match self {
			Rules::Ber => "ber",
			Rules::Der => "der",
		}
	}
}

fn specializer<S>(reg: &mut Facets, name: &str, s: S)
where
	S: AstHir + NativeLayout + NativeCodegen<Rust> + Encoder + Clone + 'static,
{
	reg.register_asthir(name, s.clone());
	reg.register_layout(name, s.clone());
	reg.register_codegen::<Rust>(name, s.clone());
	register_encoder(reg, name, s);
}

fn valued<S>(reg: &mut Facets, name: &str, s: S)
where
	S: AstHir + NativeLayout + NativeCodegen<Rust> + Encoder + ValueModel + Clone + 'static,
{
	specializer(reg, name, s.clone());
	reg.register_value(name, s);
}

fn register_rules(reg: &mut Facets, rules: Rules) {
	for (name, prim) in [
		("asn1_boolean", Prim::Boolean),
		("asn1_integer", Prim::Integer),
		("asn1_octet_string", Prim::OctetString),
		("asn1_string", Prim::String),
		("asn1_any", Prim::Any),
	] {
		specializer(reg, name, Primitive { prim, rules });
	}
	for (name, prim) in [
		("asn1_object_identifier", Prim::Oid),
		("asn1_relative_oid", Prim::RelativeOid),
		("asn1_utc_time", Prim::UtcTime),
		("asn1_generalized_time", Prim::GeneralizedTime),
	] {
		valued(reg, name, Primitive { prim, rules });
	}
	valued(
		reg,
		"asn1_null",
		Primitive {
			prim: Prim::Null,
			rules,
		},
	);
	valued(
		reg,
		"asn1_bit_string",
		Primitive {
			prim: Prim::BitString,
			rules,
		},
	);
	valued(reg, "asn1_enumerated", Enumerated { rules });
	valued(reg, "asn1_sequence", Sequence { set: false, rules });
	valued(reg, "asn1_set", Sequence { set: true, rules });
	valued(reg, "asn1_sequence_of", SequenceOf { set: false, rules });
	valued(reg, "asn1_set_of", SequenceOf { set: true, rules });
	valued(reg, "asn1_choice", Choice);
	valued(
		reg,
		"asn1_explicit",
		Tagged {
			explicit: true,
			rules,
		},
	);
	valued(
		reg,
		"asn1_implicit",
		Tagged {
			explicit: false,
			rules,
		},
	);
}

const PRELUDE: &str = include_str!("../asn1.pds");

pub fn register(reg: &mut Registry) {
	for (name, rules) in [("asn1_der", Rules::Der), ("asn1_ber", Rules::Ber)] {
		let library = reg.library(name);
		library
			.set_prelude(PRELUDE)
			.register_function("oid", primitive::OidFunction);
		register_rules(library, rules);
	}
}
