use pds2_core::specializer::Registry;

pub fn registry() -> Registry {
	let mut reg = Registry::default();
	pds2_specializer_bytes::register(&mut reg);
	pds2_specializer_bits::register(&mut reg);
	pds2_specializer_generic::register(&mut reg);
	pds2_specializer_protodef::register(&mut reg);
	pds2_specializer_protobuf::register(&mut reg);
	pds2_specializer_csn1::register(&mut reg);
	pds2_specializer_bifrostlink::register(&mut reg);
	pds2_specializer_asn1::register(&mut reg);
	reg
}
