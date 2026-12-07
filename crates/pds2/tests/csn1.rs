use anyhow::{Result, anyhow};

use pds2_core::mir::{self, TypeMap};

const SCHEMA: &str = include_str!("../../csn1-tests/csn1.pds");

fn compile(def: &str) -> Result<TypeMap> {
	let reg = pds2::registry();
	let ast = pds2_core::ast::parse(&format!("{SCHEMA} {def}")).map_err(|e| anyhow!("{e}"))?;
	mir::from_hir(&pds2_core::hir::parse_ast(ast, &reg)?, &reg)
}

fn err(def: &str) -> String {
	format!("{:#}", compile(def).expect_err("should be rejected"))
}

const SYNTHETIC: &str = "Synthetic((kind: none, header: (), n: 1, items: [ITEM], reserved: (), deltas: [], flag: false))";

#[test]
fn the_schema_compiles() {
	compile("").unwrap();
}

#[test]
fn choices_must_tell_their_arms_apart() {
	let e = err(
		r#"def(Bad) => choice { variant(a, bits: 'b0); variant(b, bits: 'b01); };
		def(bad) => const(value: Bad(deserialized(b"\x00")));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
	let e = err(
		r#"def(Bad) => choice(lh: true) { variant(a, bits: 'b1); variant(b, bits: 'b10); };
		def(bad) => const(value: Bad(deserialized(b"\x00")));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
}

#[test]
fn nibble_and_byte_strings_are_bit_patterns() {
	compile(
		r#"def(Wide) => choice { variant(a, bits: 'h0); variant(b, bits: 'x80); variant(c, bits: 'b1 .. 'b1); };
		def(w) => const(value: Wide(deserialized('x80)));"#,
	)
	.unwrap();
	let e = err(
		r#"def(Bad) => choice { variant(a, bits: 'h8); variant(b, bits: 'b1000); };
		def(bad) => const(value: Bad(deserialized(b"\x00")));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
}

#[test]
fn patterns_are_bit_strings() {
	let e = err(r#"def(Bad) => choice { variant(a, bits: "0"); variant(b, bits: "1"); };"#);
	assert!(e.contains("bit string like 'b01"), "{e}");
	let e = err(r#"def(Bad) => fixed(bits: "01");
		def(bad) => const(value: Bad(deserialized(b"\x00")));"#);
	assert!(e.contains("bit string like 'b01"), "{e}");
}

#[test]
fn decoding_bits_rejects_whole_octets_left_over() {
	let e =
		err(r#"def(x) => const(value: rr::Si3RestOctets(deserialized(b"\x2b\x2b\x2b\x2b\x00")));"#);
	assert!(e.contains("8 bits are left"), "{e}");
}

#[test]
fn values_must_fit_their_bits() {
	let value = SYNTHETIC.replace("ITEM", "16");
	let e = err(&format!(
		"def(x) => const(value: Synthetic(deserialized(serialized({value}))));"
	));
	assert!(e.contains("doesn't fit the 4 bits"), "{e}");
	let value = SYNTHETIC.replace("ITEM", "15");
	compile(&format!(
		"def(x) => const(value: Synthetic(deserialized(serialized({value}))));"
	))
	.unwrap();
}

#[test]
fn byte_functions_refuse_bit_encodings() {
	let value = SYNTHETIC.replace("ITEM", "1");
	let e = err(&format!(
		"import(\"specializer:bytes\", serialized as serialized_bytes); @scalar bytes def_native(octets); def(x) => const(value: octets(serialized_bytes({value})));"
	));
	assert!(e.contains("doesn't write bytes"), "{e}");
}
