use std::collections::BTreeMap;

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeMap};
use pds2_core::module::{ModuleSpec, parse_program};

const IMPORTS: &str = r#"
	import("specializer:bytes", u8, u16be);
	import("specializer:protodef", container);
	import("specializer:csn1", container as bits_container, uint8, bits, octets);
"#;

fn compile(body: &str) -> Result<TypeMap> {
	let files = BTreeMap::from([("root.pds".to_owned(), format!("{IMPORTS} {body}"))]);
	let reg = pds2::registry();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	mir::from_hir(&program.ns, &reg)
}

fn err(body: &str) -> String {
	format!("{:#}", compile(body).expect_err("should be rejected"))
}

#[test]
fn crossing_wires_needs_a_crossing_native() {
	let e = err("def(Bad) => container { field(a) => uint8(size: 3); };");
	assert!(e.contains("put `bits =>` before it"), "{e}");
	let e = err("def(Bad) => bits_container { field(a) => u16be; };");
	assert!(e.contains("put `octets =>` before it"), "{e}");
	compile(
		"def(Fine) => container { field(a) => bits => bits_container { field(b) => octets => u16be; }; };",
	)
	.unwrap();
}

#[test]
fn typescript_generates_bits() {
	let types = compile(
		"output() { repr(rust::default) { codec(bytes) { def(Fine); }; }; repr(ts::default) { codec(bytes) { def(Fine); }; }; }; def(Fine) => container { field(a) => bits => bits_container { field(b) => uint8(size: 3); }; };",
	)
	.unwrap();
	let mut out = GeneratorOutput::new();
	pds2_core::generator::typescript::generator(&types, &mut out, &pds2::registry()).unwrap();
	let has_bits_io = out
		.values()
		.any(|src| src.contains("bits.Input") && src.contains("bits.Output"));
	assert!(has_bits_io, "expected bits.Input/Output in generated TS");
}
