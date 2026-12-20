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

fn render_output(out: &GeneratorOutput) -> String {
	let mut entries: Vec<_> = out
		.iter()
		.map(|(p, s)| (p.to_string_lossy().into_owned(), s.as_str()))
		.collect();
	entries.sort_by(|a, b| a.0.cmp(&b.0));
	entries
		.into_iter()
		.map(|(p, s)| format!("=== {p} ===\n{s}"))
		.collect::<Vec<_>>()
		.join("\n")
}

#[test]
fn crossing_wires_needs_a_crossing_native() {
	let report = [
		(
			"bits inside bytes",
			err("def(Bad) => container { field(a) => uint8(size: 3); };"),
		),
		(
			"bytes inside bits",
			err("def(Bad) => bits_container { field(a) => u16be; };"),
		),
	]
	.map(|(k, v)| format!("[{k}]\n{v}"))
	.join("\n\n");
	insta::assert_snapshot!(report);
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
	insta::assert_snapshot!(render_output(&out));
}
