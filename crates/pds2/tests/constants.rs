use std::collections::BTreeMap;

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};
use pds2_core::specializer::Registry;

fn generate_with(files: &[(&str, &str)], reg: &Registry) -> Result<GeneratorOutput> {
	let files: BTreeMap<String, String> = files
		.iter()
		.map(|(k, v)| (k.to_string(), v.to_string()))
		.collect();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, reg)?;
	let types = mir::from_hir(&program.ns, reg)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, reg, None, None, &[])?;
	Ok(out)
}

fn generate(files: &[(&str, &str)]) -> Result<GeneratorOutput> {
	generate_with(files, &pds2::registry())
}

fn err(files: &[(&str, &str)]) -> String {
	format!("{:#}", generate(files).expect_err("should be rejected"))
}

const TYPES: &str = r#"import("specializer:bytes", u8);
import("specializer:protodef", array);
"#;

#[test]
fn constants_generate_a_value() {
	let out = generate(&[(
		"root.pds",
		&format!(
			r#"{TYPES}const(answer) => u8(7);
			const(pair) => [1, 2] => array(count: 2) => u8;
			namespace(ns) {{ const(inner) => u8(1); }};"#
		),
	)])
	.unwrap();
	let file = |name: &str| &out[&std::path::PathBuf::from(name)];
	assert!(
		file("answer.rs").contains("pub fn value() -> Ty"),
		"{}",
		file("answer.rs")
	);
	assert!(
		file("pair.rs").contains("pub fn value() -> Ty"),
		"{}",
		file("pair.rs")
	);
	assert!(
		file("ns/inner.rs").contains("pub fn value() -> Ty"),
		"{}",
		file("ns/inner.rs")
	);
	let e = err(&[(
		"root.pds",
		&format!(
			r#"{TYPES}import("specializer:generic", const); def(answer) => const(value: u8(7));"#
		),
	)]);
	assert!(
		e.contains("constants are declared with `const(name) => value`"),
		"{e}"
	);
}

#[test]
fn constants_include_expressions() {
	let inline = generate(&[("root.pds", &format!("{TYPES}const(answer) => u8(7 + 1);"))]).unwrap();
	let included = generate(&[
		(
			"root.pds",
			&format!(r#"{TYPES}const(answer) => include("data/answer.txt");"#),
		),
		("data/answer.txt", r#"u8(include("seven.txt") + 1)"#),
		("data/seven.txt", "7"),
	])
	.unwrap();
	assert_eq!(inline, included);
	let e = err(&[
		(
			"root.pds",
			&format!(r#"{TYPES}const(a) => include("a.txt");"#),
		),
		("a.txt", r#"u8(include("a.txt"))"#),
	]);
	assert!(e.contains("include cycle"), "{e}");
}

#[test]
fn constants_use_the_generic_const() {
	generate(&[(
		"root.pds",
		&format!("{TYPES}def(const) => u8; const(answer) => u8(7);"),
	)])
	.unwrap();
	let e = err(&[("root.pds", &format!("{TYPES}const(answer);"))]);
	assert!(e.contains("const needs a value"), "{e}");
	let e = err(&[("root.pds", &format!("{TYPES}const(a, b) => u8(1);"))]);
	assert!(e.contains("const takes one name"), "{e}");
	let mut reg = Registry::default();
	pds2_specializer_bytes::register(&mut reg);
	let e = format!(
		"{:#}",
		generate_with(&[("root.pds", "const(answer) => 1;")], &reg).expect_err("no generic")
	);
	assert!(e.contains("needs the `generic` specializer library"), "{e}");
}

#[test]
fn constants_include_files_through_parsers() {
	let parsed = generate(&[
		(
			"root.pds",
			r#"import("specializer:protobuf", bytes);
			const(blob) => bytes(include("blob.bin", parser: "bytes"));"#,
		),
		("blob.bin", "ab"),
	])
	.unwrap();
	let inline = generate(&[(
		"root.pds",
		r#"import("specializer:protobuf", bytes); const(blob) => bytes(b"ab");"#,
	)])
	.unwrap();
	assert_eq!(parsed, inline);
	let e = err(&[
		(
			"root.pds",
			r#"import("specializer:protobuf", bytes); const(blob) => bytes(include("blob.bin", parser: "nope"));"#,
		),
		("blob.bin", "ab"),
	]);
	assert!(
		e.contains("no parser \"nope\" is registered (known: bytes)"),
		"{e}"
	);
}
