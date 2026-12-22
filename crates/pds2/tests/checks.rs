use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use pds2_core::definition::{self, DefinitionUse};
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeMap};
use pds2_core::module::{ModuleSpec, parse_program};

const SCHEMA: &str = r#"import("specializer:bytes", u8, u16be, serialized, deserialized);
import("specializer:protobuf", bytes);
import("specializer:protodef", container, union);
def(Pair) => container { field(a) => u8; field(b) => u16be; };
"#;

fn compile(text: &str) -> Result<(TypeMap, Vec<DefinitionUse>)> {
	let files = BTreeMap::from([("root.pds".to_owned(), format!("{SCHEMA}{text}"))]);
	let reg = pds2::registry();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	let types = mir::from_hir(&program.ns, &reg)?;
	definition::check(&types, &program.definitions, &reg)?;
	Ok((types, program.definitions))
}

fn generate(compiled: &(TypeMap, Vec<DefinitionUse>)) -> (GeneratorOutput, GeneratorOutput) {
	let (types, uses) = compiled;
	let reg = pds2::registry();
	let mut rust = GeneratorOutput::new();
	pds2_core::generator::rust::generate(types, &mut rust, &reg, None, uses).unwrap();
	let mut ts = GeneratorOutput::new();
	pds2_core::generator::typescript::generator(types, &mut ts, &reg).unwrap();
	definition::generate_typescript(types, uses, &reg, &mut ts).unwrap();
	(rust, ts)
}

fn err(text: &str) -> String {
	match compile(text) {
		Ok(_) => panic!("should be rejected: {text}"),
		Err(e) => format!("{e:#}"),
	}
}

fn format_errors(cases: &[(&str, &str)]) -> String {
	cases
		.iter()
		.map(|(label, src)| format!("[{label}]\n{}", err(src)))
		.collect::<Vec<_>>()
		.join("\n\n")
}

#[test]
fn checks_run_at_compile_time() {
	let compiled = compile(
		r#"namespace(ns) {
			test(pairs) {
				val(sample) => Pair(a: 1, b: 300);
				equals(encodes, bytes(serialized(sample)), b"\x01\x01\x2c");
				equals(decodes, Pair(deserialized(b"\x01\x01\x2c")), sample);
				roundtrips(sample, sample);
			};
		};"#,
	)
	.unwrap();
	assert_eq!(
		compiled.1.iter().filter(|u| u.definition.as_str() == "test").count(),
		1
	);
	insta::assert_snapshot!(
		"checks_namespaced_rust",
		generate(&compiled).0[&PathBuf::from("tests.rs")]
	);
	insta::assert_snapshot!(
		"checks_compile_time_errors",
		format_errors(&[
			(
				"mismatch",
				r#"test(pairs) {
					val(sample) => Pair(a: 1, b: 300);
					equals(encodes, bytes(serialized(sample)), b"\x01\x01\x2d");
				};"#,
			),
			("untyped_roundtrips", "test(t) { roundtrips(r, b\"\\x01\"); };"),
			("mismatched_types", "test(t) { equals(a, u8(1), u16be(1)); };"),
			("unknown_statement", "test(t) { expect(a, u8(1)); };"),
			(
				"duplicate_check",
				"test(t) { equals(a, u8(1), u8(1)); equals(a, u8(2), u8(2)); };",
			),
			(
				"duplicate_test",
				"test(t) { equals(a, u8(1), u8(1)); }; test(t) { equals(b, u8(1), u8(1)); };",
			),
			("empty_test", "test(t) {};"),
			(
				"unused_val",
				"test(t) { val(x) => u8(1); val(y) => u8(2); equals(a, x, u8(1)); };",
			),
		])
	);
}

#[test]
fn checks_generate_tests_through_the_runtime() {
	let (rust, ts) = generate(
		&compile(
			r#"test(pairs) {
			val(sample) => Pair(a: 1, b: 300);
			equals(decodes, Pair(deserialized(b"\x01\x01\x2c")), sample);
			roundtrips(sample, sample);
		};"#,
		)
		.unwrap(),
	);
	insta::assert_snapshot!("checks_generated_rust_tests", rust[&PathBuf::from("tests.rs")]);
	insta::assert_snapshot!("checks_generated_rust_mod", rust[&PathBuf::from("mod.rs")]);
	insta::assert_snapshot!("checks_generated_ts_tests", ts[&PathBuf::from("tests.test.ts")]);
	let (out, ts) = generate(&compile("").unwrap());
	assert!(!out.contains_key(&PathBuf::from("tests.rs")));
	assert!(!ts.contains_key(&PathBuf::from("tests.test.ts")));
}

#[test]
fn rejects_needs_a_failing_codec_call() {
	compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01"))); };"#).unwrap();
	compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01")), "Pair"); };"#).unwrap();
	insta::assert_snapshot!(
		"rejects_errors",
		format_errors(&[
			(
				"accepted",
				r#"test(t) { rejects(fine, Pair(deserialized(b"\x01\x00\x02"))); };"#,
			),
			("fails_before_codec", "test(t) { rejects(typo, Pair(a: 1, c: 2)); };"),
			(
				"wrong_message",
				r#"test(t) { rejects(other, Pair(deserialized(b"\x01")), "nope"); };"#,
			),
		])
	);
	let (rust, ts) =
		generate(&compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01"))); };"#).unwrap());
	insta::assert_snapshot!("rejects_generated_rust", rust[&PathBuf::from("tests.rs")]);
	insta::assert_snapshot!("rejects_generated_ts", ts[&PathBuf::from("tests.test.ts")]);
}

#[test]
fn a_thrown_arm_has_no_value_to_match() {
	let e = err(r#"import("specializer:bytes", u8);
		import("specializer:protodef", container, union);
		import("specializer:generic", throw);
		output() { repr(rust::default) { codec(bytes) { def(Rebuilt); }; }; };
		error(Closed) {};
		def(Rebuilt) => container {
			virtual_field(kind, value: match(./value) {
				(byte: $v) => 1;
				(banned: $v) => 3;
			}) => u8;
			field(value) => union(tag: ../kind) {
				variant(byte, match: 1) => u8;
				variant(banned, match: 3) => throw(Closed);
			};
		};"#);
	insta::assert_snapshot!(e);
}

#[test]
fn computed_values_are_checked_against_the_schema() {
	let rust = |text: &str| {
		let compiled = compile(text)?;
		pds2_core::generator::rust::generate(
			&compiled.0,
			&mut GeneratorOutput::new(),
			&pds2::registry(),
			None,
			&compiled.1,
		)
	};
	let item = "def(Item) => container { field(id) => u8; field(damage) => u8; };";
	for (body, expected) in [
		(
			"container { computed_field(item, value: (id: ./id, damage: 0)) => Item; virtual_field(id, value: ./item/id) => u8; }",
			"not read before it",
		),
		(
			"container { field(id) => u8; computed_field(item, value: (id: ./id)) => Item; }",
			"needs field",
		),
		(
			"container { field(from) => Item; computed_field(item, value: ./from) => Item; }",
			"a number, a bool or a record of them",
		),
		(
			"container { field(tag) => u8; field(v) => union(tag: ../tag) { variant(a, match: 0); default(value: ./id) => Item; }; }",
			"writes its own tag",
		),
		(
			"union(Tag: u8) { variant(a, match: 0); default(value: 3) => Item; }",
			"computed from what the arm holds",
		),
		(
			"union(Tag: u8) { variant(a, match: 0); default(value: ./nothing) => Item; }",
			"field not found",
		),
	] {
		let text = format!(
			"output() {{ repr(rust::default) {{ codec(bytes) {{ def(T); }}; }}; }}; {item} def(T) => {body};"
		);
		let e = format!("{:#}", rust(&text).expect_err(body));
		assert!(e.contains(expected), "{body}: {e}");
	}
}
