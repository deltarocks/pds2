use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use pds2_core::definition::{self, DefinitionUse};
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeMap};
use pds2_core::module::{ModuleSpec, parse_program};

const SCHEMA: &str = r#"import("specializer:bytes", u8, u16be, serialized, deserialized);
import("specializer:protobuf", bytes);
import("specializer:protodef", container);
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
	pds2_core::generator::rust::generate(types, &mut rust, &reg, None, None, uses).unwrap();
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
	let tests = &generate(&compiled).0[&PathBuf::from("tests.rs")];
	assert!(tests.contains("fn ns_pairs()"), "{tests}");
	let e = err(r#"test(pairs) {
			val(sample) => Pair(a: 1, b: 300);
			equals(encodes, bytes(serialized(sample)), b"\x01\x01\x2d");
		};"#);
	assert!(
		e.contains("test(pairs) equals(encodes)") && e.contains("is not b\"\\x01\\x01-\""),
		"{e}"
	);
	let e = err("test(t) { roundtrips(r, b\"\\x01\"); };");
	assert!(
		e.contains("roundtrips(r)") && e.contains("needs a type"),
		"{e}"
	);
	let e = err("test(t) { equals(a, u8(1), u16be(1)); };");
	assert!(e.contains("is a u8") && e.contains("is a u16be"), "{e}");
	let e = err("test(t) { expect(a, u8(1)); };");
	assert!(e.contains("unknown test statement \"expect\""), "{e}");
	let e = err("test(t) { equals(a, u8(1), u8(1)); equals(a, u8(2), u8(2)); };");
	assert!(e.contains("check a declared twice"), "{e}");
	let e = err("test(t) { equals(a, u8(1), u8(1)); }; test(t) { equals(b, u8(1), u8(1)); };");
	assert!(e.contains("test t is declared twice"), "{e}");
	let e = err("test(t) {};");
	assert!(e.contains("a test holds at least one check"), "{e}");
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
	let tests = &rust[&PathBuf::from("tests.rs")];
	assert!(tests.contains("#[test]\nfn pairs()"), "{tests}");
	assert!(
		tests.contains("super::pair::serialize_bytes(&value, &mut output)"),
		"{tests}"
	);
	assert!(
		tests.contains("super::pair::deserialize_bytes(&mut input)"),
		"{tests}"
	);
	assert!(rust[&PathBuf::from("mod.rs")].contains("#[cfg(test)]\nmod tests;"));
	let tests = &ts[&PathBuf::from("tests.test.ts")];
	assert!(tests.contains("Deno.test(\"pairs\""), "{tests}");
	assert!(tests.contains("pds$Pair.deserialize(input)"), "{tests}");
	assert!(
		tests.contains("assertEquals(input.remaining(), 0"),
		"{tests}"
	);
	let (out, ts) = generate(&compile("").unwrap());
	assert!(!out.contains_key(&PathBuf::from("tests.rs")));
	assert!(!ts.contains_key(&PathBuf::from("tests.test.ts")));
}

#[test]
fn unused_vals_are_rejected() {
	let e = err("test(t) { val(x) => u8(1); val(y) => u8(2); equals(a, x, u8(1)); };");
	assert!(e.contains("val y is never used"), "{e}");
}

#[test]
fn rejects_needs_a_failing_codec_call() {
	compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01"))); };"#).unwrap();
	compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01")), "Pair"); };"#).unwrap();
	let e = err(r#"test(t) { rejects(fine, Pair(deserialized(b"\x01\x00\x02"))); };"#);
	assert!(
		e.contains("rejects(fine)") && e.contains("is accepted"),
		"{e}"
	);
	let e = err("test(t) { rejects(typo, Pair(a: 1, c: 2)); };");
	assert!(
		e.contains("fails before any serialized or deserialized"),
		"{e}"
	);
	let e = err(r#"test(t) { rejects(other, Pair(deserialized(b"\x01")), "nope"); };"#);
	assert!(e.contains("not \"nope\""), "{e}");
	let (rust, ts) =
		generate(&compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01"))); };"#).unwrap());
	let tests = &rust[&PathBuf::from("tests.rs")];
	assert!(
		tests.contains("thrown(super::pair::deserialize_bytes(&mut input), crate::pds::NotEnoughData {"),
		"{tests}"
	);
	let tests = &ts[&PathBuf::from("tests.test.ts")];
	assert!(tests.contains("assertThrows(() =>"), "{tests}");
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
	assert!(e.contains("variant banned of Rebuilt_value throws, it has no value"), "{e}");
}
