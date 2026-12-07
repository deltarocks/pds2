use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeMap};
use pds2_core::module::{ModuleSpec, parse_program};

const SCHEMA: &str = r#"import("specializer:bytes", u8, u16, serialized, deserialized);
import("specializer:protobuf", bytes);
import("specializer:protodef", container);
def(Pair) => container { field(a) => u8; field(b) => u16; };
"#;

fn compile(text: &str) -> Result<TypeMap> {
	let files = BTreeMap::from([("root.pds".to_owned(), format!("{SCHEMA}{text}"))]);
	let reg = pds2::registry();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	mir::from_hir(&program.ns, &reg)
}

fn err(text: &str) -> String {
	format!("{:#}", compile(text).expect_err("should be rejected"))
}

#[test]
fn checks_run_at_compile_time() {
	let types = compile(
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
	assert_eq!(types.1.len(), 1);
	assert_eq!(types.1[0].name(), "ns::pairs");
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
	let e = err("test(t) { equals(a, u8(1), u16(1)); };");
	assert!(e.contains("is a u8") && e.contains("is a u16"), "{e}");
	let e = err("test(t) { expect(a, u8(1)); };");
	assert!(e.contains("unknown test statement \"expect\""), "{e}");
	let e = err("test(t) { equals(a, u8(1), u8(1)); equals(a, u8(2), u8(2)); };");
	assert!(e.contains("check a declared twice"), "{e}");
}

#[test]
fn checks_generate_tests_through_the_runtime() {
	let types = compile(
		r#"test(pairs) {
			val(sample) => Pair(a: 1, b: 300);
			equals(decodes, Pair(deserialized(b"\x01\x01\x2c")), sample);
			roundtrips(sample, sample);
		};"#,
	)
	.unwrap();
	let reg = pds2::registry();
	let mut rust = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut rust, &reg, None, None, &[]).unwrap();
	let tests = &rust[&PathBuf::from("tests.rs")];
	assert!(tests.contains("#[test]\nfn pairs()"), "{tests}");
	assert!(
		tests.contains("super::pair::serialize(&value, &mut output)"),
		"{tests}"
	);
	assert!(
		tests.contains("super::pair::deserialize(&mut input)"),
		"{tests}"
	);
	assert!(rust[&PathBuf::from("mod.rs")].contains("#[cfg(test)]\nmod tests;"));
	let mut ts = GeneratorOutput::new();
	pds2_core::generator::typescript::generator(&types, &mut ts, &reg).unwrap();
	let tests = &ts[&PathBuf::from("tests.test.ts")];
	assert!(tests.contains("Deno.test(\"pairs\""), "{tests}");
	assert!(tests.contains("pds$Pair.deserialize(new Input("), "{tests}");
	let plain = compile("").unwrap();
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&plain, &mut out, &reg, None, None, &[]).unwrap();
	assert!(!out.contains_key(&PathBuf::from("tests.rs")));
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
	let types = compile(r#"test(t) { rejects(short, Pair(deserialized(b"\x01"))); };"#).unwrap();
	let reg = pds2::registry();
	let mut rust = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut rust, &reg, None, None, &[]).unwrap();
	let tests = &rust[&PathBuf::from("tests.rs")];
	assert!(
		tests.contains("deserialize(&mut input).is_err()"),
		"{tests}"
	);
	let mut ts = GeneratorOutput::new();
	pds2_core::generator::typescript::generator(&types, &mut ts, &reg).unwrap();
	let tests = &ts[&PathBuf::from("tests.test.ts")];
	assert!(tests.contains("assertThrows(() =>"), "{tests}");
}
