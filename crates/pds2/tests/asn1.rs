use std::path::Path;

use anyhow::{Result, anyhow};
use pds2_core::mir::{self, TypeMap};
use pds2_core::specializer::Registry;
use pds2_core::specializer::expr::Elaborator;
use pds2_specializer_bytes::Encoding;

const IMPORTS: &str = r#"import("specializer:asn1_der", choice, integer, any, sequence, set, explicit, implicit, octet_string, printable_string, object_identifier, utc_time, generalized_time, relative_oid, oid);
import("specializer:bytes", serialized, deserialized);"#;

const DER: &str = "der.pds";
const BER: &str = "ber.pds";

fn schema(root: &str, reg: &Registry) -> Result<TypeMap> {
	let path = Path::new(env!("CARGO_MANIFEST_DIR"))
		.join("../asn1-tests")
		.join(root);
	let (loader, root) = pds2_core::module::FsLoader::for_file(&path)?;
	let program = pds2_core::module::parse_program(&root, None, &loader, reg)?;
	mir::from_hir(&program.ns, reg)
}

fn reencode(root: &str, ty: &str, bytes: &[u8]) -> Result<Vec<u8>> {
	let reg = pds2::registry();
	let types = schema(root, &reg)?;
	let elab = Elaborator::new(&types, &reg);
	let enc = Encoding::new(&elab);
	let value = enc.decode_root(elab.resolve_name(ty)?, bytes)?;
	enc.encode_root(&value)
}

fn compile(def: &str) -> Result<TypeMap> {
	let reg = pds2::registry();
	let ast = pds2_core::ast::parse(&format!("{IMPORTS} {def}")).map_err(|e| anyhow!("{e}"))?;
	mir::from_hir(&pds2_core::hir::parse_ast(ast, &reg)?, &reg)
}

fn err(def: &str) -> String {
	format!("{:#}", compile(def).expect_err("should be rejected"))
}

#[test]
fn the_schema_compiles_under_both_rules() {
	schema(BER, &pds2::registry()).unwrap();
	schema(DER, &pds2::registry()).unwrap();
}

#[test]
fn der_sorts_what_ber_keeps_in_order() {
	let record = b"\x31\x07\x80\x01\x05\x83\x02\x01\xa0";
	let declared = b"\x31\x07\x83\x02\x01\xa0\x80\x01\x05";
	assert_eq!(reencode(DER, "Record", record).unwrap(), record);
	assert_eq!(reencode(BER, "Record", record).unwrap(), declared);
}

#[test]
fn choices_need_distinct_tags() {
	let e = err(
		r#"def(Bad) => choice { variant(a) => integer; variant(b) => integer; };
		const(bad) => Bad(deserialized(b"\x02\x01\x00"));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
	let e = err(
		r#"def(Bad) => choice { variant(a) => any; variant(b) => integer; };
		const(bad) => Bad(deserialized(b"\x02\x01\x00"));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
}

#[test]
fn absent_members_must_not_shadow_the_next_ones() {
	let e = err(
		r#"def(Bad) => sequence { optional(a) => integer; default(b, value: 1) => explicit(number: 0) => integer; field(c) => integer; };
		const(bad) => Bad(deserialized(b"\x30\x03\x02\x01\x00"));"#,
	);
	assert!(e.contains("may be absent"), "{e}");
	compile(
		r#"def(Fine) => sequence { optional(a) => explicit(number: 0) => integer; field(b) => integer; optional(c) => integer; };
		const(fine) => Fine(deserialized(b"\x30\x03\x02\x01\x00"));"#,
	)
	.unwrap();
}

#[test]
fn sets_need_distinct_tags() {
	let e = err(
		r#"def(Bad) => set { field(a) => integer; optional(b) => integer; };
		const(bad) => Bad(deserialized(b"\x31\x03\x02\x01\x00"));"#,
	);
	assert!(e.contains("can't be told apart"), "{e}");
	let e = err(r#"def(Bad) => set { field(a) => any; };
		const(bad) => Bad(deserialized(b"\x31\x02\x05\x00"));"#);
	assert!(e.contains("no tag to tell it apart"), "{e}");
}

#[test]
fn implicit_tags_replace_a_tag() {
	let e = err(r#"def(Pick) => choice { variant(a) => integer; };
		def(Bad) => implicit(number: 0) => Pick;
		const(bad) => Bad(deserialized(b"\x80\x01\x00"));"#);
	assert!(e.contains("tag it `explicit`"), "{e}");
	compile(
		r#"def(Pick) => choice { variant(a) => integer; };
		def(Fine) => explicit(number: 0) => Pick;
		const(fine) => Fine(deserialized(b"\xa0\x03\x02\x01\x00"));"#,
	)
	.unwrap();
}

#[test]
fn only_asn1_types_nest() {
	let e = err(r#"@scalar u8 @encoding bytes::be def_native(u8);
		def(Bad) => sequence { field(a) => u8; };
		const(bad) => Bad(deserialized(b"\x30\x01\x00"));"#);
	assert!(e.contains("is not an ASN.1 type"), "{e}");
}

#[test]
fn values_are_checked_at_compile_time() {
	let e = err(r#"const(bad) => octet_string(serialized(printable_string("a@b")));"#);
	assert!(e.contains("is not a valid"), "{e}");
	let e = err(r#"const(bad) => octet_string(serialized(object_identifier(oid("3.1"))));"#);
	assert!(e.contains("[3, 1] is not a valid object_identifier"), "{e}");
	let e = err(r#"const(bad) => object_identifier(oid("1.02"));"#);
	assert!(e.contains("is not dotted arcs"), "{e}");
	let e = err(r#"const(bad) => object_identifier("1.2");"#);
	assert!(
		e.contains("is written as `oid(\"1.2.3\")` or a list of arcs"),
		"{e}"
	);
	let e = err(r#"const(bad) => relative_oid([]);"#);
	assert!(e.contains("is not a valid relative_oid"), "{e}");
	let e = err(r#"const(bad) => octet_string(serialized(utc_time("2501020304Z")));"#);
	assert!(e.contains("is not a valid"), "{e}");
	let e = err(r#"const(bad) => utc_time("251302030405Z");"#);
	assert!(e.contains("is not a valid utc_time"), "{e}");
	let e = err(r#"const(bad) => generalized_time(2025);"#);
	assert!(e.contains("is written as its text"), "{e}");
	let e = err(
		r#"const(bad) => integer(deserialized(b"\x02\x09\x01\x00\x00\x00\x00\x00\x00\x00\x00"));"#,
	);
	assert!(e.contains("doesn't fit"), "{e}");
}

#[test]
fn object_identifiers_print_and_read_back() {
	let reg = pds2::registry();
	let schema = format!("{IMPORTS} def(Id) => object_identifier;");
	let der = b"\x06\x03\x88\x37\x03";
	let text = pds2_cli::decode(pds2_cli::Schema::Text(&schema), "Id", der, &reg).unwrap();
	let again = pds2_cli::encode(pds2_cli::Schema::Text(&schema), None, &text, &reg).unwrap();
	assert_eq!(text, "Id([2, 999, 3])\n");
	assert_eq!(again, der, "{text}");
	let types = compile(
		r#"def(Id) => object_identifier;
		const(id) => Id(oid("2.999.3"));
		const(id_der) => octet_string(serialized(Id(oid("2.999.3"))));"#,
	)
	.unwrap();
	let value = |name: &str| {
		let def = types
			.0
			.values()
			.find(|d| d.name.readable_name() == name)
			.unwrap();
		let mir::TypeKind::Native(n) = &def.kind else {
			panic!("{name} is a const");
		};
		format!("{:?}", n.ref_args)
	};
	assert!(
		value("id_der").contains("Bytes([6, 3, 136, 55, 3])"),
		"{}",
		value("id_der")
	);
}

#[test]
fn times_print_and_read_back() {
	let reg = pds2::registry();
	let schema = format!("{IMPORTS} def(When) => generalized_time;");
	let der = b"\x18\x1120250102030405.5Z";
	let text = pds2_cli::decode(pds2_cli::Schema::Text(&schema), "When", der, &reg).unwrap();
	let again = pds2_cli::encode(pds2_cli::Schema::Text(&schema), None, &text, &reg).unwrap();
	assert_eq!(text, "When(\"20250102030405.5Z\")\n");
	assert_eq!(again, der, "{text}");
}

#[test]
fn ber_keeps_time_parts_but_not_their_spelling() {
	assert_eq!(
		reencode(BER, "generalized_time", b"\x18\x102025010203,25-05").unwrap(),
		b"\x18\x122025010203.25-0500"
	);
	assert!(reencode(DER, "generalized_time", b"\x18\x102025010203,25-05").is_err());
}
