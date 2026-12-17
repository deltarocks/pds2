use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};

const SCHEMA: &str = r#"import("specializer:bytes", u8, u32be);
import("specializer:protodef", container, union);
import("specializer:csn1", container as bits_container, uint8, flag, choice, spare, bits_to);
output(model) { repr(lean::model) { codec(selection) { def(Header); }; }; };
def(Flags) { mangle; } => bits_to(octets: 1) => choice {
	variant(request, bits: 'b0) => bits_container {
		field(target) => uint8(size: 2);
		field(has_rid) => flag(size: 1);
		field(reserved) => spare(size: 4);
	};
	variant(response, bits: 'b1) => bits_container {
		field(reserved) => spare(size: 7);
	};
};
def(Header) => container {
	virtual_field(flags, value: match(./body) {
		(request: $r) => (request: (target: ./$r/target/@tag, has_rid: HAS_RID, reserved: ()));
		(response: $r) => (response: (reserved: ()));
	}) => Flags;
	field(body) => union(tag: ../flags) {
		variant(request, match: (request: $f)) => container {
			field(target) => union(tag: ../../$f/target) {
				variant(service, match: 0) => u32be;
				variant(cap, match: 1) => u8;
			};
			field(rid) => union(tag: ../../$f/has_rid) {
				variant(none, match: false);
				variant(some, match: true) => u8;
			};
		};
		variant(response, match: (response: $f)) => container {
			field(from) => u8;
		};
	};
};"#;

fn model(schema: &str) -> Result<String> {
	let reg = pds2::registry();
	let files: BTreeMap<String, String> = [("root.pds".to_owned(), schema.to_owned())].into();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	let types = mir::from_hir(&program.ns, &reg)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::lean::generate(&types, &mut out, &reg)?;
	Ok(out[&PathBuf::from("./model/Model.lean")].clone())
}

#[test]
fn virtual_fields_are_proved_against_the_tags_they_feed() {
	let lean = model(&SCHEMA.replace("HAS_RID", "./$r/rid/@tag")).unwrap();
	for expected in [
		"@[simp] def Header.flags (v : Header) : Flags :=",
		"has_rid := (HeaderBodyRequestRid.tag r.rid)",
		"@[simp] def HeaderBody.Selected (flags : Flags) (v : HeaderBody) : Prop :=",
		"  | .request f, .request value => HeaderBodyRequest.Selected f.target f.has_rid value",
		"  if tag = 0 then Option.some .service else",
		"  HeaderBody.Selected (Header.flags v) v.body",
		"theorem Header.virtual_fields_select (v : Header) : Header.Selected v := by",
		"theorem Header.virtual_fields_determined (flags : Flags) (v : Header) : HeaderBody.Selected flags v.body -> flags = Header.flags v := by",
		"@[simp] theorem HeaderBodyRequestRid.select_iff",
		"abbrev FlagsValueRequestTarget := Fin 4",
		"abbrev U32be := Fin 4294967296",
		"    cases f0 <;> simp",
		"  «from» : U8",
	] {
		assert!(lean.contains(expected), "{expected}\n{lean}");
	}
	assert!(!lean.contains("sorry"), "{lean}");
}

#[test]
fn the_reconstruction_is_modelled_as_written() {
	let lean = model(&SCHEMA.replace("HAS_RID", "true")).unwrap();
	assert!(lean.contains("has_rid := true"), "{lean}");
}

#[test]
fn a_model_needs_roots() {
	let e = model(&SCHEMA.replace("HAS_RID", "true").replace("codec(selection) { def(Header); };", "")).unwrap_err();
	assert!(format!("{e:#}").contains("no type is a root"), "{e:#}");
}

#[test]
fn a_model_proves_something() {
	let e = model(
		r#"import("specializer:bytes", u8);
		import("specializer:protodef", container);
		output(model) { repr(lean::model) { codec(selection) { def(Plain); }; }; };
		def(Plain) => container { field(a) => u8; };"#,
	)
	.unwrap_err();
	assert!(format!("{e:#}").contains("nothing would be proved"), "{e:#}");
}

#[test]
fn a_model_has_no_codecs() {
	let e = model(
		&SCHEMA
			.replace("HAS_RID", "true")
			.replace("codec(selection)", "codec(bytes)"),
	)
	.unwrap_err();
	assert!(format!("{e:#}").contains("has no codec \"bytes\", it has [\"selection\", \"totality\"]"), "{e:#}");
}

#[test]
fn totality_is_its_own_codec() {
	let schema = SCHEMA.replace("HAS_RID", "./$r/rid/@tag");
	let plain = model(&schema).unwrap();
	assert!(!plain.contains("select_total"), "{plain}");
	let lean = model(&schema.replace(
		"codec(selection) { def(Header); };",
		"codec(selection) { def(Header); }; codec(totality) { def(Header); };",
	))
	.unwrap();
	for expected in [
		"theorem HeaderBodyRequestTarget.select_total (tag : FlagsValueRequestTarget) : Not (HeaderBodyRequestTarget.select tag = Option.none) := by",
		"theorem HeaderBodyRequestRid.tag_injective (a b : HeaderBodyRequestRid) : a.tag = b.tag -> a.arm = b.arm := by",
	] {
		assert!(lean.contains(expected), "{expected}\n{lean}");
	}
}
