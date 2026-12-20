use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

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

fn check_lean(code: &str) {
	let mut child = match Command::new("lean")
		.arg("--stdin")
		.stdin(Stdio::piped())
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
	{
		Ok(child) => child,
		Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
		Err(e) => panic!("failed to spawn lean: {e}"),
	};
	child
		.stdin
		.take()
		.unwrap()
		.write_all(code.as_bytes())
		.unwrap();
	let output = child.wait_with_output().unwrap();
	assert!(
		output.status.success(),
		"lean typecheck failed:\nstdout:\n{}\nstderr:\n{}\n--- code ---\n{code}",
		String::from_utf8_lossy(&output.stdout),
		String::from_utf8_lossy(&output.stderr),
	);
}

fn without_prelude(code: &str) -> &str {
	code.split_once("\nend Codec\n")
		.map_or(code, |(_, rest)| rest.trim_start_matches('\n'))
}

#[test]
fn virtual_fields_are_proved_against_the_tags_they_feed() {
	let lean = model(&SCHEMA.replace("HAS_RID", "./$r/rid/@tag")).unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(lean);
}

#[test]
fn the_reconstruction_is_modelled_as_written() {
	let lean = model(&SCHEMA.replace("HAS_RID", "true")).unwrap();
	insta::assert_snapshot!(lean);
}

#[test]
fn a_model_needs_roots() {
	let e = model(
		&SCHEMA
			.replace("HAS_RID", "true")
			.replace("codec(selection) { def(Header); };", ""),
	)
	.unwrap_err();
	insta::assert_snapshot!(format!("{e:#}"));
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
	insta::assert_snapshot!(format!("{e:#}"));
}

#[test]
fn a_model_rejects_unknown_codecs() {
	let e = model(
		&SCHEMA
			.replace("HAS_RID", "true")
			.replace("codec(selection)", "codec(der)"),
	)
	.unwrap_err();
	insta::assert_snapshot!(format!("{e:#}"));
}

#[test]
fn totality_is_its_own_codec() {
	let schema = SCHEMA.replace("HAS_RID", "./$r/rid/@tag");
	let lean = model(&schema.replace(
		"codec(selection) { def(Header); };",
		"codec(selection) { def(Header); }; codec(totality) { def(Header); };",
	))
	.unwrap();
	// Note: `HeaderBodyRequestTarget` only covers 0 and 1 out of Fin 4, so `select_total`
	// intentionally fails Lean unless all arms are covered; we snapshot the generated theorem.
	insta::assert_snapshot!(lean);
}

#[test]
fn thrown_arms_select_nothing() {
	let throws = SCHEMA
		.replace("HAS_RID", "./$r/rid/@tag")
		.replace(
			r#"import("specializer:protodef", container, union);"#,
			r#"import("specializer:protodef", container, union);
import("specializer:generic", throw);
error(BadTarget) { field(target) => u8; };"#,
		)
		.replace(
			"codec(selection) { def(Header); };",
			"codec(selection) { def(Header); }; codec(totality) { def(Header); };",
		);
	let listed = model(&throws.replace(
		"variant(cap, match: 1) => u8;",
		"variant(cap, match: 1) => u8;
				variant(two, match: 2) => throw(BadTarget(target: 2));
				variant(three, match: 3) => throw(BadTarget(target: 3));",
	))
	.unwrap();
	check_lean(&listed);
	insta::assert_snapshot!("thrown_arms_listed", listed);

	let rest = model(
		r#"import("specializer:bytes", u8, u32be);
		import("specializer:protodef", container, union);
		import("specializer:generic", throw);
		output(model) { repr(lean::model) { codec(selection) { def(Message); }; codec(totality) { def(Message); }; }; };
		error(UnknownKind) { field(kind) => u8; };
		def(Message) => container {
			virtual_field(kind, value: ./body/@tag) => u8;
			field(body) => union(tag: ../kind) {
				variant(ping, match: 0) => u32be;
				variant(pong, match: 1) => u8;
				variant(banned, match: 3) => throw(UnknownKind(kind: 3));
				default => throw(UnknownKind(kind: ../$tag));
			};
		};"#,
	)
	.unwrap();
	check_lean(&rest);
	insta::assert_snapshot!("thrown_arms_rest", rest);
}

#[test]
fn thrown_patterns_select_nothing() {
	let lean = model(
		&SCHEMA
			.replace("HAS_RID", "./$r/rid/@tag")
			.replace(
				r#"import("specializer:protodef", container, union);"#,
				r#"import("specializer:protodef", container, union);
import("specializer:generic", throw);
error(Cancelled) {};"#,
			)
			.replace("variant(request, bits: 'b0)", "variant(request, bits: 'b00)")
			.replace("field(reserved) => spare(size: 4);", "field(reserved) => spare(size: 3);")
			.replace(
				"variant(response, bits: 'b1)",
				"variant(cancel, bits: 'b01) => bits_container {
		field(reserved) => spare(size: 6);
	};
	variant(response, bits: 'b1)",
			)
			.replace(
				"field(body) => union(tag: ../flags) {",
				"field(body) => union(tag: ../flags) {
		variant(cancel, match: (cancel: $f)) => throw(Cancelled);",
			),
	)
	.unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(lean);
}

#[test]
fn bytes_and_bits_codecs_generate_lean_encode_and_decode() {
	let schema = SCHEMA
		.replace("HAS_RID", "./$r/rid/@tag")
		.replace(
			"codec(selection) { def(Header); };",
			"codec(selection) { def(Header); }; codec(bytes) { def(Header); };",
		);
	let lean = model(&schema).unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(without_prelude(&lean));
}

#[test]
fn wire_codecs_cover_protodef_generic_and_protobuf_types() {
	let lean = model(
		r#"import("specializer:bytes", u8, i16le, u32be, varint, bool);
		import("specializer:protodef", container, union, array, map, option, bitfield, bitflags, buffer, pstring);
		import("specializer:generic", padded_to, terminated);
		import("specializer:protobuf", message, enum, int32, string as pb_string);
		output(model) {
			repr(lean::model) {
				codec(bytes) {
					def(Packet);
					def(ProtoMsg);
				};
			};
		};
		def(Flags) => bitflags(Value: u8) {
			flag(a);
			flag(b);
		};
		def(Packed) => bitfield {
			field(hi, size: 4, signed: false);
			field(lo, size: 4, signed: true);
		};
		def(Packet) => container {
			field(num) => i16le;
			field(v) => varint;
			field(opt) => option => u8;
			field(arr) => array(Count: u8) => u32be;
			field(tbl) => map(Count: u8, Key: u8) => pstring(Count: u8);
			field(buf) => buffer(Count: u8);
			field(flags) => Flags;
			field(packed) => Packed;
			field(pad) => padded_to(octets: 4) => u8;
			field(term) => terminated(end: u8(0)) => u8;
		};
		def(Kind) => enum(Tag: int32) {
			value(zero, number: 0);
			value(one, number: 1);
		};
		def(ProtoMsg) => message {
			optional(id, number: 1) => int32;
			implicit(kind, number: 2) => Kind;
			repeated(tags, number: 3) => pb_string;
		};"#,
	)
	.unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(without_prelude(&lean));
}
