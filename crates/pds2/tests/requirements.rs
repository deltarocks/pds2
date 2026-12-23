use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use genco::quote;
use pds2_core::definition::{self, DefinitionUse};
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeMap};
use pds2_core::module::{ModuleSpec, parse_program};
use pds2_core::specializer::{Direction, Registry, RustDefault, RustShared, TsDefault};
use pds2_specializer_asn1::Der;
use pds2_specializer_bits::Bits;
use pds2_specializer_bytes::Bytes;
use pds2_specializer_protobuf::message::Message;

const IMPORTS: &str = r#"import("specializer:bytes", u8, serialized, deserialized);
import("specializer:protodef", container, array, option, pstring);
import("specializer:protobuf", message, double);
"#;

const TYPES: &str = r#"
def(Alias) => blob;
def(Holder) => container { field(n) => u8; field(body) => Alias; };
def(Listed) => array(Count: u8) => Holder;
def(Plain) => container { field(n) => u8; };
"#;

fn compile(reg: &Registry, text: &str) -> Result<(TypeMap, Vec<DefinitionUse>)> {
	let files = BTreeMap::from([("root.pds".to_owned(), format!("{IMPORTS}{text}"))]);
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, reg)?;
	let types = mir::from_hir(&program.ns, reg)?;
	definition::check(&types, &program.definitions, reg)?;
	Ok((types, program.definitions))
}

fn rust(reg: &Registry, text: &str) -> Result<GeneratorOutput> {
	let (types, uses) = compile(reg, text)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, reg, None, &uses)?;
	Ok(out)
}

fn ts(reg: &Registry, text: &str) -> Result<GeneratorOutput> {
	let (types, uses) = compile(reg, text)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::typescript::generator(&types, &mut out, reg)?;
	definition::generate_typescript(&types, &uses, reg, &mut out)?;
	Ok(out)
}

fn file<'o>(out: &'o GeneratorOutput, name: &str) -> &'o str {
	out.get(&PathBuf::from(name))
		.unwrap_or_else(|| panic!("{name} in {:?}", out.keys()))
}

fn snapshot_files(out: &GeneratorOutput, names: &[&str]) -> String {
	names
		.iter()
		.map(|name| format!("=== {name} ===\n{}", file(out, name)))
		.collect::<Vec<_>>()
		.join("\n")
}

fn shared(native: &str) -> String {
	format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Listed); def(Plain); }}; }}; }};
		{native}
		{TYPES}"#
	)
}

const SHARED_BLOB: &str = r#"def_native(blob) {
	repr(rust::shared) {
		codec(bytes) {
			input("crate::pds_native::SharedBacking");
		};
	};
};"#;

#[test]
fn requirements_reach_through_aliases_and_containers() {
	let out = rust(&pds2::registry(), &shared(SHARED_BLOB)).unwrap();
	insta::assert_snapshot!(snapshot_files(
		&out,
		&["holder.rs", "holder_array_inline_u8.rs", "plain.rs"]
	));
}

#[test]
fn generated_wrappers_carry_requirements() {
	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Tagged); def(Node); }}; }}; }};
		{SHARED_BLOB}
		def(Tagged) {{ nominal; }} => blob;
		def(Node) => container {{ field(body) => Tagged; field(next) => option => Node; }};"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(snapshot_files(&out, &["tagged.rs", "node.rs"]));
}

#[test]
fn inputs_of_their_own_reject_requirements() {
	let mut reg = pds2::registry();
	reg.library("protobuf")
		.register_requirement::<Bytes, TsDefault>("message", Direction::Input, |names| {
			names.runtime_type("Interned")
		});
	let text = r#"output() { repr(ts::default) { codec(bytes) { def(Framed); }; }; };
		def(Framed) => message { field(weight, number: 1) => double; };"#;
	let e = format!("{:#}", ts(&reg, text).expect_err("should be rejected"));
	insta::assert_snapshot!(e);
}

#[test]
fn output_requirements_bound_the_sink() {
	let out = rust(
		&pds2::registry(),
		&shared(
			r#"def_native(blob) {
				repr(rust::shared) {
					codec(bytes) {
						output("crate::pds_native::Pooled");
						output("crate::pds_native::Counted");
					};
				};
			};"#,
		),
	)
	.unwrap();
	insta::assert_snapshot!(file(&out, "holder.rs"));
}

#[test]
fn a_requirement_belongs_to_its_repr() {
	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		{SHARED_BLOB}
		{TYPES}"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(file(&out, "holder.rs"));
}

#[test]
fn borrowed_inputs_are_generic_only_when_required() {
	let text = |requirement: &str| {
		format!(
			r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); def(Plain); }}; }}; }};
			output(view) {{ repr(rust::view) {{ codec(bytes) {{ def(Listed); def(Named); }}; }}; }};
			def_native(blob) {{ {requirement} }};
			{TYPES}
			def(Named) => container {{ field(name) => pstring(Count: u8); field(body) => blob; field(n) => u8; field(row) => Row(n: ../n); }};
			def(Row) {{ argument(n) => u8; }} => array(count: ./$n) => u8;"#
		)
	};
	let files = [
		"blob.rs",
		"holder.rs",
		"holder_array_inline_u8.rs",
		"plain.rs",
		"view/named.rs",
		"view/pstring_u8.rs",
	];
	let required = rust(
		&pds2::registry(),
		&text(
			r#"repr(rust::default) { codec(bytes) { input("crate::pds_native::Get"); }; };
			repr(rust::view) { codec(bytes) { input("crate::pds_native::Get"); }; };"#,
		),
	)
	.unwrap();
	insta::assert_snapshot!("borrowed_required", snapshot_files(&required, &files));
	let plain = rust(&pds2::registry(), &text("")).unwrap();
	insta::assert_snapshot!("borrowed_plain", snapshot_files(&plain, &files));
}

#[test]
fn default_outputs_are_generic_only_when_required() {
	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); def(Plain); }}; }}; }};
		def_native(blob) {{
			repr(rust::default) {{
				codec(bytes) {{
					output("crate::pds_native::Pooled");
					size("crate::pds_native::Sizing");
				}};
			}};
		}};
		{TYPES}"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(snapshot_files(
		&out,
		&["blob.rs", "holder.rs", "holder_array_inline_u8.rs", "plain.rs"]
	));
}

#[test]
fn requirement_blocks_are_validated() {
	let reg = pds2::registry();
	let rejected = |native: &str| {
		let text = format!("{native}\n{TYPES}");
		match compile(&reg, &text) {
			Ok(_) => panic!("should be rejected: {text}"),
			Err(e) => format!("{e:#}"),
		}
	};
	let errors = [
		(
			"unknown_codec_for_repr",
			r#"def_native(blob) { repr(rust::shared) { codec(der) { input("X"); }; }; };"#,
		),
		(
			"unknown_repr",
			r#"def_native(blob) { repr(rust::owned) { codec(bytes) { input("X"); }; }; };"#,
		),
		(
			"invalid_item",
			r#"def_native(blob) { repr(rust::shared) { codec(bytes) { def(Holder); }; }; };"#,
		),
		(
			"non_string_arg",
			r#"def_native(blob) { repr(rust::shared) { codec(bytes) { input(X); }; }; };"#,
		),
	]
	.into_iter()
	.map(|(label, native)| format!("[{label}]\n{}", rejected(native)))
	.collect::<Vec<_>>()
	.join("\n\n");
	insta::assert_snapshot!(errors);
}

#[test]
fn typescript_parameters_are_narrowed() {
	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Listed); def(Plain); }}; }}; }};
		def_native(blob) {{
			repr(ts::default) {{
				codec(bytes) {{
					input("RpcInput");
					output("RpcOutput");
				}};
			}};
		}};
		{TYPES}"#
	);
	let out = ts(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(snapshot_files(&out, &["Holder.ts", "Listed.ts", "Plain.ts"]));
}

fn registered() -> Registry {
	let mut reg = pds2::registry();
	let library = reg.library("protodef");
	library.register_requirement::<Bytes, RustShared>("pstring", Direction::Input, |names| {
		names.runtime("Interned")
	});
	library.register_requirement::<Bytes, RustShared>("pstring", Direction::Output, |names| {
		names.runtime("Pooled")
	});
	library.register_requirement::<Bytes, TsDefault>("pstring", Direction::Input, |names| {
		quote!($(names.runtime_type("Interned")))
	});
	reg
}

const NAMED: &str = r#"
def(Named) => container { field(name) => pstring(Count: u8); field(other) => pstring(Count: u8); };
def(Plain) => container { field(n) => u8; };
"#;

#[test]
fn libraries_register_requirements_of_their_natives() {
	let reg = registered();
	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Named); def(Plain); }}; }}; }};
		{NAMED}"#
	);
	let out = rust(&reg, &text).unwrap();
	insta::assert_snapshot!(
		"registered_rust_shared",
		snapshot_files(&out, &["named.rs", "pstring_u8.rs", "plain.rs"])
	);

	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Named); }}; }}; }};
		{NAMED}"#
	);
	let out = ts(&reg, &text).unwrap();
	insta::assert_snapshot!("registered_ts_default", file(&out, "Named.ts"));

	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Named); }}; }}; }};
		{NAMED}"#
	);
	let out = rust(&reg, &text).unwrap();
	insta::assert_snapshot!("registered_rust_default", file(&out, "named.rs"));
}

#[test]
fn tests_cannot_provide_requirements() {
	let reg = registered();
	let schema = |body: &str| {
		format!(
			r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Named); def(Plain); }}; }}; }};
			{NAMED}
			test(named) {{ {body} }};"#
		)
	};
	let input_err = rust(
		&reg,
		&schema(r#"equals(decodes, Named(deserialized('x01610162)), Named(name: "a", other: "b"));"#),
	)
	.expect_err("should be rejected");
	let output_err = rust(
		&reg,
		&schema(r#"equals(encodes, serialized(Named(name: "a", other: "b")), 'x01610162);"#),
	)
	.expect_err("should be rejected");
	insta::assert_snapshot!(
		"tests_cannot_provide_requirements_errors",
		format!("[input]\n{input_err:#}\n\n[output]\n{output_err:#}")
	);
	let out = rust(
		&reg,
		&schema(r#"equals(decodes, Plain(deserialized('x07)), Plain(n: 7));"#),
	)
	.unwrap();
	insta::assert_snapshot!("tests_plain_shared", file(&out, "tests.rs"));
}

const SIZED_BLOB: &str = r#"def_native(blob) {
	repr(rust::shared) {
		codec(bytes) {
			size("crate::pds_native::Sizing");
		};
	};
};"#;

#[test]
fn size_requirements_reach_through_aliases_and_containers() {
	let out = rust(&pds2::registry(), &shared(SIZED_BLOB)).unwrap();
	insta::assert_snapshot!(
		"size_requirements_containers",
		snapshot_files(&out, &["holder.rs", "holder_array_inline_u8.rs", "plain.rs"])
	);

	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Tagged); def(Node); }}; }}; }};
		{SIZED_BLOB}
		def(Tagged) {{ nominal; }} => blob;
		def(Node) => container {{ field(body) => Tagged; field(next) => option => Node; }};"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(
		"size_requirements_wrappers",
		snapshot_files(&out, &["tagged.rs", "node.rs"])
	);
}

#[test]
fn outputs_provide_the_size_context() {
	let mut reg = pds2::registry();
	let library = reg.library("protobuf");
	library.register_functions::<Bytes, RustShared>("message", Message);
	library.register_requirement::<Bytes, RustShared>("message", Direction::Size, |names| {
		names.runtime("Sizing")
	});
	library.register_requirement::<Bytes, TsDefault>("message", Direction::Size, |names| {
		names.runtime_type("Sizing")
	});
	const FRAMED: &str = r#"
		def(Inner) => message { field(weight, number: 1) => double; };
		def(Framed) => message { field(inner, number: 1) => Inner; };
		def(Plain) => container { field(n) => u8; };
	"#;
	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Framed); def(Plain); }}; }}; }};
		{FRAMED}"#
	);
	let out = rust(&reg, &text).unwrap();
	insta::assert_snapshot!(
		"outputs_provide_size_context_rust",
		snapshot_files(&out, &["framed.rs", "plain.rs"])
	);

	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Framed); def(Plain); }}; }}; }};
		{FRAMED}"#
	);
	let out = ts(&reg, &text).unwrap();
	insta::assert_snapshot!(
		"outputs_provide_size_context_ts",
		snapshot_files(&out, &["Framed.ts", "Plain.ts"])
	);
}

#[test]
fn typescript_size_functions_take_a_context() {
	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Listed); def(Plain); }}; }}; }};
		def_native(blob) {{
			repr(ts::default) {{
				codec(bytes) {{
					size("RpcSizing");
					size("RpcIds");
				}};
			}};
		}};
		{TYPES}"#
	);
	let out = ts(&pds2::registry(), &text).unwrap();
	insta::assert_snapshot!(snapshot_files(&out, &["Holder.ts", "Listed.ts", "Plain.ts"]));
}

#[test]
fn tests_cannot_provide_size_requirements() {
	let mut reg = pds2::registry();
	reg.library("protodef")
		.register_requirement::<Bytes, RustShared>("pstring", Direction::Size, |names| {
			names.runtime("Sizing")
		});
	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Named); def(Plain); }}; }}; }};
		{NAMED}
		test(named) {{ equals(encodes, serialized(Named(name: "a", other: "b")), 'x01610162); }};"#
	);
	let test_err = rust(&reg, &text).expect_err("should be rejected");
	insta::assert_snapshot!(format!("{test_err:#}"));
}

#[test]
fn bits_and_der_reject_size_requirements() {
	let mut reg = pds2::registry();
	reg.library("csn1")
		.register_requirement::<Bits, RustShared>("uint", Direction::Size, |names| {
			names.runtime("Sizing")
		});
	let text = r#"import("specializer:csn1", container as bits_container, flag);
		output() { repr(rust::shared) { codec(bits) { def(Flags); }; }; };
		def(Flags) => bits_container { field(set) => flag(size: 1); };"#;
	let bits_err = rust(&reg, text).expect_err("should be rejected");

	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		def_native(blob) {{
			repr(rust::shared) {{ codec(der) {{ size("crate::pds_native::Sizing"); }}; }};
		}};
		{TYPES}"#
	);
	let shared_der_err = rust(&pds2::registry(), &text).expect_err("should be rejected");

	let mut reg = pds2::registry();
	reg.library("asn1")
		.register_requirement::<Der, RustDefault>("asn1_boolean", Direction::Size, |names| {
			names.runtime("Sizing")
		});
	let text = r#"import("specializer:asn1", boolean);
		output() { repr(rust::default) { codec(der) { def(Flag); }; }; };
		def(Flag) => boolean;"#;
	let der_err = rust(&reg, text).expect_err("should be rejected");
	insta::assert_snapshot!(format!(
		"[bits]\n{bits_err:#}\n\n[shared_der]\n{shared_der_err:#}\n\n[der]\n{der_err:#}"
	));
}

#[test]
fn a_native_states_its_least_bytes_and_its_models() {
	let schema = |least: &str, reads: &str| {
		format!(
			r#"
def_native(blob) {{
	repr(rust::default) {{ codec(bytes) {{ {least} }}; }};
	repr(lean::model) {{ codec(work) {{ {reads} }}; }};
}};
def(Raw) => container {{ field(head) => Head; field(rest) => array(Count: u8) => u8; }};
def(Head) => pstring(Count: u8);
output() {{ repr(rust::default) {{ codec(bytes) {{ def(Blobs); }}; }}; }};
def(Blobs) => array(Count: u8) => blob;"#
		)
	};
	let reg = pds2::registry();
	let plain = rust(&reg, &schema("", "")).unwrap();
	let stated = rust(&reg, &schema("least(2);", "reads(Raw);")).unwrap();
	assert!(file(&plain, "blob_array_inline_u8.rs").contains("input.list(count, 0, "));
	assert!(file(&stated, "blob_array_inline_u8.rs").contains("input.list(count, 2, "));
	assert!(plain.keys().any(|path| path.ends_with("raw.rs")));
	assert!(plain.keys().any(|path| path.ends_with("pstring_u8.rs")));
	assert!(!stated.keys().any(|path| path.ends_with("raw.rs")));
	assert!(!stated.keys().any(|path| path.ends_with("pstring_u8.rs")));
	let e = |least, reads| format!("{:#}", rust(&reg, &schema(least, reads)).unwrap_err());
	assert!(e("least(2); least(3);", "").contains("`least` is stated twice"));
	assert!(e("reads(Raw);", "").contains("only `codec(work)` of `repr(lean::model)`"));
}

#[test]
fn string_tags_are_compared_in_place() {
	let out = rust(
		&pds2::registry(),
		r#"
import("specializer:protodef", union);
output() { repr(rust::default) { codec(bytes) { def(Recipe); }; }; };
def(Recipe) => container {
	virtual_field(type, value: ./data/@tag) => pstring(Count: u8);
	field(data) => union(tag: ../type) {
		variant(shaped, match: "crafting_shaped") => u8;
		variant(shapeless, match: "crafting_shapeless") => u8;
	};
};"#,
	)
	.unwrap();
	let text: String = out.values().map(|file| file.to_string()).collect();
	assert!(text.contains(r#"*__tag == "crafting_shaped""#));
	assert!(text.contains("match args.r#type.as_str() {"));
	assert!(!text.contains("== String::from"));
}
