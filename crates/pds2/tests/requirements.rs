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
	pds2_core::generator::rust::generate(&types, &mut out, reg, None, None, &uses)?;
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
	let required = "pub fn deserialize_bytes<B>(input: &mut Input<'static, B>) -> super::BytesResult<Ty> where B: Backing<'static> + crate::pds_native::SharedBacking {";
	for name in ["holder.rs", "holder_array_inline_u8.rs"] {
		let text = file(&out, name);
		assert!(text.contains(required), "{text}");
		assert!(
			text.contains(
				"pub fn serialize_bytes<S>(_0: &Ty, output: &mut Output<S>) -> super::BytesResult<()> {"
			),
			"{text}"
		);
		assert!(!text.contains("BytesInput"), "{text}");
	}
	let plain = file(&out, "plain.rs");
	assert!(
		plain.contains(
			"pub fn deserialize_bytes<B>(input: &mut Input<'static, B>) -> super::BytesResult<Ty> where B: Backing<'static> {"
		),
		"{plain}"
	);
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
	let bound = "where B: Backing<'static> + crate::pds_native::SharedBacking {";
	let tagged = file(&out, "tagged.rs");
	assert!(
		tagged.contains(&format!(
			"pub fn deserialize_bytes<B>(input: &mut Input<'static, B>) -> super::BytesResult<Ty> {bound}"
		)),
		"{tagged}"
	);
	assert!(
		tagged.contains(
			"pub fn serialize_bytes<S>(_0: &Ty, output: &mut Output<S>) -> super::BytesResult<()> {"
		),
		"{tagged}"
	);
	let node = file(&out, "node.rs");
	assert!(
		node.contains(&format!(
			"pub fn deserialize_guarded_bytes<B>(input: &mut Input<'static, B>) -> super::BytesResult<Ty> {bound}"
		)),
		"{node}"
	);
	assert!(
		node.contains(
			"pub fn serialize_guarded_bytes<S>(_0: &Ty, output: &mut Output<S>) -> super::BytesResult<()> {"
		),
		"{node}"
	);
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
	assert!(
		e.contains("Framed is read from an input of its own, which has nothing its values require"),
		"{e}"
	);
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
	let holder = file(&out, "holder.rs");
	assert!(
		holder.contains(
			"pub fn serialize_bytes<S>(_0: &Ty, output: &mut Output<S>) -> super::BytesResult<()> where S: crate::pds_native::Counted + crate::pds_native::Pooled {"
		),
		"{holder}"
	);
	assert!(
		holder.contains("-> super::BytesResult<Ty> where B: Backing<'static> {"),
		"{holder}"
	);
}

#[test]
fn a_requirement_belongs_to_its_repr() {
	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		{SHARED_BLOB}
		{TYPES}"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	let holder = file(&out, "holder.rs");
	assert!(
		holder.contains("pub fn deserialize_bytes(input: &mut Input) -> super::BytesResult<Ty> {"),
		"{holder}"
	);
}

#[test]
fn reprs_without_bounds_reject_requirements() {
	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		def_native(blob) {{
			repr(rust::default) {{ codec(bytes) {{ input("crate::pds_native::SharedBacking"); }}; }};
		}};
		{TYPES}"#
	);
	let e = format!("{:#}", rust(&pds2::registry(), &text).expect_err("should be rejected"));
	assert!(
		e.contains("requires `crate::pds_native::SharedBacking` of its input")
			&& e.contains("the bytes functions of rust::default can't require it"),
		"{e}"
	);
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
	let e = rejected(r#"def_native(blob) { repr(rust::shared) { codec(der) { input("X"); }; }; };"#);
	assert!(e.contains("repr \"rust::shared\" has no codec \"der\""), "{e}");
	let e = rejected(r#"def_native(blob) { repr(rust::owned) { codec(bytes) { input("X"); }; }; };"#);
	assert!(e.contains("repr \"rust::owned\" has no codec \"bytes\""), "{e}");
	let e = rejected(r#"def_native(blob) { repr(rust::shared) { codec(bytes) { def(Holder); }; }; };"#);
	assert!(e.contains("lists what it requires"), "{e}");
	let e = rejected(r#"def_native(blob) { repr(rust::shared) { codec(bytes) { input(X); }; }; };"#);
	assert!(e.contains("a requirement is one string"), "{e}");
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
	for name in ["Holder.ts", "Listed.ts"] {
		let text = file(&out, name);
		assert!(text.contains("output: Output & RpcOutput): void {"), "{text}");
		assert!(text.contains("(input: Input & RpcInput): Ty {"), "{text}");
		assert!(text.contains("pds_native.ts"), "{text}");
	}
	let plain = file(&out, "Plain.ts");
	assert!(plain.contains("output: Output): void {"), "{plain}");
	assert!(plain.contains("(input: Input): Ty {"), "{plain}");
	assert!(!plain.contains("pds_native"), "{plain}");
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
	for name in ["named.rs", "pstring_u8.rs"] {
		let text = file(&out, name);
		assert!(
			text.contains("-> super::BytesResult<Ty> where B: Backing<'static> + Interned {"),
			"{text}"
		);
		assert!(text.contains("-> super::BytesResult<()> where S: Pooled {"), "{text}");
		assert!(text.contains("Interned, ") && text.contains("Output, Pooled};"), "{text}");
	}
	let plain = file(&out, "plain.rs");
	assert!(!plain.contains("Interned") && !plain.contains("Pooled"), "{plain}");

	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Named); }}; }}; }};
		{NAMED}"#
	);
	let out = ts(&reg, &text).unwrap();
	let named = file(&out, "Named.ts");
	assert!(named.contains("(input: Input & Interned): Ty {"), "{named}");
	assert!(named.contains("output: Output): void {"), "{named}");

	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Named); }}; }}; }};
		{NAMED}"#
	);
	let out = rust(&reg, &text).unwrap();
	let named = file(&out, "named.rs");
	assert!(
		named.contains("pub fn deserialize_bytes(input: &mut Input) -> super::BytesResult<Ty> {"),
		"{named}"
	);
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
	let e = rust(
		&reg,
		&schema(r#"equals(decodes, Named(deserialized('x01610162)), Named(name: "a", other: "b"));"#),
	)
	.expect_err("should be rejected");
	let e = format!("{e:#}");
	assert!(
		e.contains("Named requires `Interned` of its input, a test has no such input"),
		"{e}"
	);
	let e = rust(
		&reg,
		&schema(r#"equals(encodes, serialized(Named(name: "a", other: "b")), 'x01610162);"#),
	)
	.expect_err("should be rejected");
	let e = format!("{e:#}");
	assert!(
		e.contains("Named requires `Pooled` of its output, a test has no such output"),
		"{e}"
	);
	let out = rust(
		&reg,
		&schema(r#"equals(decodes, Plain(deserialized('x07)), Plain(n: 7));"#),
	)
	.unwrap();
	let tests = file(&out, "tests.rs");
	assert!(tests.contains("BytesInput::copy_from_slice(&bytes)"), "{tests}");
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
	let required = "pub fn size_of_bytes<S>(_0: &Ty, context: &mut S) -> usize where S: crate::pds_native::Sizing {";
	for name in ["holder.rs", "holder_array_inline_u8.rs"] {
		let text = file(&out, name);
		assert!(text.contains(required), "{text}");
		assert!(
			text.contains("-> super::BytesResult<Ty> where B: Backing<'static> {"),
			"{text}"
		);
	}
	let holder = file(&out, "holder.rs");
	assert!(
		holder.contains("super::u8::size_of_bytes(&_0.n) + super::blob::size_of_bytes(&_0.body, context)"),
		"{holder}"
	);
	let listed = file(&out, "holder_array_inline_u8.rs");
	assert!(listed.contains("n += super::holder::size_of_bytes(e, context);"), "{listed}");
	let plain = file(&out, "plain.rs");
	assert!(plain.contains("pub fn size_of_bytes(_0: &Ty) -> usize {"), "{plain}");
	assert!(!plain.contains("context"), "{plain}");

	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Tagged); def(Node); }}; }}; }};
		{SIZED_BLOB}
		def(Tagged) {{ nominal; }} => blob;
		def(Node) => container {{ field(body) => Tagged; field(next) => option => Node; }};"#
	);
	let out = rust(&pds2::registry(), &text).unwrap();
	let tagged = file(&out, "tagged.rs");
	assert!(tagged.contains(required), "{tagged}");
	assert!(tagged.contains("super::blob::size_of_bytes(&_0.0, context)"), "{tagged}");
	let node = file(&out, "node.rs");
	assert!(node.contains(required), "{node}");
	assert!(
		node.contains("pub fn serialize_guarded_bytes<S>(_0: &Ty, output: &mut Output<S>) -> super::BytesResult<()> where S: crate::pds_native::Sizing {"),
		"{node}"
	);
}

#[test]
fn outputs_provide_the_size_context() {
	let out = rust(&pds2::registry(), &shared(SIZED_BLOB)).unwrap();
	for name in ["holder.rs", "holder_array_inline_u8.rs"] {
		let text = file(&out, name);
		assert!(
			text.contains("output: &mut Output<S>) -> super::BytesResult<()> where S: crate::pds_native::Sizing {"),
			"{text}"
		);
	}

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
	let framed = file(&out, "framed.rs");
	assert!(framed.contains("-> super::BytesResult<()> where S: Sizing {"), "{framed}");
	assert!(
		framed.contains("let size = super::inner::size_of_bytes(&_0.inner, output.sink_mut());"),
		"{framed}"
	);
	assert!(framed.contains("write_len(output, size);"), "{framed}");
	assert!(
		framed.contains("pub fn size_of_bytes<S>(_0: &Ty, context: &mut S) -> usize where S: Sizing {"),
		"{framed}"
	);
	assert!(
		framed.contains("len_size(super::inner::size_of_bytes(&_0.inner, context))"),
		"{framed}"
	);
	let plain = file(&out, "plain.rs");
	assert!(plain.contains("pub fn size_of_bytes(_0: &Ty) -> usize {"), "{plain}");

	let text = format!(
		r#"output() {{ repr(ts::default) {{ codec(bytes) {{ def(Framed); def(Plain); }}; }}; }};
		{FRAMED}"#
	);
	let out = ts(&reg, &text).unwrap();
	let framed = file(&out, "Framed.ts");
	assert!(framed.contains("output: Output & Sizing): void {"), "{framed}");
	assert!(
		framed.contains("export function size_of_bytes(_0: Ty, context: Sizing): number {"),
		"{framed}"
	);
	assert!(framed.contains("size_of_bytes(_0.inner, output));"), "{framed}");
	assert!(framed.contains("size_of_bytes(_0.inner, context))"), "{framed}");
	let plain = file(&out, "Plain.ts");
	assert!(plain.contains("export function size_of_bytes(_0: Ty): number {"), "{plain}");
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
	for name in ["Holder.ts", "Listed.ts"] {
		let text = file(&out, name);
		assert!(
			text.contains("export function size_of_bytes(_0: Ty, context: RpcIds & RpcSizing): number {"),
			"{text}"
		);
		assert!(text.contains("output: Output & RpcIds & RpcSizing): void {"), "{text}");
		assert!(text.contains("(input: Input): Ty {"), "{text}");
	}
	let holder = file(&out, "Holder.ts");
	assert!(holder.contains(".size_of_bytes(_0.body, context)"), "{holder}");
	assert!(holder.contains(".size_of_bytes(_0.n)"), "{holder}");
	let plain = file(&out, "Plain.ts");
	assert!(plain.contains("export function size_of_bytes(_0: Ty): number {"), "{plain}");
	assert!(!plain.contains("context"), "{plain}");
}

#[test]
fn size_requirements_need_a_repr_with_bounds_and_no_test() {
	let text = format!(
		r#"output() {{ repr(rust::default) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		def_native(blob) {{
			repr(rust::default) {{ codec(bytes) {{ size("crate::pds_native::Sizing"); }}; }};
		}};
		{TYPES}"#
	);
	let e = format!("{:#}", rust(&pds2::registry(), &text).expect_err("should be rejected"));
	assert!(
		e.contains("requires `crate::pds_native::Sizing` of its size context")
			&& e.contains("the bytes functions of rust::default can't require it"),
		"{e}"
	);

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
	let e = format!("{:#}", rust(&reg, &text).expect_err("should be rejected"));
	assert!(
		e.contains("Named requires `Sizing` of its size context, a test has no such size context"),
		"{e}"
	);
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
	let e = format!("{:#}", rust(&reg, text).expect_err("should be rejected"));
	assert!(
		e.contains("requires `Sizing` of its size context")
			&& e.contains("the bits functions of rust::shared can't require it"),
		"{e}"
	);

	let text = format!(
		r#"output() {{ repr(rust::shared) {{ codec(bytes) {{ def(Listed); }}; }}; }};
		def_native(blob) {{
			repr(rust::shared) {{ codec(der) {{ size("crate::pds_native::Sizing"); }}; }};
		}};
		{TYPES}"#
	);
	let e = format!("{:#}", rust(&pds2::registry(), &text).expect_err("should be rejected"));
	assert!(e.contains("repr \"rust::shared\" has no codec \"der\""), "{e}");

	let mut reg = pds2::registry();
	reg.library("asn1")
		.register_requirement::<Der, RustDefault>("asn1_boolean", Direction::Size, |names| {
			names.runtime("Sizing")
		});
	let text = r#"import("specializer:asn1", boolean);
		output() { repr(rust::default) { codec(der) { def(Flag); }; }; };
		def(Flag) => boolean;"#;
	let e = format!("{:#}", rust(&reg, text).expect_err("should be rejected"));
	assert!(
		e.contains("requires `Sizing` of its size context")
			&& e.contains("the der functions of rust::default can't require it"),
		"{e}"
	);
}
