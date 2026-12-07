use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir::{self, TypeKind, TypeMap};
use pds2_core::module::{ModuleSpec, Program, parse_program};

const COMMON: &str = r#"
	@scalar u8 @encoding bytes::be def_native(u8);
	@specializer protodef::container
	def_native(container) {
		body {
			item(field) { type(Value); };
			item(virtual_field) { argument(value); type(Value); };
		};
	};
	@specializer protodef::array
	def_native(array) {
		type(Value);
		variant(sized) { argument(count); };
		variant(inline) { type(Count); };
	};
"#;

fn program(files: &[(&str, &str)]) -> Result<Program> {
	let files: BTreeMap<String, String> = files
		.iter()
		.map(|(k, v)| (k.to_string(), v.to_string()))
		.collect();
	parse_program(
		&ModuleSpec::File("root.pds".to_owned()),
		None,
		&files,
		&pds2::registry(),
	)
}

fn compile(files: &[(&str, &str)]) -> Result<TypeMap> {
	mir::from_hir(&program(files)?.ns, &pds2::registry())
}

fn err(files: &[(&str, &str)]) -> String {
	format!("{:#}", compile(files).expect_err("should be rejected"))
}

fn named<'t>(types: &'t TypeMap, name: &str) -> &'t mir::Definition {
	types
		.0
		.values()
		.find(|d| d.name.readable_name() == name)
		.unwrap_or_else(|| {
			let names: Vec<String> = types.0.values().map(|d| d.name.readable_name()).collect();
			panic!("no {name} among {names:?}")
		})
}

fn field_targets(types: &TypeMap, name: &str) -> Vec<(String, String)> {
	let TypeKind::Native(n) = &named(types, name).kind else {
		panic!("{name} is not a native");
	};
	n.fields
		.iter()
		.map(|(f, t)| {
			let mut id = t.target;
			while let TypeKind::Alias(a) = &types[id].kind {
				id = a.target;
			}
			(f.as_str().to_owned(), types[id].name.readable_name())
		})
		.collect()
}

#[test]
fn same_named_items_of_different_files_coexist() {
	let files = [
		("common.pds", COMMON),
		(
			"root.pds",
			r#"
			import("./common.pds", u8, container);
			import("./nested.pds", Wrapper);
			namespace(ns) { def(Foo) => container { field(a) => u8; }; };
			def(Top) => container { field(w) => Wrapper; field(f) => ns::Foo; };
			"#,
		),
		(
			"nested.pds",
			r#"
			import("./common.pds", u8, container);
			namespace(ns) { def(Foo) => container { field(b) => u8; field(c) => u8; }; };
			def(Wrapper) => container { field(f) => ns::Foo; };
			"#,
		),
	];
	let types = compile(&files).unwrap();
	assert_eq!(field_targets(&types, "ns_Foo").len(), 1);
	assert_eq!(field_targets(&types, "ns_FooNested").len(), 2);
	assert_ne!(
		named(&types, "ns_Foo").name,
		named(&types, "ns_FooNested").name
	);
	assert_eq!(field_targets(&types, "Top")[1].1, "ns_Foo");
	assert_eq!(field_targets(&types, "Wrapper")[0].1, "ns_FooNested");
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, &pds2::registry(), None, None, &[])
		.unwrap();
	for file in ["ns/foo.rs", "ns/foo_nested.rs"] {
		assert!(
			out.contains_key(&PathBuf::from(file)),
			"{file} in {:?}",
			out.keys()
		);
	}
	assert!(out[&PathBuf::from("ns/foo_nested.rs")].contains("pub struct FooNested"));
}

#[test]
fn diamonds_share_one_copy() {
	let types = compile(&[
		("common.pds", COMMON),
		(
			"root.pds",
			r#"import("./a.pds", A); import("./b.pds", B);
			import("./common.pds", container);
			def(Top) => container { field(a) => A; field(b) => B; };"#,
		),
		(
			"a.pds",
			r#"import("./common.pds", u8, container); def(A) => container { field(x) => u8; };"#,
		),
		(
			"b.pds",
			r#"import("./common.pds", u8, container); def(B) => container { field(x) => u8; };"#,
		),
	])
	.unwrap();
	let u8s = types
		.0
		.values()
		.filter(|d| d.name.readable_name().starts_with("u8"))
		.count();
	assert_eq!(u8s, 1);
}

#[test]
fn imports_rename_bind_namespaces_overloads_and_fns() {
	let types = compile(&[
		("common.pds", COMMON),
		(
			"lib.pds",
			r#"import("./common.pds", u8, container);
			namespace(ns) { def(Pair) => container { field(a) => u8; field(b) => u8; }; };
			fn(twice, n) => n * 2;"#,
		),
		(
			"root.pds",
			r#"import("./common.pds", u8 as byte, container, array);
			import("./lib.pds", ns, twice);
			def(Top) => container {
				field(p) => ns::Pair;
				field(items) => array(count: twice(2)) => byte;
			};"#,
		),
	])
	.unwrap();
	assert_eq!(field_targets(&types, "Top")[0].1, "ns_Pair");
	let e = err(&[
		("common.pds", COMMON),
		(
			"root.pds",
			r#"import("./common.pds", u8 as byte, container); def(Top) => container { field(a) => u8; };"#,
		),
	]);
	assert!(e.contains("path not found"), "{e}");
}

#[test]
fn root_paths_stay_in_their_file() {
	let types = compile(&[
		("common.pds", COMMON),
		(
			"root.pds",
			r#"import("./common.pds", u8, container); import("./lib.pds", A);
			def(B) => container { field(x) => u8; };
			def(Top) => container { field(a) => A; field(b) => B; };"#,
		),
		(
			"lib.pds",
			r#"import("./common.pds", u8, container);
			def(A) => container { field(b) => root::B; };
			def(B) => container { field(y) => u8; field(z) => u8; };"#,
		),
	])
	.unwrap();
	assert_eq!(field_targets(&types, "A")[0].1, "BLib");
	assert_eq!(field_targets(&types, "Top")[1].1, "B");
}

#[test]
fn unimported_and_unknown_names_are_errors() {
	let e = err(&[
		("common.pds", COMMON),
		(
			"root.pds",
			r#"import("./common.pds", container); import("./lib.pds", A); def(Top) => container { field(b) => B; };"#,
		),
		(
			"lib.pds",
			r#"import("./common.pds", u8); def(A) => u8; def(B) => u8;"#,
		),
	]);
	assert!(e.contains("path not found"), "{e}");
	let e = err(&[
		("root.pds", r#"import("./lib.pds", Nope); def(A) => u8;"#),
		("lib.pds", ""),
	]);
	assert!(e.contains("does not declare `Nope`"), "{e}");
	let e = err(&[
		("root.pds", r#"import("./lib.pds", A); def(A) => u8;"#),
		("lib.pds", "@scalar u8 def_native(A);"),
	]);
	assert!(e.contains("already defined"), "{e}");
}

#[test]
fn natives_bound_by_name_must_not_collide() {
	let e = err(&[
		(
			"root.pds",
			r#"@scalar u8 @encoding bytes::be def_native(u8); import("./lib.pds", A);"#,
		),
		(
			"lib.pds",
			"@scalar u8 @encoding bytes::be def_native(u8); def(A) => u8;",
		),
	]);
	assert!(e.contains("declare it once and import it"), "{e}");
}

#[test]
fn libraries_with_the_same_specializers_load_together() {
	let types = compile(&[(
		"root.pds",
		r#"import("specializer:asn1_der", sequence, integer);
		import("specializer:asn1_ber", sequence as ber_sequence, integer as ber_integer);
		def(Der) => sequence { field(n) => integer; };
		def(Ber) => ber_sequence { field(n) => ber_integer; };"#,
	)])
	.unwrap();
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, &pds2::registry(), None, None, &[])
		.unwrap();
	let file = |name: &str| {
		out.get(&PathBuf::from(name))
			.unwrap_or_else(|| panic!("{name} in {:?}", out.keys()))
	};
	assert!(file("der.rs").contains("der::tlv"));
	assert!(file("ber.rs").contains("ber::tlv"));
	assert!(file("integer_asn1_ber.rs").contains("ber::tlv"));
	assert!(
		!out.contains_key(&PathBuf::from("boolean.rs")),
		"unused natives are left out"
	);
}

#[test]
fn every_prelude_compiles() {
	let reg = pds2::registry();
	for library in [
		"bytes",
		"generic",
		"protodef",
		"csn1",
		"protobuf",
		"minecraft_data",
		"bifrostlink",
		"asn1_der",
		"asn1_ber",
	] {
		let prelude = reg.prelude(library).expect("the library has a prelude");
		let block = pds2_core::ast::parse(prelude).unwrap();
		let names: Vec<String> = block
			.statements
			.iter()
			.filter_map(|s| {
				let head = s.head()?;
				matches!(head.head_name(), Some("def_native" | "def")).then_some(())?;
				match head.args.positional().first()? {
					pds2_core::ast::Value::Item(i) => Some(i.name.item.as_str().to_owned()),
					_ => None,
				}
			})
			.filter(|n| (library, n.as_str()) != ("generic", "const"))
			.collect();
		let schema = format!("import(\"specializer:{library}\", {});", names.join(", "));
		compile(&[("root.pds", &schema)])
			.unwrap_or_else(|e| panic!("specializer:{library}: {e:#}"));
	}
}

#[test]
fn specializers_name_their_library() {
	let e = err(&[(
		"root.pds",
		"@specializer container def_native(container) { body; };",
	)]);
	assert!(
		e.contains("`@specializer container` names no library")
			&& e.contains("libraries with it: csn1, protodef"),
		"{e}"
	);
	let e = err(&[("root.pds", "@scalar u8 @encoding be def_native(u8);")]);
	assert!(e.contains("`@encoding be` names no library"), "{e}");
	let e = err(&[("root.pds", "@scalar u8 @encoding nope::be def_native(u8);")]);
	assert!(e.contains("no specializer library `nope`"), "{e}");
	let e = err(&[(
		"root.pds",
		"@scalar u8 @encoding protodef::be def_native(u8);",
	)]);
	assert!(e.contains("`protodef` has no encoding `be`"), "{e}");
	let e = err(&[(
		"root.pds",
		"@scalar u8 @specializer csn1::uint @encoding bytes::be def_native(u8) { argument(size); body; };",
	)]);
	assert!(e.contains("a native uses one library"), "{e}");
	let e = err(&[(
		"root.pds",
		"namespace(ns) { @specializer array def_native(array) { type(Value); variant(sized) { argument(count); }; variant(inline) { type(Count); }; }; };",
	)]);
	assert!(
		e.starts_with("root.pds: ns::array: `@specializer array` names no library"),
		"{e}"
	);
	compile(&[(
		"root.pds",
		r#"@scalar u8 @encoding bytes::be def_native(u8);
		@scalar u16 @specializer csn1::uint @encoding uint def_native(u16) { argument(size); body; };
		@specializer protodef::container def_native(container) { body { item(field) { type(Value); }; }; };
		def(A) => container { field(a) => u8; };"#,
	)])
	.unwrap();
}

#[test]
fn library_functions_are_imported() {
	let types = compile(&[
		(
			"lib.pds",
			r#"import("specializer:bytes", serialized as encode);
			fn(packed, x) => encode(x);"#,
		),
		(
			"root.pds",
			r#"import("specializer:bytes", u8);
			import("specializer:protobuf", bytes);
			import("specializer:bits", serialized as serialized_bits);
			import("./lib.pds", packed);
			const(one) => bytes(packed(u8(1)));"#,
		),
	])
	.unwrap();
	let TypeKind::Native(one) = &named(&types, "one").kind else {
		panic!("one is a native");
	};
	let value = format!("{:?}", one.ref_args);
	assert!(value.contains("Literal(Bytes([1]))"), "{value}");
	let e = err(&[(
		"root.pds",
		r#"import("specializer:bytes", u8);
		const(one) => serialized(u8(1));"#,
	)]);
	assert!(
		e.contains("`serialized(...)` with 1 values is not a declared or imported function, import it from specializer:bits or specializer:bytes"),
		"{e}"
	);
}

#[test]
fn tests_of_imported_files_follow_renamed_items() {
	let program = program(&[
		(
			"root.pds",
			r#"import("specializer:bytes", u8, serialized, deserialized);
			import("specializer:protodef", container);
			import("./nested.pds", Holder);
			def(Foo) => container { field(a) => u8; };
			test(shared) { equals(foo, Foo(deserialized(b"\x01")), Foo(a: 1)); };"#,
		),
		(
			"nested.pds",
			r#"import("specializer:bytes", u8, serialized, deserialized);
			import("specializer:protodef", container);
			def(Foo) => container { field(b) => u8; field(c) => u8; };
			def(Holder) => container { field(foo) => Foo; };
			test(shared) { equals(foo, Foo(deserialized(b"\x02\x03")), Foo(b: 2, c: 3)); };"#,
		),
	])
	.unwrap();
	let reg = pds2::registry();
	let types = mir::from_hir(&program.ns, &reg).unwrap();
	pds2_core::definition::check(&types, &program.definitions, &reg).unwrap();
	let mut out = GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, &reg, None, None, &program.definitions)
		.unwrap();
	let tests = &out[&PathBuf::from("tests.rs")];
	assert!(
		tests.contains("fn shared()") && tests.contains("fn shared_2()"),
		"{tests}"
	);
	assert!(
		tests.contains("super::foo::deserialize")
			&& tests.contains("super::foo_nested::deserialize"),
		"{tests}"
	);
}
