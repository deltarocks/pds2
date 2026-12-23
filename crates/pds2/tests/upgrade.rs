use std::collections::BTreeMap;
use std::path::PathBuf;

use pds2_core::generator::{GeneratorOutput, rust};
use pds2_core::{ast, hir, mir};
use serde_json::json;

#[test]
fn upgraded_protocols_import_library_natives() {
	let protocol = json!({
		"types": {
			"varint": "native",
			"u8": "native",
			"void": "native",
			"container": "native",
			"array": "native",
			"option": "native",
			"restBuffer": "native",
			"Entry": ["container", [
				{ "name": "id", "type": "varint" },
				{ "name": "tag", "type": ["option", "u8"] },
				{ "name": "data", "type": ["array", { "countType": "varint", "type": "u8" }] },
				{ "name": "rest", "type": "restBuffer" }
			]]
		}
	});
	let block =
		pds2_specializer_protodef::upgrade(protocol, &pds2::minecraft_data_upgraders()).unwrap();
	let text = ast::format(&block);
	insta::assert_snapshot!(text);
	let reg = pds2::registry();
	let ast = ast::parse(&text).unwrap();
	mir::from_hir(&hir::parse_ast(ast, &reg).unwrap(), &reg).unwrap();
}

fn upgraded(protocol: serde_json::Value) -> String {
	let block =
		pds2_specializer_protodef::upgrade(protocol, &pds2::minecraft_data_upgraders()).unwrap();
	ast::format(&block)
}

fn versions(v1: String, v2: String) -> anyhow::Result<mir::TypeMap> {
	use pds2_core::module::{ModuleSpec, parse_program};
	let files = BTreeMap::from([
		(
			"root.pds".to_owned(),
			"@!deduplicate true\npackage(v1) { include(\"v1.pds\"); };\npackage(v2) { include(\"v2.pds\"); };\n"
				.to_owned(),
		),
		("v1.pds".to_owned(), v1),
		("v2.pds".to_owned(), v2),
	]);
	let reg = pds2::registry();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	mir::from_hir(&program.ns, &reg)
}

#[test]
fn upgraded_versions_share_imports_in_deduplicated_packages() {
	let protocol = |field: &str| {
		json!({ "types": {
			"varint": "native", "u8": "native", "container": "native", "array": "native",
			"Entry": ["container", [
				{ "name": field, "type": "u8" },
				{ "name": "data", "type": ["array", { "countType": "varint", "type": "u8" }] }
			]]
		}})
	};
	let types = versions(upgraded(protocol("a")), upgraded(protocol("b"))).unwrap();
	let names: Vec<String> = types.0.values().map(|d| d.name.readable_name()).collect();
	assert!(names.contains(&"v1_Entry".to_owned()), "{names:?}");
	assert!(names.contains(&"v2_Entry".to_owned()), "{names:?}");
	let local = upgraded(json!({ "types": {
		"u8": "native", "container": "native", "array": "native",
		"Entry": ["container", [
			{ "name": "a", "type": "u8" },
			{ "name": "data", "type": ["array", { "countType": "u8", "type": "u8" }] }
		]]
	}}));
	insta::assert_snapshot!("upgraded_local_array", local);
	let e = format!(
		"{:#}",
		versions(upgraded(protocol("a")), local).expect_err("a local array meets the imported one")
	);
	insta::assert_snapshot!("upgraded_local_array_conflict", e);
}

#[test]
fn generic_aliases_survive_deduplication() {
	let version = |fields: &str| {
		format!(
			"import(\"specializer:bytes\", bool, u8);
			import(\"specializer:protodef\", container);
			@specializer protodef::option
			def_native(option_native) {{ type(Present); type(Value); }};
			def(maybe) {{ type(Value); names_target; }} => option_native(Present: bool) => Value;
			def(Entry) => container {{ {fields} }};"
		)
	};
	let types = versions(
		version("field(a) => maybe => u8;"),
		version("field(b) => maybe => bool;"),
	)
	.unwrap();
	let names: Vec<String> = types.0.values().map(|d| d.name.readable_name()).collect();
	assert!(names.contains(&"v2_Entry".to_owned()), "{names:?}");
	versions(
		version("field(a) => maybe => u8;"),
		version("field(b) => u8;"),
	)
	.unwrap();
}

#[test]
fn local_natives_bind_their_helpers() {
	let text = upgraded(json!({
		"types": {
			"u8": "native",
			"container": "native",
			"buffer": "native",
			"Entry": ["container", [{ "name": "data", "type": ["buffer", { "countType": "u8" }] }]]
		}
	}));
	insta::assert_snapshot!(text);
	let reg = pds2::registry();
	let ast = ast::parse(&text).unwrap();
	let types = mir::from_hir(&hir::parse_ast(ast, &reg).unwrap(), &reg).unwrap();
	let mut out = GeneratorOutput::new();
	rust::generate(&types, &mut out, &reg, None, &[]).unwrap();
	assert!(
		out.contains_key(&PathBuf::from("buffer_inline_u8.rs")),
		"{:?}",
		out.keys()
	);
}

#[test]
fn natives_of_an_enclosing_scope_are_not_declared() {
	let upgraded = |natives: &str| {
		let mut upgraders = pds2::minecraft_data_upgraders();
		upgraders.enclosed_by(&ast::parse(natives).unwrap());
		let protocol = json!({
			"types": {
				"UUID": "native",
				"lpVec3": "native",
				"container": "native",
				"Entry": ["container", [
					{ "name": "id", "type": "UUID" },
					{ "name": "speed", "type": "lpVec3" }
				]]
			}
		});
		pds2_specializer_protodef::upgrade(protocol, &upgraders).map(|b| ast::format(&b))
	};
	insta::assert_snapshot!(
		upgraded("def_native(UUID) { repr(rust::default) { layout(size: 16, align: 16); }; };").unwrap()
	);
	assert!(upgraded("@view borrow def_native(lpVec3);").is_ok());
	insta::assert_snapshot!(
		"natives_of_an_enclosing_scope_keep_their_attributes",
		upgraded("def_native(lpVec3);").expect_err("should be rejected")
	);
}

#[test]
fn upgraded_numbers_are_imported_under_their_own_names() {
	let text = upgraded(json!({
		"types": {
			"i16": "native",
			"i32": "native",
			"u64": "native",
			"f32": "native",
			"container": "native",
			"option": "native",
			"Entry": ["container", [
				{ "name": "a", "type": "i16" },
				{ "name": "b", "type": "i32" },
				{ "name": "c", "type": "f32" }
			]]
		}
	}));
	insta::assert_snapshot!(text);
	let reg = pds2::registry();
	let types = mir::from_hir(&hir::parse_ast(ast::parse(&text).unwrap(), &reg).unwrap(), &reg);
	let names: Vec<_> = types.unwrap().0.values().map(|d| d.name.readable_name()).collect();
	assert!(names.contains(&"i32be".to_owned()), "{names:?}");
}

#[test]
fn natives_with_default_types_are_imported() {
	let text = upgraded(json!({
		"types": {
			"varint": "native",
			"u8": "native",
			"container": "native",
			"registryEntryHolder": "native",
			"registryEntryHolderSet": "native",
			"Entry": ["container", [
				{ "name": "holder", "type": ["registryEntryHolder", {
					"baseName": "id", "otherwise": { "name": "data", "type": "u8" }
				}] },
				{ "name": "set", "type": ["registryEntryHolderSet", {
					"base": { "name": "name", "type": "u8" }, "otherwise": { "name": "ids", "type": "varint" }
				}] }
			]]
		}
	}));
	assert!(!text.contains("def_native"), "{text}");
	let reg = pds2::registry();
	let ast = ast::parse(&text).unwrap();
	mir::from_hir(&hir::parse_ast(ast, &reg).unwrap(), &reg).unwrap();
}
