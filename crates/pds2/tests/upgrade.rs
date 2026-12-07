use pds2_core::mir;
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
	let text = pds2_core::ast::format(&block);
	assert!(text.contains("\"specializer:bytes\""), "{text}");
	assert!(text.contains("\"specializer:protodef\""), "{text}");
	assert!(!text.contains("def_native(container)"), "{text}");
	assert!(text.contains("def_native(restBuffer)"), "{text}");
	for native in ["array", "option", "varint", "u8", "void"] {
		assert!(
			!text.contains(&format!("def_native({native})")),
			"{native} in {text}"
		);
	}
	let reg = pds2::registry();
	let ast = pds2_core::ast::parse(&text).unwrap();
	mir::from_hir(&pds2_core::hir::parse_ast(ast, &reg).unwrap(), &reg).unwrap();
}

fn upgraded(protocol: serde_json::Value) -> String {
	let block =
		pds2_specializer_protodef::upgrade(protocol, &pds2::minecraft_data_upgraders()).unwrap();
	pds2_core::ast::format(&block)
}

fn versions(v1: String, v2: String) -> anyhow::Result<mir::TypeMap> {
	use pds2_core::module::{ModuleSpec, parse_program};
	let files = std::collections::BTreeMap::from([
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
	assert!(local.contains("def_native(array)"), "{local}");
	let e = format!(
		"{:#}",
		versions(upgraded(protocol("a")), local).expect_err("a local array meets the imported one")
	);
	assert!(e.contains("already defined"), "{e}");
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
	assert!(
		text.contains("def_native(buffer_native)") && text.contains("Entry"),
		"{text}"
	);
	assert!(text.contains("=> buffer_native(Byte: u8);"), "{text}");
	let reg = pds2::registry();
	let ast = pds2_core::ast::parse(&text).unwrap();
	let types = mir::from_hir(&pds2_core::hir::parse_ast(ast, &reg).unwrap(), &reg).unwrap();
	let mut out = pds2_core::generator::GeneratorOutput::new();
	pds2_core::generator::rust::generate(&types, &mut out, &reg, None, None, &[]).unwrap();
	assert!(
		out.contains_key(&std::path::PathBuf::from("buffer_inline_u8.rs")),
		"{:?}",
		out.keys()
	);
}
