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
