use std::collections::BTreeMap;

use anyhow::Result;
use pds2_core::ast::{self, Attributes, Item, Value};
use pds2_core::definition::{Definition, DefinitionUse, ExtraModule, LowerCtx, Lowered};
use pds2_core::generator::rust::DefinitionRustCtx;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};

struct Emits;

impl Definition for Emits {
	fn lower(&self, _: Attributes, _: Item, _: Vec<Value>, _: &LowerCtx) -> Result<Lowered> {
		let block = ast::parse(
			r#"import("specializer:protodef", container);
			const(answer) => u8(42);
			include("extra.pds");
			def(Wrapped) => container { field(a) => u8; };"#,
		)?;
		Ok(Lowered {
			statements: block.statements,
			data: Box::new(()),
			paths: Vec::new(),
		})
	}
	fn generate_rust(
		&self,
		_: &[&DefinitionUse],
		_: &DefinitionRustCtx,
	) -> Result<Vec<ExtraModule>> {
		Ok(vec![])
	}
}

#[test]
fn definitions_emit_consts_includes_and_imports() {
	let mut reg = pds2::registry();
	reg.register_definition("emits", Emits);
	let files = BTreeMap::from([
		(
			"root.pds".to_owned(),
			"import(\"specializer:bytes\", u8);\nemits(x);\n".to_owned(),
		),
		(
			"extra.pds".to_owned(),
			"def(Extra) => container { field(b) => u8; };\n".to_owned(),
		),
	]);
	let program =
		parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg).unwrap();
	assert_eq!(
		program.definitions.iter().filter(|u| u.definition.as_str() != "error").count(),
		1
	);
	let types = mir::from_hir(&program.ns, &reg).unwrap();
	let names: Vec<String> = types.0.values().map(|d| d.name.readable_name()).collect();
	for name in ["answer", "Wrapped", "Extra"] {
		assert!(names.contains(&name.to_owned()), "{name} in {names:?}");
	}
}
