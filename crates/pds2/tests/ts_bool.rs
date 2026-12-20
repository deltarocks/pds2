use pds2_core::{ast, hir, mir};

const NATIVES: &str = r#"
	@scalar u8 @encoding bytes::be def_native(u8);
	def_native(void) { is_void; };
	@specializer protodef::container
	def_native(container) {
		body {
			item(field) { type(Value); };
			item(virtual_field) { argument(value); type(Value); };
		};
	};
	@specializer protodef::union
	def_native(union) {
		body {
			item(variant) { argument(match); type(Value) => void; };
			item(default) { anonymous; type(Value) => void; };
		};
		variant(external) { argument(tag); };
		variant(inline) { type(Tag); };
	};
"#;

fn err(def: &str) -> String {
	let reg = pds2::registry();
	let src = format!("{NATIVES}{def}");
	let types = mir::from_hir(
		&hir::parse_ast(ast::parse(&src).unwrap(), &reg).unwrap(),
		&reg,
	)
	.unwrap();
	let mut out = Default::default();
	let e = pds2_core::generator::typescript::generator(&types, &mut out, &reg)
		.expect_err("should be rejected");
	format!("{e:#}")
}

#[test]
fn ts_bool_validation_errors() {
	let report = [
		(
			"variants with values",
			err(r#"
				def(S) { export; ts_bool(on); } => union(Tag: u8) {
					variant(off, match: 0);
					variant(on, match: 1) => u8;
				};
			"#),
		),
		(
			"third variant",
			err(r#"
				def(S) { export; ts_bool(on); } => union(Tag: u8) {
					variant(off, match: 0);
					variant(on, match: 1);
					variant(dim, match: 2);
				};
			"#),
		),
		(
			"unknown variant name",
			err(r#"
				def(S) { export; ts_bool(yes); } => union(Tag: u8) {
					variant(off, match: 0);
					variant(on, match: 1);
				};
			"#),
		),
		(
			"other native",
			err(r#"
				def(S) { export; ts_bool(on); } => container {
					field(on) => u8;
				};
			"#),
		),
	]
	.map(|(k, v)| format!("[{k}]\n{v}"))
	.join("\n\n");
	insta::assert_snapshot!(report);
}
