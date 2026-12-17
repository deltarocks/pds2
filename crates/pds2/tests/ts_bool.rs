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
fn ts_bool_rejects_variants_with_values() {
	let e = err(r#"
		def(S) { export; ts_bool(on); } => union(Tag: u8) {
			variant(off, match: 0);
			variant(on, match: 1) => u8;
		};
	"#);
	assert!(e.contains("two variants without values"), "{e}");
}

#[test]
fn ts_bool_rejects_a_third_variant() {
	let e = err(r#"
		def(S) { export; ts_bool(on); } => union(Tag: u8) {
			variant(off, match: 0);
			variant(on, match: 1);
			variant(dim, match: 2);
		};
	"#);
	assert!(e.contains("two variants without values"), "{e}");
}

#[test]
fn ts_bool_names_a_variant() {
	let e = err(r#"
		def(S) { export; ts_bool(yes); } => union(Tag: u8) {
			variant(off, match: 0);
			variant(on, match: 1);
		};
	"#);
	assert!(e.contains("not a variant"), "{e}");
}

#[test]
fn ts_bool_rejects_other_natives() {
	let e = err(r#"
		def(S) { export; ts_bool(on); } => container {
			field(on) => u8;
		};
	"#);
	assert!(e.contains("two variants without values"), "{e}");
}
