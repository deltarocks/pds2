use pds2_core::{ast, hir, mir};

const NATIVES: &str = r#"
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
fn nominal_wraps_a_scalar() {
	let e = err(r#"
		def(N) { nominal; } => container {
			field(a) => u8;
		};
	"#);
	assert!(e.contains("not an alias"), "{e}");
}

#[test]
fn nominal_stays_out_of_expressions() {
	let e = err(r#"
		def(N) { nominal; } => u8;
		def(T) { export; } => container {
			field(n) => N;
			field(items) => array(count: ../n) => u8;
		};
	"#);
	assert!(e.contains("used in an expression"), "{e}");
}
