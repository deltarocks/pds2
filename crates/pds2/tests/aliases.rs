use anyhow::{Result, anyhow};
use pds2_core::generator::{GeneratorOutput, rust, typescript};
use pds2_core::mir::{self, TypeKind, TypeMap};
use pds2_core::{ast, hir};

const PRELUDE: &str = r#"import("specializer:bytes", u8, u16be);
import("specializer:protodef", container, buffer, array, union);
"#;

fn compile(text: &str) -> Result<TypeMap> {
	let reg = pds2::registry();
	let ast = ast::parse(&format!("{PRELUDE}{text}")).map_err(|e| anyhow!("{e}"))?;
	mir::from_hir(&hir::parse_ast(ast, &reg)?, &reg)
}

fn err(text: &str) -> String {
	format!("{:#}", compile(text).expect_err("should be rejected"))
}

fn fields(types: &TypeMap, name: &str) -> Vec<String> {
	let def = types
		.0
		.values()
		.find(|d| d.name.readable_name() == name)
		.unwrap_or_else(|| panic!("no {name}"));
	let TypeKind::Native(n) = &def.kind else {
		panic!("{name} is not a native");
	};
	n.fields
		.iter()
		.map(|(f, _)| f.as_str().to_owned())
		.collect()
}

#[test]
fn bodies_go_through_aliases() {
	let types = compile(
		"def(cont) => container;
		def(Msg) => cont { field(a) => u8; field(b) => u16be; };",
	)
	.unwrap();
	assert_eq!(fields(&types, "Msg"), ["a", "b"]);
	insta::assert_snapshot!(err(
		"def(Pair) => container { field(a) => u8; };
		def(Bad) => container { field(p) => Pair { field(b) => u8; }; };"
	));
}

#[test]
fn arguments_and_types_pick_overloads_through_aliases() {
	compile(
		"def(buf) => buffer;
		def(Msg) => container {
			field(n) => u8;
			field(counted) => buf(count: ../n);
			field(prefixed) => buf(Count: u8);
		};",
	)
	.unwrap();
	compile(
		"def(list) { type(Value); } => array => Value;
		def(Msg) => container { field(n) => u8; field(items) => list(count: ../n) => u16be; };",
	)
	.unwrap();
	let report = [
		(
			"duplicate argument",
			err("def(three) => array(count: 3) => u8;
				def(Msg) => container { field(items) => three(count: 4); };"),
		),
		(
			"ambiguous overload",
			err("def(buf) => buffer; def(Msg) => container { field(b) => buf; };"),
		),
	]
	.map(|(k, v)| format!("[{k}]\n{v}"))
	.join("\n\n");
	insta::assert_snapshot!(report);
}

#[test]
fn aliases_with_arguments_of_their_own_forward_the_rest() {
	compile(
		"def(Choice) { argument(k) => u8; } => union(tag: ./$k) {
			variant(one, match: 1) => u8;
			variant(two, match: 2) => u16be;
		};
		def(Msg) => container { field(k) => u8; field(picked) => Choice(k: ../k); };",
	)
	.unwrap();
}

#[test]
fn library_helpers_are_bound_by_aliases() {
	let reg = pds2::registry();
	let generate = |text: &str| -> Result<()> {
		let types = compile(text)?;
		let mut out = GeneratorOutput::new();
		rust::generate(&types, &mut out, &reg, None, &[])
	};
	generate(
		r#"import("specializer:protodef", option, protodef_option);
		import("specializer:bytes", bool);
		def(Msg) => container { field(a) => option => u8; field(b) => protodef_option(Present: bool) => u16be; };"#,
	)
	.unwrap();
	let report = [
		(
			"non-bool Present",
			format!(
				"{:#}",
				generate(
					r#"import("specializer:protodef", protodef_option);
					def(Msg) => container { field(a) => protodef_option(Present: u16be) => u8; };"#,
				)
				.unwrap_err()
			),
		),
		(
			"bits Present in bytes",
			err(r#"import("specializer:protodef", protodef_option);
				import("specializer:csn1", flag);
				def(bit) => flag(size: 1);
				def(Msg) => container { field(a) => protodef_option(Present: bit) => u8; };"#),
		),
	]
	.map(|(k, v)| format!("[{k}]\n{v}"))
	.join("\n\n");
	insta::assert_snapshot!(report);
}

#[test]
fn prelude_aliases_generate_under_their_names() {
	let reg = pds2::registry();
	let types = compile(
		r#"import("specializer:minecraft_data", registryEntryHolder, registryEntryHolderSet);
		import("specializer:protodef", pstring, bitflags);
		import("specializer:bytes", varint);
		def(Msg) => container {
			field(holder) => registryEntryHolder(baseName: "id") { field(data) => u8; };
			field(set) => registryEntryHolderSet(baseName: "ids") { field(name) => pstring(Count: varint); };
			field(flags) => bitflags => u8 { flag(a); flag(b); };
		};"#,
	)
	.unwrap();
	let mut rust = GeneratorOutput::new();
	rust::generate(&types, &mut rust, &reg, None, &[]).unwrap();
	let mut files: Vec<String> = rust
		.keys()
		.map(|p| p.to_string_lossy().into_owned())
		.collect();
	files.sort();
	insta::assert_snapshot!(files.join("\n"));
	let mut ts = GeneratorOutput::new();
	typescript::generator(&types, &mut ts, &reg).unwrap();
}

#[test]
fn argument_types_may_be_aliases_of_generic_natives() {
	let schema = |argument: &str| {
		format!(
			r#"import("specializer:bytes", u8, varint);
			import("specializer:protodef", container, option, pstring);
			def(string) => pstring(Count: varint);
			def(same) => string;
			def(Named) {{
				argument(name) => {argument};
			}} => container {{
				field(a) => u8;
			}};
			def(Root) => container {{
				field(first) => string;
				field(x) => Named(name: ../first);
			}};"#
		)
	};
	let reg = pds2::registry();
	for argument in ["string", "same", "pstring(Count: varint)"] {
		let ast = ast::parse(&schema(argument)).unwrap();
		let hir = hir::parse_ast(ast, &reg).unwrap();
		mir::from_hir(&hir, &reg).unwrap_or_else(|e| panic!("{argument}: {e:#}"));
	}
}
