use std::collections::BTreeMap;

use anyhow::Result;
use pds2_core::generator::rust::size;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};

const TYPES: &str = r#"
def(Unused) { export; } => container { field(n) => u8; };
def(Direct) { export; } => container { field(n) => u8; field(body) => blob; };
def(Maybe) { export; } => option => blob;
def(Listed) { export; } => array(Count: u8) => blob;
def(Either) { export; } => union(Tag: u8) {
	variant(body, match: 0) => blob;
	variant(number, match: 1) => u8;
};
"#;

fn sizes(layout: &str) -> Result<BTreeMap<String, u64>> {
	let text = format!(
		r#"import("specializer:bytes", u8, bool);
		import("specializer:protodef", container, array, option, union);
		output() {{ repr(rust::default) {{ codec(bytes) {{ def(Unused); }}; }}; }};
		def_native(blob) {{ {layout} }};
		{TYPES}"#
	);
	let reg = pds2::registry();
	let files = BTreeMap::from([("root.pds".to_owned(), text)]);
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	let types = mir::from_hir(&program.ns, &reg)?;
	let sizes = size::sizes(&types, &reg, &size::boxed(&types, &reg)?)?;
	Ok(["Unused", "Direct", "Maybe", "Listed", "Either"]
		.into_iter()
		.filter_map(|name| {
			let id = types.0.keys().find(|id| types[**id].name.item.as_str() == name)?;
			Some((name.to_owned(), *sizes.get(id)?))
		})
		.collect())
}

fn expected(sizes: &[(&str, u64)]) -> BTreeMap<String, u64> {
	sizes.iter().map(|(n, s)| ((*n).to_owned(), *s)).collect()
}

#[test]
fn a_native_without_a_size_leaves_its_holders_without() {
	assert_eq!(sizes("").unwrap(), expected(&[("Unused", 1), ("Listed", 24)]));
}

#[test]
fn a_stated_size_is_used() {
	assert_eq!(
		sizes("repr(rust::default) { layout(size: 16, align: 16); };").unwrap(),
		expected(&[("Unused", 1), ("Direct", 32), ("Maybe", 32), ("Listed", 24), ("Either", 32)])
	);
}

#[test]
fn a_niche_only_saves_the_tag_of_empty_variants() {
	assert_eq!(
		sizes("repr(rust::default) { layout(size: 40, niche: true); };").unwrap(),
		expected(&[("Unused", 1), ("Direct", 48), ("Maybe", 40), ("Listed", 24), ("Either", 48)])
	);
}

#[test]
fn wrong_statements_are_rejected() {
	let errors: Vec<String> = [
		"repr(rust::default) { layout(size: 12); };",
		"repr(rust::default) { layout(size: 24, align: 12); };",
		"repr(rust::default) { layout(align: 8); };",
		"repr(rust::default) { layout(size: 8); layout(size: 16); };",
		"repr(rust::default) { layout(size: 8); }; repr(rust::default) { layout(size: 16); };",
		"repr(rust::view) { layout(size: 8); };",
	]
	.iter()
	.map(|stated| format!("{stated}\n{:#}", sizes(stated).expect_err("should be rejected")))
	.collect();
	insta::assert_snapshot!(errors.join("\n\n"));
}

#[test]
fn large_variants_are_boxed_where_a_list_holds_the_enum() {
	let text = r#"import("specializer:bytes", u8, u64be, void);
		import("specializer:protodef", container, array, option, union, pstring);
		output() { repr(rust::default) { codec(bytes) { def(Root); }; }; };
		def(Six) => container {
			field(a) => u64be; field(b) => u64be; field(c) => u64be;
			field(d) => u64be; field(e) => u64be; field(f) => u64be;
		};
		def(Five) => container {
			field(a) => u64be; field(b) => u64be; field(c) => u64be;
			field(d) => u64be; field(e) => u64be;
		};
		def(Packet) => union(Tag: u8) { variant(six, match: 0) => Six; };
		def(Inner) => union(Tag: u8) {
			variant(six, match: 0) => Six;
			variant(five, match: 1) => Five;
			default => void;
		};
		def(Outer) => union(Tag: u8) {
			variant(inner, match: 0) => container { field(inner) => Inner; };
			variant(more, match: 1) => container { field(inner) => Inner; field(n) => u64be; };
			variant(listed, match: 2) => array(Count: u8) => u8;
			default => Six;
		};
		def(Held) => container { field(outer) => option => Outer; };
		def(Hidden) => union(Tag: u8) { variant(six, match: 0) => Six; variant(n, match: 1) => u8; };
		def(Boxes) => union(Tag: u8) {
			variant(hidden, match: 0) => container {
				field(a) => Six; field(hidden) => Hidden;
			};
			variant(n, match: 1) => u8;
		};
		def(Root) => container {
			field(packet) => Packet;
			field(list) => array(Count: u8) => Held;
			field(boxes) => array(Count: u8) => Boxes;
		};"#;
	let reg = pds2::registry();
	let files = BTreeMap::from([("root.pds".to_owned(), text.to_owned())]);
	let root = ModuleSpec::File("root.pds".to_owned());
	let program = parse_program(&root, None, &files, &reg).unwrap();
	let types = mir::from_hir(&program.ns, &reg).unwrap();
	let boxed: Vec<String> = size::boxed(&types, &reg)
		.unwrap()
		.iter()
		.map(|(id, slot)| format!("{}.{}", types[*id].name.item.as_str(), slot.as_str()))
		.collect();
	let mut boxed: Vec<&str> = boxed.iter().map(String::as_str).collect();
	boxed.sort_unstable();
	assert_eq!(boxed, ["Boxes.hidden", "Outer.default", "Outer.inner", "Outer.more"]);
}
