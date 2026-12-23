use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use anyhow::Result;
use pds2_core::generator::GeneratorOutput;
use pds2_core::mir;
use pds2_core::module::{ModuleSpec, parse_program};

const SCHEMA: &str = r#"import("specializer:bytes", u8, u32be);
import("specializer:protodef", container, union);
import("specializer:csn1", container as bits_container, uint8, flag, choice, spare, bits_to);
output(model) { repr(lean::model) { codec(selection) { def(Header); }; }; };
def(Flags) { mangle; } => bits_to(octets: 1) => choice {
	variant(request, bits: 'b0) => bits_container {
		field(target) => uint8(size: 2);
		field(has_rid) => flag(size: 1);
		field(reserved) => spare(size: 4);
	};
	variant(response, bits: 'b1) => bits_container {
		field(reserved) => spare(size: 7);
	};
};
def(Header) => container {
	virtual_field(flags, value: match(./body) {
		(request: $r) => (request: (target: ./$r/target/@tag, has_rid: HAS_RID, reserved: ()));
		(response: $r) => (response: (reserved: ()));
	}) => Flags;
	field(body) => union(tag: ../flags) {
		variant(request, match: (request: $f)) => container {
			field(target) => union(tag: ../../$f/target) {
				variant(service, match: 0) => u32be;
				variant(cap, match: 1) => u8;
			};
			field(rid) => union(tag: ../../$f/has_rid) {
				variant(none, match: false);
				variant(some, match: true) => u8;
			};
		};
		variant(response, match: (response: $f)) => container {
			field(from) => u8;
		};
	};
};"#;

fn model(schema: &str) -> Result<String> {
	let reg = pds2::registry();
	let files: BTreeMap<String, String> = [("root.pds".to_owned(), schema.to_owned())].into();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	let types = mir::from_hir(&program.ns, &reg)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::lean::generate(&types, &mut out, &reg)?;
	Ok(out[&PathBuf::from("./model/Model.lean")].clone())
}

fn check_lean(code: &str) {
	let mut child = match Command::new("lean")
		.arg("--stdin")
		.stdin(Stdio::piped())
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
	{
		Ok(child) => child,
		Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
		Err(e) => panic!("failed to spawn lean: {e}"),
	};
	child
		.stdin
		.take()
		.unwrap()
		.write_all(code.as_bytes())
		.unwrap();
	let output = child.wait_with_output().unwrap();
	assert!(
		output.status.success(),
		"lean typecheck failed:\nstdout:\n{}\nstderr:\n{}\n--- code ---\n{code}",
		String::from_utf8_lossy(&output.stdout),
		String::from_utf8_lossy(&output.stderr),
	);
}

fn without_prelude(code: &str) -> &str {
	code.split_once("\nend Codec\n")
		.map_or(code, |(_, rest)| rest.trim_start_matches('\n'))
}

#[test]
fn virtual_fields_are_proved_against_the_tags_they_feed() {
	let lean = model(&SCHEMA.replace("HAS_RID", "./$r/rid/@tag")).unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(lean);
}

#[test]
fn the_reconstruction_is_modelled_as_written() {
	let lean = model(&SCHEMA.replace("HAS_RID", "true")).unwrap();
	insta::assert_snapshot!(lean);
}

#[test]
fn a_model_needs_roots() {
	let e = model(
		&SCHEMA
			.replace("HAS_RID", "true")
			.replace("codec(selection) { def(Header); };", ""),
	)
	.unwrap_err();
	insta::assert_snapshot!(format!("{e:#}"));
}

#[test]
fn a_model_proves_something() {
	let e = model(
		r#"import("specializer:bytes", u8);
		import("specializer:protodef", container);
		output(model) { repr(lean::model) { codec(selection) { def(Plain); }; }; };
		def(Plain) => container { field(a) => u8; };"#,
	)
	.unwrap_err();
	insta::assert_snapshot!(format!("{e:#}"));
}

#[test]
fn a_model_rejects_unknown_codecs() {
	let e = model(
		&SCHEMA
			.replace("HAS_RID", "true")
			.replace("codec(selection)", "codec(der)"),
	)
	.unwrap_err();
	insta::assert_snapshot!(format!("{e:#}"));
}

#[test]
fn totality_is_its_own_codec() {
	let schema = SCHEMA.replace("HAS_RID", "./$r/rid/@tag");
	let lean = model(&schema.replace(
		"codec(selection) { def(Header); };",
		"codec(selection) { def(Header); }; codec(totality) { def(Header); };",
	))
	.unwrap();
	// Note: `HeaderBodyRequestTarget` only covers 0 and 1 out of Fin 4, so `select_total`
	// intentionally fails Lean unless all arms are covered; we snapshot the generated theorem.
	insta::assert_snapshot!(lean);
}

#[test]
fn thrown_arms_select_nothing() {
	let throws = SCHEMA
		.replace("HAS_RID", "./$r/rid/@tag")
		.replace(
			r#"import("specializer:protodef", container, union);"#,
			r#"import("specializer:protodef", container, union);
import("specializer:generic", throw);
error(BadTarget) { field(target) => u8; };"#,
		)
		.replace(
			"codec(selection) { def(Header); };",
			"codec(selection) { def(Header); }; codec(totality) { def(Header); };",
		);
	let listed = model(&throws.replace(
		"variant(cap, match: 1) => u8;",
		"variant(cap, match: 1) => u8;
				variant(two, match: 2) => throw(BadTarget(target: 2));
				variant(three, match: 3) => throw(BadTarget(target: 3));",
	))
	.unwrap();
	check_lean(&listed);
	insta::assert_snapshot!("thrown_arms_listed", listed);

	let rest = model(
		r#"import("specializer:bytes", u8, u32be);
		import("specializer:protodef", container, union);
		import("specializer:generic", throw);
		output(model) { repr(lean::model) { codec(selection) { def(Message); }; codec(totality) { def(Message); }; }; };
		error(UnknownKind) { field(kind) => u8; };
		def(Message) => container {
			virtual_field(kind, value: ./body/@tag) => u8;
			field(body) => union(tag: ../kind) {
				variant(ping, match: 0) => u32be;
				variant(pong, match: 1) => u8;
				variant(banned, match: 3) => throw(UnknownKind(kind: 3));
				default => throw(UnknownKind(kind: ../$tag));
			};
		};"#,
	)
	.unwrap();
	check_lean(&rest);
	insta::assert_snapshot!("thrown_arms_rest", rest);
}

#[test]
fn thrown_patterns_select_nothing() {
	let lean = model(
		&SCHEMA
			.replace("HAS_RID", "./$r/rid/@tag")
			.replace(
				r#"import("specializer:protodef", container, union);"#,
				r#"import("specializer:protodef", container, union);
import("specializer:generic", throw);
error(Cancelled) {};"#,
			)
			.replace("variant(request, bits: 'b0)", "variant(request, bits: 'b00)")
			.replace("field(reserved) => spare(size: 4);", "field(reserved) => spare(size: 3);")
			.replace(
				"variant(response, bits: 'b1)",
				"variant(cancel, bits: 'b01) => bits_container {
		field(reserved) => spare(size: 6);
	};
	variant(response, bits: 'b1)",
			)
			.replace(
				"field(body) => union(tag: ../flags) {",
				"field(body) => union(tag: ../flags) {
		variant(cancel, match: (cancel: $f)) => throw(Cancelled);",
			),
	)
	.unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(lean);
}

#[test]
fn bytes_and_bits_codecs_generate_lean_encode_and_decode() {
	let schema = SCHEMA
		.replace("HAS_RID", "./$r/rid/@tag")
		.replace(
			"codec(selection) { def(Header); };",
			"codec(selection) { def(Header); }; codec(bytes) { def(Header); };",
		);
	let lean = model(&schema).unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(without_prelude(&lean));
}

#[test]
fn wire_codecs_cover_protodef_generic_and_protobuf_types() {
	let lean = model(
		r#"import("specializer:bytes", u8, i16le, u32be, varint, bool);
		import("specializer:protodef", container, union, array, map, option, bitfield, bitflags, buffer, pstring);
		import("specializer:generic", padded_to, terminated);
		import("specializer:protobuf", message, enum, int32, string as pb_string);
		output(model) {
			repr(lean::model) {
				codec(bytes) {
					def(Packet);
					def(ProtoMsg);
				};
			};
		};
		def(Flags) => bitflags(Value: u8) {
			flag(a);
			flag(b);
		};
		def(Packed) => bitfield {
			field(hi, size: 4, signed: false);
			field(lo, size: 4, signed: true);
		};
		def(Packet) => container {
			field(num) => i16le;
			field(v) => varint;
			field(opt) => option => u8;
			field(arr) => array(Count: u8) => u32be;
			field(tbl) => map(Count: u8, Key: u8) => pstring(Count: u8);
			field(buf) => buffer(Count: u8);
			field(flags) => Flags;
			field(packed) => Packed;
			field(pad) => padded_to(octets: 4) => u8;
			field(term) => terminated(end: u8(0)) => u8;
		};
		def(Kind) => enum(Tag: int32) {
			value(zero, number: 0);
			value(one, number: 1);
		};
		def(ProtoMsg) => message {
			optional(id, number: 1) => int32;
			implicit(kind, number: 2) => Kind;
			repeated(tags, number: 3) => pb_string;
		};"#,
	)
	.unwrap();
	check_lean(&lean);
	insta::assert_snapshot!(without_prelude(&lean));
}

const GRID: &str = r#"import("specializer:bytes", varint, u8);
import("specializer:protodef", array, container);
import("specializer:generic", assert);
def_native(nbt);
output(model) { repr(lean::model) { codec(work) { def(Recipe); }; }; };
def(Ingredient) => container { field(item) => varint; field(tag) => nbt; };
def(GridSize) => SIZE;
def(Recipe) => container {
	field(width) => GridSize;
	field(height) => GridSize;
	field(ingredients) => array(count: ../width) => array(count: ../../height) => array(Count: varint) => Ingredient;
};"#;

const BOUNDED: &str = "assert(assertion: ./$value <= 10) => varint";

fn lean(code: &str) -> Option<std::process::Output> {
	let mut child = match Command::new("lean")
		.arg("--stdin")
		.stdin(Stdio::piped())
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
	{
		Ok(child) => child,
		Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
			assert!(
				std::env::var_os("PDS2_REQUIRE_LEAN").is_none(),
				"PDS2_REQUIRE_LEAN is set and there is no lean"
			);
			return None;
		}
		Err(e) => panic!("failed to spawn lean: {e}"),
	};
	child
		.stdin
		.take()
		.unwrap()
		.write_all(code.as_bytes())
		.unwrap();
	Some(child.wait_with_output().unwrap())
}

fn without_work_prelude(code: &str) -> &str {
	code.split_once("\nend Work\n")
		.map_or(code, |(_, rest)| rest.trim_start_matches('\n'))
}

#[test]
fn work_of_a_bounded_grid_is_linear() {
	let model = model(&GRID.replace("SIZE", BOUNDED)).unwrap();
	check_lean(&model);
	insta::assert_snapshot!(without_work_prelude(&model));
}

#[test]
fn work_is_proved_from_the_axioms_of_lean_alone() {
	let model = model(&GRID.replace("SIZE", BOUNDED)).unwrap();
	let asked = format!("{model}\n#print axioms Pds.Recipe.decode_work\n");
	if let Some(output) = lean(&asked) {
		let out = String::from_utf8_lossy(&output.stdout).into_owned();
		assert!(output.status.success(), "{out}");
		assert!(out.contains("[propext, Classical.choice, Quot.sound]"), "{out}");
	}
}

#[test]
fn work_of_an_unbounded_grid_is_refused() {
	for size in ["varint", "assert(assertion: ./$value <= 70000) => varint"] {
		let e = model(&GRID.replace("SIZE", size)).unwrap_err();
		insta::assert_snapshot!("unbounded_grid", format!("{e:#}"));
	}
}

#[test]
fn lean_does_not_accept_an_unbounded_grid() {
	let model = model(&GRID.replace("SIZE", BOUNDED)).unwrap();
	let unbounded = model.replace("(some 10)", "none");
	assert_ne!(model, unbounded);
	if let Some(output) = lean(&unbounded) {
		assert!(!output.status.success());
		let out = String::from_utf8_lossy(&output.stdout).into_owned();
		assert!(out.contains("Work.Table.agrees bounds shapes bounds.types = true\nis false"), "{out}");
	}
}

#[test]
fn no_constant_bounds_the_work_of_an_unbounded_grid() {
	let model = model(&GRID.replace("SIZE", BOUNDED)).unwrap();
	let prelude = model.split_once("\nend Work\n").unwrap().0;
	check_lean(&format!(
		"{prelude}
def grid (item : Shape) : Shape := .seq (.read 1) (.seq (.read 1) (.many 0 none (.many 0 none item)))

theorem unbounded (types : Table Shape) (natives : Native) (item : Shape) (n : Nat) :
    Run types natives (grid item) 2 2 n (n + 2) true := by
  have loop : ∀ n len, Run types natives (.many 0 none (.many 0 none item)) len 0 n n true := by
    intro n
    induction n with
    | zero => intro len; exact .many_done
    | succ n ih =>
      intro len
      have h := Run.many_next (least := 0) (limit := none) (len := len) (by simp)
        (Run.many_done (types := types) (natives := natives) (limit := none) (item := item))
        (ih (len - 0))
      simpa using h
  have h := Run.seq (Run.read (types := types) (natives := natives) (n := 1) (len := 2) (by omega))
    (Run.seq (Run.read (n := 1) (by omega)) (loop n _))
  simpa [grid, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem no_bound (types : Table Shape) (natives : Native) (item : Shape) (a b : Nat) :
    ∃ items steps, Run types natives (grid item) 2 2 items steps true ∧ a * 2 + b < steps :=
  ⟨a * 2 + b, _, unbounded types natives item _, by omega⟩

end Work

end Pds
"
	));
}

#[test]
fn work_assumes_nothing_silently() {
	let e = model(&GRID.replace("SIZE", BOUNDED).replace(
		"def_native(nbt);",
		"@reads nothing def_native(nbt);",
	));
	check_lean(&e.unwrap());
	let e = model(
		r#"import("specializer:bytes", varint);
		import("specializer:protodef", array);
		@reads nothing def_native(blank);
		output(model) { repr(lean::model) { codec(work) { def(Blanks); }; }; };
		def(Blanks) => array(Count: varint) => blank;"#,
	)
	.unwrap_err();
	insta::assert_snapshot!("items_that_read_nothing", format!("{e:#}"));
}

#[test]
fn work_covers_recursion_and_rewound_reads() {
	let model = model(
		r#"import("specializer:bytes", u8, i32be, u16be, varint);
		import("specializer:protodef", array, container, union, option, bitfield, buffer, pstring);
		import("specializer:generic", terminated);
		output(model) { repr(lean::model) { codec(work) { def(Tag); def(Flags); }; }; };
		def(Flags) => bitfield { field(a, size: 4, signed: false); field(b, size: 4, signed: false); };
		def(Payload) { argument(type); } => union(tag: ./$type) {
			variant(end, match: 0);
			variant(bytes, match: 7) => buffer(Count: i32be);
			variant(text, match: 8) => pstring(Count: u16be);
			variant(list, match: 9) => List;
			variant(compound, match: 10) => Compound;
			variant(ints, match: 11) => array(count: 2048) => i32be;
			variant(maybe, match: 12) => option => Flags;
		};
		def(List) => container {
			field(type) => u8;
			field(items) => array(Count: varint) => Entry;
		};
		def(Entry) => container {
			virtual_field(type, value: ./value/@tag) => u8;
			field(name) => pstring(Count: u16be);
			field(value) => Payload(type: ../type);
		};
		def(Compound) => terminated(end: u8(0)) => Entry;
		def(Tag) => container {
			virtual_field(type, value: ./value/@tag) => u8;
			field(value) => Payload(type: ../type);
		};"#,
	)
	.unwrap();
	check_lean(&model);
	insta::assert_snapshot!(without_work_prelude(&model));
}

const MODELLED: &str = r#"import("specializer:bytes", u8, varint);
import("specializer:protodef", array, container);
def_native(optionalNbt) { repr(lean::model) { codec(work) { reads(End); reads(Entry); }; }; };
output(model) { repr(lean::model) { codec(work) {
	def(Slot);
}; }; };
def(End) => u8;
def(Entry) => container { field(type) => u8; field(data) => array(Count: varint) => u8; };
def(Slot) => array(Count: varint) => optionalNbt;"#;

#[test]
fn work_of_a_native_is_that_of_its_models() {
	let model = model(MODELLED).unwrap();
	check_lean(&model);
	assert!(!model.contains("UNJUSTIFIED"));
	insta::assert_snapshot!(without_work_prelude(&model));
}

#[test]
fn a_native_without_a_model_is_shown_as_unjustified() {
	let model = model(&MODELLED.replace("reads(End); reads(Entry);", "")).unwrap();
	check_lean(&model);
	assert!(model.contains("UNJUSTIFIED"));
	assert!(model.contains("«optionalNbt» : Work.Reads run 0 1"));
}

#[test]
fn only_the_work_codec_models_natives() {
	let e = model(&MODELLED.replace("codec(work) { reads", "codec(bytes) { reads")).unwrap_err();
	insta::assert_snapshot!("native_outside_of_work", format!("{e:#}"));
}

#[test]
fn work_covers_chunk_data() {
	let model = model(
		r#"import("specializer:bytes", i16be, varint);
		import("specializer:protodef", container);
		import("specializer:minecraft_data", biomeContainer, chunkColumn, chunkSections, palettedContainer);
		output(model) { repr(lean::model) { codec(work) { def(Chunk); def(OldChunk); }; }; };
		def(Section) => container {
			field(blockCount) => i16be;
			field(states) => palettedContainer(entries: 4096, bits: 15, format: "bare") => varint;
			field(biomes) => biomeContainer(entries: 64, format: "single") => varint;
		};
		def(Chunk) => chunkSections(Count: varint, padded: true) => Section;
		def(OldChunk) => chunkColumn(bits: 13, format: "listed") => varint;"#,
	)
	.unwrap();
	check_lean(&model);
	insta::assert_snapshot!(without_work_prelude(&model));
}

fn table(schema: &str) -> Result<(String, String)> {
	let reg = pds2::registry();
	let files: BTreeMap<String, String> = [("root.pds".to_owned(), schema.to_owned())].into();
	let program = parse_program(&ModuleSpec::File("root.pds".to_owned()), None, &files, &reg)?;
	let types = mir::from_hir(&program.ns, &reg)?;
	let mut out = GeneratorOutput::new();
	pds2_core::generator::lean::generate(&types, &mut out, &reg)?;
	let mut file = |name: &str| out.remove(&PathBuf::from("./model").join(name)).unwrap();
	Ok((file("Model.lean"), file("Memory.txt")))
}

fn without_memory_prelude(code: &str) -> &str {
	code.split_once("\nend Memory\n")
		.map_or(code, |(_, rest)| rest.trim_start_matches('\n'))
}

const SHOP: &str = r#"import("specializer:bytes", u8, u16be, i32be, varint);
import("specializer:protodef", array, buffer, container, map, option, pstring, union);
import("specializer:generic", terminated);
def_native(blob) {
	repr(rust::default) { layout(size: 24); codec(bytes) { least(2); }; };
	repr(lean::model) { codec(work) { reads(Raw); }; };
};
output(model) { repr(lean::model) { codec(memory) { def(Shop); }; }; };
def(Raw) => buffer(Count: u16be);
def(Price) => container { field(id) => varint; field(amount) => i32be; };
def(Item) => union(Tag: u8) {
	variant(none, match: 0);
	variant(named, match: 1) => pstring(Count: varint);
	variant(priced, match: 2) => array(Count: varint) => Price;
	variant(blobs, match: 3) => array(Count: varint) => blob;
	variant(stock, match: 4) => map(Count: varint, Key: u16be) => u8;
};
def(Shop) => container {
	field(items) => array(Count: varint) => Item;
	field(notes) => terminated(end: u8(255)) => option => Price;
};"#;

#[test]
fn memory_is_linear_in_the_input() {
	let (model, table) = table(SHOP).unwrap();
	check_lean(&model);
	insta::assert_snapshot!("memory_model", without_memory_prelude(&model));
	insta::assert_snapshot!("memory_table", table);
}

#[test]
fn memory_is_proved_from_the_axioms_of_lean_alone() {
	let (model, _) = table(SHOP).unwrap();
	let asked = format!("{model}\n#print axioms Pds.Shop.decode_memory\n");
	if let Some(output) = lean(&asked) {
		let out = String::from_utf8_lossy(&output.stdout).into_owned();
		assert!(output.status.success(), "{out}");
		assert!(out.contains("[propext, Classical.choice, Quot.sound]"), "{out}");
	}
}

#[test]
fn lean_does_not_accept_a_smaller_factor() {
	let (model, table) = table(SHOP).unwrap();
	let factor: u64 = (table.lines())
		.find_map(|line| line.split_whitespace().next()?.parse().ok())
		.unwrap();
	let smaller = model.replace(
		&format!("memoryBounds{factor} : Memory.Bounds where\n  slope := {factor}\n"),
		&format!(
			"memoryBounds{factor} : Memory.Bounds where\n  slope := {}\n",
			factor - 1
		),
	);
	assert_ne!(model, smaller);
	if let Some(output) = lean(&smaller) {
		assert!(!output.status.success());
	}
}

#[test]
fn memory_covers_recursion_and_chunks() {
	let (model, table) = table(
		r#"import("specializer:bytes", i16be, i32be, u8, varint);
		import("specializer:protodef", array, container, union);
		import("specializer:minecraft_data", biomeContainer, chunkColumn, chunkSections, palettedContainer);
		output(model) { repr(lean::model) { codec(memory) { def(Tree); def(Chunk); def(OldChunk); }; }; };
		def(Tree) => union(Tag: u8) {
			variant(leaf, match: 0) => i32be;
			variant(nodes, match: 1) => array(Count: i32be) => Tree;
		};
		def(Section) => container {
			field(blockCount) => i16be;
			field(states) => palettedContainer(entries: 4096, bits: 15, format: "bare") => varint;
			field(biomes) => biomeContainer(entries: 64, format: "single") => varint;
		};
		def(Chunk) => chunkSections(Count: varint, padded: true) => Section;
		def(OldChunk) => chunkColumn(bits: 13, format: "listed") => varint;"#,
	)
	.unwrap();
	check_lean(&model);
	insta::assert_snapshot!("memory_of_recursion_and_chunks", table);
}

#[test]
fn a_loop_with_keys_allocates_no_more_than_for_all_of_them() {
	let schema = |key: &str| {
		format!(
			r#"import("specializer:bytes", u8, i64be);
			import("specializer:minecraft_data", entityMetadataLoop);
			import("specializer:protodef", container, option);
			output(model) {{ repr(lean::model) {{ codec(memory) {{ def(Entries); }}; }}; }};
			def(Entries) => entityMetadataLoop(end: u8(255)) => container {{
				field({key}) => u8;
				field(value) => option => i64be;
			}};"#
		)
	};
	let (model, bounded) = table(&schema("key")).unwrap();
	check_lean(&model);
	let (_, unbounded) = table(&schema("slot")).unwrap();
	insta::assert_snapshot!("memory_of_a_loop", format!("{bounded}\n{unbounded}"));
}

#[test]
fn memory_that_nothing_bounds_is_refused() {
	let error = |from: &str, to: &str| {
		assert!(SHOP.contains(from));
		format!("{:#}", table(&SHOP.replace(from, to)).unwrap_err())
	};
	insta::assert_snapshot!(
		"memory_needs_the_least_size",
		error("least(2);", "")
	);
	insta::assert_snapshot!(
		"memory_checks_the_least_size",
		error("least(2);", "least(3);")
	);
	insta::assert_snapshot!(
		"memory_needs_the_size",
		error("layout(size: 24);", "")
	);
	insta::assert_snapshot!(
		"memory_factor_is_exceeded",
		error("def(Shop);", "def(Shop, factor: 10);")
	);
}
