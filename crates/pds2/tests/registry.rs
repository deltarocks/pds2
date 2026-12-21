#[test]
fn every_specializer_with_a_layout_registers_an_encoder() {
	let reg = pds2::registry();
	let missing: Vec<(&str, &str)> = reg
		.all_specializers()
		.into_iter()
		.filter(|(library, name)| {
			reg.layout_in(Some(library), name).is_some()
				|| reg.struct_lowering_in(Some(library), name).is_some()
		})
		.filter(|(library, name)| !reg.has_encoder_in(Some(library), name))
		.collect();
	assert!(missing.is_empty(), "no encoder for {missing:?}");
}
