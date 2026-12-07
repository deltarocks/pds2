#[test]
fn every_specializer_registers_an_encoder() {
	let reg = pds2::registry();
	let missing: Vec<(&str, &str)> = reg
		.all_specializers()
		.into_iter()
		.filter(|(library, name)| !reg.has_encoder_in(Some(library), name))
		.collect();
	assert!(missing.is_empty(), "no encoder for {missing:?}");
}
