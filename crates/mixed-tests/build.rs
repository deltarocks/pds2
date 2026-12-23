fn main() -> pds2_build::Result<()> {
	pds2_build::compile("mixed.pds", &pds2::registry())
}
