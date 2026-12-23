fn main() -> pds2_build::Result<()> {
	pds2_build::compile("asn1.pds", &pds2::registry())
}
