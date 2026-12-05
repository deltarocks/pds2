use pds2_cli::clap::{self, Parser};

#[derive(Parser)]
enum Opts {
	#[command(flatten)]
	Core(pds2_cli::CoreCommand),
}

fn main() {
	pds2_cli::main(|| {
		let mut reg = pds2_core::specializer::Registry::default();
		pds2_specializer_bytes::register(&mut reg);
		pds2_specializer_generic::register(&mut reg);
		pds2_specializer_asn1::register(&mut reg, pds2_specializer_asn1::Rules::Ber);
		match Opts::parse() {
			Opts::Core(cmd) => cmd.run(&reg),
		}
	})
}
