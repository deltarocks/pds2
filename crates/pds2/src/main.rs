use std::fs;
use std::io::{self, Write as _};
use std::path::PathBuf;

use anyhow::{Context as _, anyhow};
use pds2_cli::CoreCommand;
use pds2_cli::clap::{self, Parser, Subcommand};
use tracing::info;

#[derive(Parser)]
enum Opts {
	#[command(flatten)]
	Core(CoreCommand),
	/// Protocol buffers
	#[command(subcommand)]
	Protobuf(Protobuf),
}

#[derive(Subcommand)]
enum Protobuf {
	/// Convert a protobuf FileDescriptorSet (`protoc --include_imports --descriptor_set_out`)
	Convert {
		from: PathBuf,
		/// .proto files (as named in the set) whose types, and everything they reach, to convert
		#[arg(long)]
		root: Vec<String>,
		#[arg(long)]
		to: PathBuf,
	},
	/// Encode a value written in pds syntax to binary, written to stdout
	Encode {
		schema: PathBuf,
		/// Type of the value, when it isn't written as `root::Type(...)`
		#[arg(long = "type")]
		ty: Option<String>,
		value: PathBuf,
	},
	/// Decode a binary value to pds syntax, written to stdout
	Decode {
		schema: PathBuf,
		#[arg(long = "type")]
		ty: String,
		value: PathBuf,
	},
}

fn main() {
	pds2_cli::main(|| {
		match Opts::parse() {
			Opts::Core(cmd) => cmd.run(&pds2::registry())?,
			Opts::Protobuf(Protobuf::Convert { from, root, to }) => {
				let data = fs::read(&from)?;
				let set = protobuf_descriptor::decode(&data)
					.map_err(|e| anyhow!("decoding {}: {e:?}", from.display()))?;
				fs::write(&to, protobuf_descriptor::convert(&set, &root)?)?;
				info!("wrote {}", to.display());
			}
			Opts::Protobuf(Protobuf::Encode { schema, ty, value }) => {
				let bytes = pds2_cli::encode(
					pds2_cli::Schema::File(&schema),
					ty.as_deref(),
					&fs::read_to_string(&value)?,
					&pds2::registry(),
				)
				.with_context(|| format!("encoding {}", value.display()))?;
				io::stdout().write_all(&bytes)?;
			}
			Opts::Protobuf(Protobuf::Decode { schema, ty, value }) => {
				let text = pds2_cli::decode(
					pds2_cli::Schema::File(&schema),
					&ty,
					&fs::read(&value)?,
					&pds2::registry(),
				)
				.with_context(|| format!("decoding {}", value.display()))?;
				print!("{text}");
			}
		}
		Ok(())
	})
}
