use std::path::{Path, PathBuf};
use std::{env, fs};

use anyhow::{Context as _, anyhow};
use pds2_core::generator::{GeneratorOutput, rust};
use pds2_core::module::{FsLoader, SourceLoader, parse_program};
use pds2_core::{definition, mir};

pub use anyhow::Result;
pub use pds2_core::specializer::Registry;

struct Tracked {
	dir: PathBuf,
	files: FsLoader,
}

impl Tracked {
	fn track(&self, path: &str) {
		println!("cargo::rerun-if-changed={}", self.dir.join(path).display());
	}
}

impl SourceLoader for Tracked {
	fn load(&self, path: &str) -> Result<String> {
		self.track(path);
		self.files.load(path)
	}
	fn load_bytes(&self, path: &str) -> Result<Vec<u8>> {
		self.track(path);
		self.files.load_bytes(path)
	}
}

/// Compiles `schema` to `$OUT_DIR/<file stem of the schema>/mod.rs`
pub fn compile(schema: impl AsRef<Path>, reg: &Registry) -> Result<()> {
	let schema = schema.as_ref();
	let stem = schema
		.file_stem()
		.ok_or_else(|| anyhow!("{} is not a file name", schema.display()))?;
	let out_dir = env::var_os("OUT_DIR").context("OUT_DIR is set for build scripts only")?;
	let to = Path::new(&out_dir).join(stem);

	let (files, root) = FsLoader::for_file(schema)?;
	let loader = Tracked {
		dir: schema.parent().unwrap_or(Path::new("")).to_path_buf(),
		files,
	};
	let program = parse_program(&root, None, &loader, reg)?;
	let types = mir::from_hir(&program.ns, reg)?;
	definition::check(&types, &program.definitions, reg)?;
	let mut output = GeneratorOutput::new();
	rust::generate(&types, &mut output, reg, None, &program.definitions)?;

	for (path, text) in output {
		let file = to.join(path);
		if let Some(dir) = file.parent() {
			fs::create_dir_all(dir).with_context(|| dir.display().to_string())?;
		}
		fs::write(&file, text).with_context(|| file.display().to_string())?;
	}
	Ok(())
}
