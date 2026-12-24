use std::{collections::HashMap, path::PathBuf};

use anyhow::Result;
use genco::{Tokens, fmt as gfmt};

use crate::mir;
use crate::specializer::Registry;

pub(crate) mod boxing;
pub mod common;
pub(crate) mod demand;
mod imports;
pub mod layout;
pub mod lean;
pub mod naming;
pub mod recursion;
pub(crate) mod requirements;
pub mod rust;
pub mod split;
pub mod typescript;
mod views;

pub use layout::Layout;

pub type GeneratorOutput = HashMap<PathBuf, String>;

pub fn render<L: Layout>(tokens: &Tokens<L>) -> gfmt::Result<String>
where
	L::Config: Default,
{
	let fmt = gfmt::Config::from_lang::<L>().with_indentation(gfmt::Indentation::Tab);
	let config = L::Config::default();
	let mut file = gfmt::FmtWriter::new(String::new());
	tokens.format_file(&mut file.as_formatter(&fmt), &config)?;
	let file = file.into_inner();
	let mut body = gfmt::FmtWriter::new(String::new());
	tokens.format(&mut body.as_formatter(&fmt), &config, &L::Format::default())?;
	let body = body.into_inner();
	let head = file
		.strip_suffix('\n')
		.and_then(|f| f.strip_suffix(body.as_str()));
	Ok(match head {
		Some(head) if !head.is_empty() => format!("{}{body}\n", L::imports(head)),
		_ => file,
	})
}

pub type Generator =
	fn(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()>;

#[derive(Debug, Clone, Copy)]
pub enum GeneratorTypes {
	Rust,
	Typescript,
}

impl GeneratorTypes {
	pub fn generator(&self) -> Generator {
		match self {
			GeneratorTypes::Rust => rust::generator,
			GeneratorTypes::Typescript => typescript::generator,
		}
	}
}
