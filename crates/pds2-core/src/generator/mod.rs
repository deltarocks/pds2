use anyhow::Result;
use std::{collections::HashMap, path::PathBuf};

use crate::mir;
use crate::specializer::Registry;

mod boxing;
pub mod common;
pub mod naming;
pub mod recursion;
pub mod rust;
pub mod split;
pub mod typescript;
mod views;

pub type GeneratorOutput = HashMap<PathBuf, String>;

pub fn render<L: genco::lang::Lang>(tokens: &genco::Tokens<L>) -> genco::fmt::Result<String>
where
	L::Config: Default,
{
	let mut w = genco::fmt::FmtWriter::new(String::new());
	let fmt = genco::fmt::Config::from_lang::<L>().with_indentation(genco::fmt::Indentation::Tab);
	tokens.format_file(&mut w.as_formatter(&fmt), &L::Config::default())?;
	Ok(w.into_inner())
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
