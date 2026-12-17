use core::fmt::Write as _;

use genco::fmt;

pub type Tokens = genco::Tokens<Lean>;

genco::impl_lang! {
	pub Lean {
		type Config = Config;
		type Format = Format;
		type Item = Name;

		fn write_quoted(out: &mut fmt::Formatter<'_>, input: &str) -> fmt::Result {
			for c in input.chars() {
				match c {
					'"' => out.write_str("\\\"")?,
					'\\' => out.write_str("\\\\")?,
					'\n' => out.write_str("\\n")?,
					c => out.write_char(c)?,
				}
			}
			Ok(())
		}
	}

	Name(Name) {
		fn format(&self, out: &mut fmt::Formatter<'_>, _: &Config, _: &Format) -> fmt::Result {
			out.write_str(&self.0)
		}
	}
}

#[derive(Debug, Default)]
pub struct Format {}

#[derive(Debug, Default)]
pub struct Config {}

#[derive(Debug, Clone, Hash, PartialOrd, Ord, PartialEq, Eq)]
pub struct Name(pub String);
