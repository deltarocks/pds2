// Fork of genco 0.20.1 `lang::js` with type-only imports, pending upstream:
// https://github.com/udoprog/genco/blob/0.20.1/src/lang/js.rs
use core::fmt::Write as _;
use std::collections::BTreeMap;

use genco::fmt;
use genco::quote_in;
use genco::tokens::{ItemStr, quoted};
use relative_path::{RelativePath, RelativePathBuf};

pub type Tokens = genco::Tokens<JavaScript>;

impl genco::lang::LangSupportsEval for JavaScript {}

genco::impl_lang! {
	pub JavaScript {
		type Config = Config;
		type Format = Format;
		type Item = Import;

		fn open_quote(
			out: &mut fmt::Formatter<'_>,
			_config: &Self::Config,
			_format: &Self::Format,
			has_eval: bool,
		) -> fmt::Result {
			if has_eval {
				out.write_char('`')?;
			} else {
				out.write_char('"')?;
			}

			Ok(())
		}

		fn close_quote(
			out: &mut fmt::Formatter<'_>,
			_config: &Self::Config,
			_format: &Self::Format,
			has_eval: bool,
		) -> fmt::Result {
			if has_eval {
				out.write_char('`')?;
			} else {
				out.write_char('"')?;
			}

			Ok(())
		}

		fn start_string_eval(
			out: &mut fmt::Formatter<'_>,
			_config: &Self::Config,
			_format: &Self::Format,
		) -> fmt::Result {
			out.write_str("${")?;
			Ok(())
		}

		fn end_string_eval(
			out: &mut fmt::Formatter<'_>,
			_config: &Self::Config,
			_format: &Self::Format,
		) -> fmt::Result {
			out.write_char('}')?;
			Ok(())
		}

		fn write_quoted(out: &mut fmt::Formatter<'_>, input: &str) -> fmt::Result {
			for c in input.chars() {
				match c {
					'\u{0008}' => out.write_str("\\b")?,
					'\u{0012}' => out.write_str("\\f")?,
					'\n' => out.write_str("\\n")?,
					'\r' => out.write_str("\\r")?,
					'\t' => out.write_str("\\t")?,
					'\u{0011}' => out.write_str("\\v")?,
					'\0' => out.write_str("\\0")?,
					'"' => out.write_str("\\\"")?,
					'\\' => out.write_str("\\\\")?,
					c if !c.is_control() => out.write_char(c)?,
					c if (c as u32) < 0x100 => {
						write!(out, "\\x{:02x}", c as u32)?;
					}
					c => {
						write!(out, "\\u{{{:x}}}", c as u32)?;
					}
				};
			}

			Ok(())
		}

		fn format_file(
			tokens: &Tokens,
			out: &mut fmt::Formatter<'_>,
			config: &Self::Config,
		) -> fmt::Result {
			let mut imports = Tokens::new();
			Self::imports(&mut imports, tokens, config);
			let format = Format::default();
			imports.format(out, config, &format)?;
			tokens.format(out, config, &format)?;
			Ok(())
		}
	}

	Import(Import) {
		fn format(&self, out: &mut fmt::Formatter<'_>, _: &Config, _: &Format) -> fmt::Result {
			let name = match self.kind {
				ImportKind::Named => self.alias.as_ref().unwrap_or(&self.name),
				_ => &self.name,
			};

			out.write_str(name)
		}
	}
}

#[derive(Debug, Default)]
pub struct Format {}

#[derive(Debug, Default)]
pub struct Config {
	module_path: Option<RelativePathBuf>,
}

impl Config {
	pub fn with_module_path<M>(self, module_path: M) -> Self
	where
		M: Into<RelativePathBuf>,
	{
		Self {
			module_path: Some(module_path.into()),
		}
	}
}

#[derive(Debug, Clone, Copy, Hash, PartialOrd, Ord, PartialEq, Eq)]
enum ImportKind {
	Named,
	Default,
	Wildcard,
}

#[derive(Debug, Clone, Hash, PartialOrd, Ord, PartialEq, Eq)]
pub struct Import {
	kind: ImportKind,
	module: Module,
	name: ItemStr,
	alias: Option<ItemStr>,
	type_only: bool,
}

impl Import {
	pub fn with_alias<N>(self, alias: N) -> Self
	where
		N: Into<ItemStr>,
	{
		Self {
			kind: ImportKind::Named,
			alias: Some(alias.into()),
			..self
		}
	}

	pub fn into_default(self) -> Self {
		Self {
			kind: ImportKind::Default,
			alias: None,
			..self
		}
	}

	pub fn into_wildcard(self) -> Self {
		Self {
			kind: ImportKind::Wildcard,
			alias: None,
			..self
		}
	}

	pub fn into_type(self) -> Self {
		Self {
			type_only: true,
			..self
		}
	}
}

#[derive(Debug, Clone, Hash, PartialOrd, Ord, PartialEq, Eq)]
pub enum Module {
	Path(RelativePathBuf),
	Global(ItemStr),
}

impl<'a> From<&'a str> for Module {
	fn from(value: &'a str) -> Self {
		Self::Global(value.into())
	}
}

impl From<String> for Module {
	fn from(value: String) -> Self {
		Self::Global(value.into())
	}
}

impl From<ItemStr> for Module {
	fn from(value: ItemStr) -> Self {
		Self::Global(value)
	}
}

impl JavaScript {
	fn imports(out: &mut Tokens, tokens: &Tokens, config: &Config) {
		let mut modules = BTreeMap::<&Module, ResolvedModule<'_>>::new();
		let mut wildcards = BTreeMap::<(&Module, &ItemStr), bool>::new();

		for import in tokens.iter_lang() {
			match import.kind {
				ImportKind::Named => {
					let module = modules.entry(&import.module).or_default();
					let element = match &import.alias {
						None => ImportedElement::Plain(&import.name),
						Some(alias) => ImportedElement::Aliased(&import.name, alias),
					};
					*module.set.entry(element).or_insert(import.type_only) &= import.type_only;
				}
				ImportKind::Default => {
					let module = modules.entry(&import.module).or_default();
					let type_only = match module.default_import {
						Some((name, type_only)) if name == &import.name => {
							type_only && import.type_only
						}
						_ => import.type_only,
					};
					module.default_import = Some((&import.name, type_only));
				}
				ImportKind::Wildcard => {
					*wildcards
						.entry((&import.module, &import.name))
						.or_insert(import.type_only) &= import.type_only;
				}
			}
		}

		if modules.is_empty() && wildcards.is_empty() {
			return;
		}

		let module_path = config.module_path.as_deref();

		for ((module, name), type_only) in wildcards {
			out.push();
			quote_in! { *out =>
				import $(if type_only => type) * as $name from $(ref t => render_from(t, module_path, module));
			}
		}

		for (module, resolved) in modules {
			let mut default = resolved.default_import;

			if let Some((name, true)) = default
				&& !resolved.set.is_empty()
			{
				out.push();
				quote_in! { *out =>
					import type $name from $(ref t => render_from(t, module_path, module));
				}
				default = None;
			}

			let type_only = default.is_none_or(|(_, t)| t) && resolved.set.values().all(|t| *t);

			out.push();
			quote_in! { *out =>
				import $(if type_only => type) $(ref tokens => {
					if let Some((default, _)) = default {
						tokens.append(ItemStr::from(default));

						if !resolved.set.is_empty() {
							tokens.append(",");
							tokens.space();
						}
					}

					if !resolved.set.is_empty() {
						tokens.append("{");

						let mut it = resolved.set.iter().peekable();

						while let Some((el, el_type_only)) = it.next() {
							if *el_type_only && !type_only {
								tokens.append("type");
								tokens.space();
							}

							match *el {
								ImportedElement::Plain(name) => {
									tokens.append(name);
								},
								ImportedElement::Aliased(name, alias) => {
									quote_in!(*tokens => $name as $alias);
								}
							}

							if it.peek().is_some() {
								tokens.append(",");
								tokens.space();
							}
						}

						tokens.append("}");
					}
				}) from $(ref t => render_from(t, module_path, module));
			};
		}

		out.line();

		#[derive(Default)]
		struct ResolvedModule<'a> {
			default_import: Option<(&'a ItemStr, bool)>,
			set: BTreeMap<ImportedElement<'a>, bool>,
		}

		#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
		enum ImportedElement<'a> {
			Plain(&'a ItemStr),
			Aliased(&'a ItemStr, &'a ItemStr),
		}

		fn render_from(t: &mut Tokens, module_path: Option<&RelativePath>, module: &Module) {
			quote_in! { *t =>
				$(match (module_path, module) {
					(_, Module::Global(from)) => $(quoted(from)),
					(None, Module::Path(path)) => $(quoted(path.as_str())),
					(Some(module_path), Module::Path(path)) => $(quoted(module_path.relative(path).as_str())),
				})
			}
		}
	}
}

pub fn import<M, N>(module: M, name: N) -> Import
where
	M: Into<Module>,
	N: Into<ItemStr>,
{
	Import {
		kind: ImportKind::Named,
		module: module.into(),
		name: name.into(),
		alias: None,
		type_only: false,
	}
}

#[cfg(test)]
mod tests {
	use genco::quote;

	use super::{Config, Module, Tokens, import};

	fn file(toks: Tokens) -> Vec<String> {
		toks.to_file_vec().unwrap()
	}

	#[test]
	fn upstream_named_default_wildcard() {
		let default_vec = import("collections", "defaultVec").into_default();
		let all = import("collections", "all").into_wildcard();
		let vec = import("collections", "vec");
		let vec_as_list = import("collections", "vec").with_alias("list");
		assert_eq!(
			file(quote!($default_vec $all $vec $vec_as_list)),
			vec![
				"import * as all from \"collections\";",
				"import defaultVec, {vec, vec as list} from \"collections\";",
				"",
				"defaultVec all vec list",
			]
		);
	}

	#[test]
	fn upstream_module_path() {
		let foo1 = import(Module::Path("foo/bar.js".into()), "Foo1");
		let foo2 = import(Module::Path("foo/bar.js".into()), "Foo2");
		let react = import("react", "React").into_default();
		let toks: Tokens = quote!($foo1 $foo2 $react);
		let mut w = genco::fmt::VecWriter::new();
		let config = Config::default().with_module_path("foo/baz.js");
		let fmt = genco::fmt::Config::from_lang::<super::JavaScript>();
		toks.format_file(&mut w.as_formatter(&fmt), &config)
			.unwrap();
		assert_eq!(
			w.into_vec(),
			vec![
				"import {Foo1, Foo2} from \"../bar.js\";",
				"import React from \"react\";",
				"",
				"Foo1 Foo2 React",
			]
		);
	}

	#[test]
	fn named_all_types() {
		let a = import("m", "A").into_type();
		let b = import("m", "B").into_type();
		assert_eq!(
			file(quote!($a $b)),
			vec!["import type {A, B} from \"m\";", "", "A B"]
		);
	}

	#[test]
	fn named_mixed() {
		let a = import("m", "A").into_type();
		let b = import("m", "b");
		let c = import("m", "C").with_alias("D").into_type();
		assert_eq!(
			file(quote!($a $b $c)),
			vec!["import {type A, b, type C as D} from \"m\";", "", "A b D"]
		);
	}

	#[test]
	fn value_use_wins() {
		let ty = import("m", "A").into_type();
		let value = import("m", "A");
		assert_eq!(
			file(quote!($ty $value)),
			vec!["import {A} from \"m\";", "", "A A"]
		);
	}

	#[test]
	fn wildcard_type() {
		let ty = import("m", "ns").into_wildcard().into_type();
		assert_eq!(
			file(quote!($ty)),
			vec!["import type * as ns from \"m\";", "", "ns"]
		);
	}

	#[test]
	fn wildcard_value_use_wins() {
		let ty = import("m", "ns").into_wildcard().into_type();
		let value = import("m", "ns").into_wildcard();
		assert_eq!(
			file(quote!($ty $value)),
			vec!["import * as ns from \"m\";", "", "ns ns"]
		);
	}

	#[test]
	fn default_type() {
		let d = import("m", "D").into_default().into_type();
		assert_eq!(file(quote!($d)), vec!["import type D from \"m\";", "", "D"]);
	}

	#[test]
	fn default_type_with_named_splits() {
		let d = import("m", "D").into_default().into_type();
		let a = import("m", "a");
		let b = import("m", "B").into_type();
		assert_eq!(
			file(quote!($d $a $b)),
			vec![
				"import type D from \"m\";",
				"import {type B, a} from \"m\";",
				"",
				"D a B",
			]
		);
	}

	#[test]
	fn default_value_with_named_types() {
		let d = import("m", "D").into_default();
		let a = import("m", "A").into_type();
		assert_eq!(
			file(quote!($d $a)),
			vec!["import D, {type A} from \"m\";", "", "D A"]
		);
	}
}
