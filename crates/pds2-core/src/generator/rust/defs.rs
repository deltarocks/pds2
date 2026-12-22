use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail};
use genco::prelude::*;
use heck::ToSnakeCase as _;
use rust::Tokens;

use super::Dir;
use super::expr::lower;
use super::meta::{Loc, RustMeta, RustNames};
use crate::ast::Ident;
use crate::generator::{layout, naming};
use crate::hir::TypeId;
use crate::mir::{self, Expr, TypeMap, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{CheckCx, Registry};

pub struct DefinitionRustCtx<'a> {
	meta: RustMeta<'a>,
	by_path: BTreeMap<crate::ast::Path, TypeId>,
	definitions: &'a [crate::definition::DefinitionUse],
}

impl<'a> DefinitionRustCtx<'a> {
	fn new(meta: RustMeta<'a>, definitions: &'a [crate::definition::DefinitionUse]) -> Self {
		let by_path = meta
			.types
			.0
			.iter()
			.map(|(id, def)| (def.name.clone(), *id))
			.collect();
		Self {
			meta,
			by_path,
			definitions,
		}
	}
	pub fn definitions(&self, name: &str) -> Vec<&'a crate::definition::DefinitionUse> {
		self.definitions
			.iter()
			.filter(|u| u.definition.as_str() == name)
			.collect()
	}
	pub fn all_definitions(&self) -> &'a [crate::definition::DefinitionUse] {
		self.definitions
	}
	pub fn types(&self) -> &'a TypeMap {
		self.meta.types
	}
	pub fn reg(&self) -> &'a Registry {
		self.meta.reg
	}
	pub fn type_id(&self, path: &crate::ast::Path) -> Result<TypeId> {
		self.by_path
			.get(path)
			.copied()
			.ok_or_else(|| anyhow!("no generated type {path:?}"))
	}
	pub fn names_in(&self, namespace: &[Ident]) -> Result<RustNames<'a>> {
		let (krate, path) = self.namespace_dir(namespace)?;
		Ok(RustNames(self.meta.at(Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		})))
	}
	pub fn item_in(&self, from_ns: &[Ident], to_ns: &[Ident], item: &str) -> Result<Tokens> {
		let (from_krate, from_path) = self.namespace_dir(from_ns)?;
		let (to_krate, to_path) = self.namespace_dir(to_ns)?;
		let from = self.meta.at(Loc {
			krate: from_krate,
			path: from_path.iter().map(|m| m.ident.clone()).collect(),
		});
		let to = Loc {
			krate: to_krate,
			path: to_path.iter().map(|m| m.ident.clone()).collect(),
		};
		Ok(from.path_to(&to, item))
	}
	fn namespace_dir(&self, namespace: &[Ident]) -> Result<Dir> {
		if namespace.is_empty() {
			let root = self.meta.layout.as_ref().map(|_| crate::generator::split::ROOT);
			return Ok((root, vec![]));
		}
		if let (Some(layout), [only]) = (&self.meta.layout, namespace)
			&& let Some(k) = layout
				.crates
				.iter()
				.position(|c| c.module.is_some() && c.namespace.as_deref() == Some(only.as_str()))
		{
			return Ok((Some(k), vec![]));
		}
		let id = self
			.meta
			.types
			.0
			.iter()
			.find(|(_, def)| def.name.path.starts_with(namespace))
			.or_else(|| {
				self.meta
					.types
					.0
					.iter()
					.find(|(_, def)| def.name.segments() == namespace)
			})
			.map(|(id, _)| *id)
			.ok_or_else(|| {
				let path: Vec<&str> = namespace.iter().map(Ident::as_str).collect();
				anyhow!("namespace {:?} has no generated module", path.join("::"))
			})?;
		let (krate, located) = self.meta.located(id);
		let dropped = self.meta.modules.path(id).len() - located.len();
		Ok((krate, located[..namespace.len() - dropped].to_vec()))
	}
}

pub(super) type ExtraFiles = Vec<(Dir, crate::definition::ExtraFile, Tokens)>;

pub(super) fn definition_extras(
	meta: &RustMeta,
	reg: &Registry,
	definitions: &[crate::definition::DefinitionUse],
) -> Result<(BTreeMap<Dir, Vec<Tokens>>, ExtraFiles)> {
	let mut out: BTreeMap<Dir, Vec<Tokens>> = BTreeMap::new();
	let mut files = Vec::new();
	if definitions.is_empty() {
		return Ok((out, files));
	}
	let ctx = DefinitionRustCtx::new(meta.clone(), definitions);
	for (name, uses) in crate::definition::group(definitions) {
		let definition = reg
			.definition(name)
			.ok_or_else(|| anyhow!("definition {name:?} is not registered"))?;
		let extras = definition
			.generate_rust(&uses, &ctx)
			.with_context(|| format!("generating `{name}` definitions"))?;
		for extra in extras {
			let dir = ctx.namespace_dir(&extra.namespace)?;
			match extra.file {
				Some(file) => files.push((dir, file, extra.tokens)),
				None => out.entry(dir).or_default().push(extra.tokens),
			}
		}
	}
	Ok((out, files))
}

fn test_value(meta: &RustMeta, e: &Expr) -> Result<Tokens> {
	Ok(match e {
		Expr::Const(Value::Bytes(b)) => {
			let bytes: Vec<String> = b.iter().map(|b| format!("{b:#04x}")).collect();
			quote!(Vec::<u8>::from([$(bytes.join(", "))]))
		}
		Expr::Const(Value::String(s)) => quote!(String::from($(quoted(s.as_str())))),
		Expr::Const(Value::Bool(b)) => quote!($(b.to_string())),
		Expr::Const(v) => bail!("{v:?} has no type, cast one side of the check"),
		e => lower(meta, e, false)?,
	})
}

pub(crate) fn test_module(
	ctx: &DefinitionRustCtx,
	tests: &[mir::test::Test],
) -> Result<Option<crate::definition::ExtraModule>> {
	if tests.is_empty() || ctx.meta.layout.is_some() {
		return Ok(None);
	}
	let (input, reg) = (ctx.meta.types, ctx.meta.reg);
	let meta = ctx.meta.at(Loc {
		krate: None,
		path: vec!["tests".to_owned()],
	});
	let elab = Elaborator::new(input, reg);
	let lower_value = |e: &Expr| lower(&meta, e, false);
	let requirement = |id: TypeId, codec: Option<&str>, direction| {
		meta.requirements_in(id, codec).first_text(direction)
	};
	let mut fns = Vec::new();
	let mut names = BTreeSet::new();
	for test in tests {
		let base = test
			.path
			.iter()
			.map(|s| naming::escape(&s.as_str().to_snake_case()))
			.collect::<Vec<_>>()
			.join("_");
		let mut name = base.clone();
		let mut n = 2;
		while !names.insert(name.clone()) {
			name = format!("{base}_{n}");
			n += 1;
		}
		let mut body: Vec<Tokens> = Vec::new();
		let mut seen = BTreeSet::new();
		for outcome in mir::test::evaluate(input, reg, test)? {
			let label = outcome.label.as_str();
			let cx = CheckCx {
				requirement: &requirement,
				repr: &meta.repr(),
				elab: &elab,
				names: &meta,
				lower: &lower_value,
				label,
			};
			for call in &outcome.calls {
				if !seen.insert(format!("{:?} {:?} {:?}", call.callee, call.args, call.ty)) {
					continue;
				}
				let Some(function) = reg.function(
					call.callee.library.as_ref().map(Ident::as_str),
					call.callee.name.as_str(),
				) else {
					continue;
				};
				let Some(check) = function
					.rust_check(&cx, call)
					.with_context(|| format!("test({}) {label}: {}", test.name(), call.callee))?
				else {
					continue;
				};
				body.push(check);
			}
			if let mir::test::Verdict::Equal { actual, expected } = &outcome.verdict {
				let actual = test_value(&meta, actual)?;
				let expected = test_value(&meta, expected)?;
				body.push(quote!(assert_eq!($actual, $expected, $(quoted(label)));));
			}
		}
		fns.push(quote! {
			#[test]
			fn $name() {
				$(for b in body join ($['\r']) => $b)
			}
		});
	}
	Ok(Some(crate::definition::ExtraModule {
		namespace: vec![],
		tokens: layout::paragraphs(fns),
		file: Some(crate::definition::ExtraFile {
			name: "tests".to_owned(),
			declaration: quote!(
				#[cfg(test)]
				mod tests;
			),
		}),
	}))
}
