use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use anyhow::{Context as _, Result, ensure};
use genco::prelude::*;
use heck::ToUpperCamelCase;

use super::GeneratorOutput;
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::lang::Lean;
use crate::mir::{self, Expr, TypeKind, TypeMap};
use crate::specializer::expr::Elaborator;
use crate::specializer::model::{ModelCx, Tokens, text};
use crate::specializer::{LeanModel, Names, NativeCx, Registry, Scalar, repr_name};

const RESERVED: &[&str] = &[
	"Option", "Bool", "Nat", "Int", "Unit", "Prop", "Type", "True", "False",
];

struct LeanNames<'a>(&'a BTreeMap<TypeId, String>);

impl Names<Lean> for LeanNames<'_> {
	fn ty(&self, id: TypeId) -> Tokens {
		text(self.0[&id].clone())
	}
	fn serialize(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn deserialize(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn size_of(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn sized_in_context(&self, _id: TypeId) -> bool {
		false
	}
	fn boxed(&self, _owner: TypeId, _slot: &Ident) -> bool {
		false
	}
	fn slot_ty(&self, _owner: TypeId, _slot: &Ident, target: TypeId) -> Tokens {
		self.ty(target)
	}
	fn slot_new(&self, _owner: TypeId, _slot: &Ident, value: Tokens) -> Tokens {
		value
	}
	fn scalar(&self, _id: TypeId) -> Option<Scalar> {
		None
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		text(format!("{}.{name}", self.0[&id]))
	}
	fn runtime(&self, _item: &str) -> Tokens {
		Tokens::new()
	}
}

fn declare(
	types: &TypeMap,
	reg: &Registry,
	elab: &Elaborator,
	names: &LeanNames,
	codecs: &BTreeSet<Ident>,
	id: TypeId,
	out: &mut Tokens,
) -> Result<()> {
	let def = &types[id];
	let name = names.ty(id);
	let native = match &def.kind {
		TypeKind::Alias(t) => {
			quote_in!(*out => abbrev $name := $(names.ty(t.target))$['\n']);
			return Ok(());
		}
		TypeKind::Native(n) if n.is_void => return Ok(()),
		TypeKind::Native(n) => n,
	};
	let Some(codegen) = reg.codegen_as::<LeanModel>(native) else {
		match native.scalar.as_ref().and_then(|s| Scalar::parse(s.as_str())) {
			Some(Scalar::Bool) => quote_in!(*out => abbrev $name := Bool$['\n']),
			Some(Scalar::U8) => quote_in!(*out => abbrev $name := Fin 256$['\n']),
			Some(Scalar::U16) => quote_in!(*out => abbrev $name := Fin 65536$['\n']),
			Some(Scalar::U32) => quote_in!(*out => abbrev $name := Fin 4294967296$['\n']),
			Some(Scalar::U64) => {
				quote_in!(*out => abbrev $name := Fin 18446744073709551616$['\n'])
			}
			Some(Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64) => {
				quote_in!(*out => abbrev $name := Int$['\n'])
			}
			_ => quote_in!(*out => opaque $name : Type$['\n']),
		}
		return Ok(());
	};
	let cx = ModelCx {
		types,
		reg,
		elab,
		names,
		free: false,
	};
	let lower = |e: &Expr, _: bool| cx.expr(id, Some("v"), e);
	let match_branch = |_: Tokens, pattern: &mir::Pattern, body: Tokens| -> Result<Tokens> {
		Ok(quote!(| $(cx.pattern(pattern, true)?) => $body))
	};
	let match_test = |_: Tokens, pattern: &mir::Pattern| cx.pattern(pattern, false);
	let (_, variant) = native
		.specializer
		.as_ref()
		.expect("a native with a codegen has a specializer");
	let ctx = NativeCx {
		id,
		variant,
		native,
		params: &def.params,
		names,
		types,
		elab,
		lower: &lower,
		match_branch: &match_branch,
		match_test: &match_test,
	};
	out.append(codegen.declare(&ctx)?);
	out.line();
	for (codec, functions) in reg.functions_as::<LeanModel>(native) {
		if codecs.iter().any(|c| c.as_str() == *codec) {
			out.append(functions.functions(&ctx)?);
		}
	}
	Ok(())
}

fn dependencies(types: &TypeMap, reg: &Registry, id: TypeId) -> Vec<TypeId> {
	let def = &types[id];
	let mut out: Vec<TypeId> = def.params.iter().map(|(_, t)| *t).collect();
	match &def.kind {
		TypeKind::Alias(t) => out.push(t.target),
		TypeKind::Native(n) => {
			out.extend(
				n.fields
					.iter()
					.map(|(_, t)| t.target)
					.filter(|t| !reg.is_never(types, *t)),
			);
			out.extend(n.specialization.iter().map(|(_, t)| t.target));
			for (_, e) in &n.ref_args {
				out.extend(e.ty());
			}
			for item in &n.body {
				for (_, e) in &item.args {
					e.walk(&mut |e| {
						if let Expr::Construct(t, _) = e {
							out.push(*t);
						}
					});
				}
			}
		}
	}
	out
}

fn order(
	types: &TypeMap,
	reg: &Registry,
	id: TypeId,
	done: &mut Vec<TypeId>,
	open: &mut Vec<TypeId>,
) -> Result<()> {
	if done.contains(&id) {
		return Ok(());
	}
	ensure!(
		!open.contains(&id),
		"{} is recursive, which is not modelled",
		types[id].name.readable_name()
	);
	open.push(id);
	for dependency in dependencies(types, reg, id) {
		order(types, reg, dependency, done, open)?;
	}
	open.pop();
	done.push(id);
	Ok(())
}

pub fn generate(types: &TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	let name = repr_name::<LeanModel>();
	let repr = Ident::new(&name);
	let mut codecs = BTreeSet::new();
	let mut roots = Vec::new();
	for (id, def) in &types.0 {
		if let Some(listed) = def.reprs.get(&repr) {
			roots.push(*id);
			codecs.extend(listed.iter().cloned());
		}
	}
	ensure!(
		!roots.is_empty(),
		"no type is a root of `repr({name})`, name them in an output block"
	);
	let mut ordered = Vec::new();
	for root in roots {
		order(types, reg, root, &mut ordered, &mut Vec::new())?;
	}
	let mut names = BTreeMap::new();
	let mut taken = BTreeSet::new();
	for id in &ordered {
		let readable = types[*id].name.readable_name();
		let name = readable
			.split(|c: char| !c.is_alphanumeric())
			.filter(|part| !part.is_empty())
			.map(|part| part.to_upper_camel_case())
			.collect::<String>();
		ensure!(
			!RESERVED.contains(&name.as_str()),
			"{readable} is named like a Lean type, name it differently"
		);
		ensure!(
			taken.insert(name.clone()),
			"{readable} and another type are both {name} in the model"
		);
		names.insert(*id, name);
	}
	let names = LeanNames(&names);
	let elab = Elaborator::new(types, reg);
	let mut body = Tokens::new();
	for id in &ordered {
		declare(types, reg, &elab, &names, &codecs, *id, &mut body)
			.with_context(|| format!("modelling {}", types[*id].name.readable_name()))?;
	}
	let file: Tokens = quote! {
		set_option linter.unusedVariables false
		$['\n']
		namespace Pds
		$['\n']
		$body
		$['\n']
		end Pds
	};
	let fmt = genco::fmt::Config::from_lang::<Lean>()
		.with_indentation(genco::fmt::Indentation::Space(2));
	let mut writer = genco::fmt::FmtWriter::new(String::new());
	file.format_file(&mut writer.as_formatter(&fmt), &Default::default())?;
	let out = writer.into_inner();
	ensure!(
		out.contains("\ntheorem "),
		"the roots of `repr({name})` hold no virtual field that feeds a tag, so nothing would be proved"
	);
	let dir = types.2.get(&repr).map_or(".", String::as_str);
	output.insert(PathBuf::from(dir).join("Model.lean"), out);
	Ok(())
}
