use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail, ensure};
use genco::prelude::*;
use heck::ToLowerCamelCase;

use super::expr::LeanEnv;
use crate::codec::{
	CodecError, CodecIr, IrConst, IrExpr, IrPattern, IrType, IrVisitor, Op, Stmt, VarId, walk_error,
	walk_op, walk_pattern, walk_stmt,
};
use crate::hir::TypeId;
use crate::mir::{TypeKind, TypeMap};
use crate::specializer::model::{Tokens, ident};

/// Runtime errors which `prelude.lean` fails with itself.
const PRELUDE: &[&str] = &[
	"NotEnoughData",
	"InvalidUtf8",
	"IntegerOverflow",
	"NoArmMatched",
];

/// The errors which codecs fail with, every one a constructor of `Codec.Error`.
#[derive(Default)]
pub struct LeanErrors {
	runtime: BTreeMap<&'static str, Vec<(&'static str, IrType)>>,
	thrown: BTreeSet<TypeId>,
	constructors: BTreeMap<TypeId, String>,
}

struct Collector<'e> {
	errors: &'e mut LeanErrors,
	vars: BTreeMap<VarId, IrType>,
	failed: Result<()>,
}

impl Collector<'_> {
	fn field_type(&self, e: &IrExpr) -> Result<IrType> {
		Ok(match e {
			IrExpr::Var(v) => (self.vars.get(v).cloned())
				.ok_or_else(|| anyhow!("unbound IR variable {v:?} in a field of an error"))?,
			IrExpr::Construct { ty, .. }
			| IrExpr::Number { ty, .. }
			| IrExpr::BoolVal { ty, .. }
			| IrExpr::Coerce { ty, .. } => IrType::Pds(*ty),
			IrExpr::AsInt(_) | IrExpr::IntBin { .. } | IrExpr::Len(_) | IrExpr::Const(IrConst::Int(_)) => {
				IrType::INT
			}
			IrExpr::Const(IrConst::String(_)) => IrType::String,
			other => bail!("a runtime error with a field of {other:?} is not modelled"),
		})
	}

	fn runtime(&mut self, name: &'static str, fields: &[(&'static str, IrExpr)]) -> Result<()> {
		let fields = (fields.iter())
			.map(|(n, e)| Ok((*n, self.field_type(e)?)))
			.collect::<Result<Vec<_>>>()?;
		if let Some(known) = self.errors.runtime.get(name) {
			ensure!(
				known.len() == fields.len(),
				"{name} is failed with both {} and {} fields",
				known.len(),
				fields.len()
			);
			return Ok(());
		}
		self.errors.runtime.insert(name, fields);
		Ok(())
	}
}

impl IrVisitor for Collector<'_> {
	fn visit_stmt(&mut self, stmt: &Stmt) {
		if let Stmt::Let { var, ty, .. } | Stmt::LetMut { var, ty, .. } = stmt {
			self.vars.insert(*var, ty.clone());
		}
		walk_stmt(self, stmt);
	}
	fn visit_pattern(&mut self, pat: &IrPattern) {
		if let IrPattern::Bind(var, ty) = pat {
			self.vars.insert(*var, ty.clone());
		}
		walk_pattern(self, pat);
	}
	fn visit_op(&mut self, op: &Op) {
		if let Op::MapErr { match_runtime, .. } = op {
			self.errors.runtime.entry(match_runtime).or_default();
		}
		walk_op(self, op);
	}
	fn visit_error(&mut self, err: &CodecError) {
		match err {
			CodecError::Runtime { name, fields, .. } => {
				let found = self.runtime(name, fields);
				if self.failed.is_ok() {
					self.failed = found;
				}
			}
			CodecError::Thrown { ty, .. } => {
				self.errors.thrown.insert(*ty);
			}
			CodecError::VirtualFieldMismatch { .. } | CodecError::Message(_) => {}
		}
		walk_error(self, err);
	}
}

/// If an error has nothing to tell but its name.
pub fn is_bare(types: &TypeMap, id: TypeId) -> bool {
	match &types[id].kind {
		TypeKind::Native(n) => n.fields.is_empty(),
		TypeKind::Alias(_) => false,
	}
}

impl LeanErrors {
	pub fn collect<'i>(irs: impl IntoIterator<Item = &'i CodecIr>) -> Result<Self> {
		let mut errors = Self::default();
		for name in PRELUDE {
			errors.runtime.insert(name, Vec::new());
		}
		for ir in irs {
			for blk in [&ir.encode, &ir.decode] {
				let mut collector = Collector {
					errors: &mut errors,
					vars: BTreeMap::new(),
					failed: Ok(()),
				};
				blk.accept(&mut collector);
				collector.failed?;
			}
		}
		Ok(errors)
	}

	/// The types which errors declared in the schema carry.
	pub fn carried(&self, types: &TypeMap) -> Vec<TypeId> {
		(self.thrown.iter().copied())
			.filter(|id| !is_bare(types, *id))
			.collect()
	}

	/// Names the constructors of errors declared in the schema. One which names an error of the
	/// runtime is that error.
	pub fn name_thrown(&mut self, types: &TypeMap, names: &BTreeMap<TypeId, String>) {
		let mut taken: BTreeSet<String> = (self.runtime.keys())
			.map(|n| n.to_lower_camel_case())
			.chain(["virtualFieldMismatch".to_owned(), "other".to_owned()])
			.collect();
		for id in &self.thrown {
			let own = types[*id].name.item.as_str();
			if is_bare(types, *id) && self.runtime.get(own).is_some_and(Vec::is_empty) {
				self.constructors.insert(*id, own.to_lower_camel_case());
				continue;
			}
			let base = match names.get(id) {
				Some(name) => name.to_lower_camel_case(),
				None => types[*id].name.readable_name().to_lower_camel_case(),
			};
			let name = std::iter::once(base.clone())
				.chain(std::iter::once(format!("{base}Thrown")))
				.chain((2..).map(|i| format!("{base}Thrown{i}")))
				.find(|n| !taken.contains(n))
				.expect("a free name");
			taken.insert(name.clone());
			self.constructors.insert(*id, name);
		}
	}

	pub fn declare(&self, env: &LeanEnv) -> Result<Tokens> {
		let mut constructors: Vec<Tokens> = Vec::new();
		for (name, fields) in &self.runtime {
			let fields = (fields.iter())
				.map(|(n, ty)| Ok(quote!(($(ident(n)) : $(env.ir_type(ty)?)))))
				.collect::<Result<Vec<_>>>()?;
			let name = ident(&name.to_lower_camel_case());
			constructors.push(match fields.is_empty() {
				true => quote!(| $name),
				false => quote!(| $name $(for f in fields join ( ) => $f)),
			});
		}
		let runtime: BTreeSet<String> = (self.runtime.keys()).map(|n| n.to_lower_camel_case()).collect();
		for (id, name) in self.constructors.iter().filter(|(_, n)| !runtime.contains(*n)) {
			let name = ident(name);
			constructors.push(match is_bare(env.types, *id) {
				true => quote!(| $name),
				false => quote!(| $name (error : $(env.ty_name(*id)?))),
			});
		}
		Ok(quote! {
			inductive Error where
				$(for c in constructors join($['\r']) => $c)
				| virtualFieldMismatch (field : String)
				| other (msg : String)
				deriving Repr, BEq
		})
	}

	pub fn runtime(name: &str, fields: Vec<Tokens>) -> Tokens {
		let name = ident(&name.to_lower_camel_case());
		match fields.is_empty() {
			true => quote!(Codec.Error.$name),
			false => quote!((Codec.Error.$name $(for f in fields join ( ) => ($f)))),
		}
	}

	/// A function telling an error declared in the schema from others.
	pub fn is(&self, env: &LeanEnv, id: TypeId) -> Result<Tokens> {
		let name = (self.constructors.get(&id))
			.ok_or_else(|| anyhow!("{} is not collected as an error", env.types[id].name.readable_name()))?;
		let name = ident(name);
		let error = match is_bare(env.types, id) {
			true => quote!(.$name),
			false => quote!(.$name _),
		};
		Ok(quote!((fun e => match e with | $error => true | _ => false)))
	}

	pub fn throw(&self, env: &LeanEnv, id: TypeId, value: Option<Tokens>) -> Result<Tokens> {
		let name = (self.constructors.get(&id))
			.ok_or_else(|| anyhow!("{} is not collected as an error", env.types[id].name.readable_name()))?;
		let name = ident(name);
		if is_bare(env.types, id) {
			return Ok(quote!(Codec.Error.$name));
		}
		let value = value.ok_or_else(|| {
			anyhow!("{} is thrown without its fields", env.types[id].name.readable_name())
		})?;
		Ok(quote!((Codec.Error.$name ($value))))
	}
}
