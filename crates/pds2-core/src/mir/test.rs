use std::cell::RefCell;

use anyhow::{Context as _, Result, anyhow, bail, ensure};

use crate::ast::{self, Ident};
use crate::hir::TypeId;
use crate::specializer::eval::const_eq;
use crate::specializer::expr::{Elaborator, Traced, describe, source};
use crate::specializer::{Registry, Wire};

use super::{Callee, Expr, TypeMap};

#[derive(Debug, Clone)]
pub struct Test {
	pub path: Vec<Ident>,
	pub checks: Vec<Check>,
}

#[derive(Debug, Clone)]
pub struct Check {
	pub label: Ident,
	pub kind: CheckKind,
}

#[derive(Debug, Clone)]
pub enum CheckKind {
	Equals(Expr, Expr),
	Roundtrips(Expr),
	Rejects(Expr, Option<String>, Option<Expr>),
}

impl Test {
	pub fn name(&self) -> String {
		self.path
			.iter()
			.map(Ident::as_str)
			.collect::<Vec<_>>()
			.join("::")
	}
}

pub enum Verdict {
	Equal { actual: Expr, expected: Expr },
	Rejected(String),
}

pub struct Outcome {
	pub label: Ident,
	pub verdict: Verdict,
	pub calls: Vec<Traced>,
}

pub fn shown(elab: &Elaborator, e: &Expr) -> String {
	elab.literal(e)
		.and_then(|l| source(&l))
		.map(|v| ast::format_value(&v))
		.unwrap_or_else(|_| describe(e))
}

fn value(elab: &Elaborator, e: &Expr) -> Result<Expr> {
	match e {
		Expr::Const(_) => Ok(e.clone()),
		e => elab.elaborate(e.clone()),
	}
}

fn codec(reg: &Registry, wire: Wire, name: &str) -> Result<Callee> {
	let library = reg
		.wire_library(wire)
		.ok_or_else(|| anyhow!("no specializer library encodes {} values", wire.name()))?;
	Ok(Callee {
		library: Some(Ident::new(library)),
		name: Ident::new(name),
	})
}

fn outcome(types: &TypeMap, reg: &Registry, check: &Check) -> Result<Outcome> {
	let trace = RefCell::new(Vec::new());
	let elab = Elaborator {
		trace: Some(&trace),
		..Elaborator::new(types, reg)
	};
	if let CheckKind::Rejects(e, message, thrown) = &check.kind {
		let error = match value(&elab, e) {
			Ok(v) => bail!("{} is accepted", shown(&elab, &v)),
			Err(error) => format!("{error:#}"),
		};
		let calls = trace.into_inner();
		let plain = Elaborator::new(types, reg);
		let own = |c: &Traced| c.result.is_err() && c.args.iter().all(|a| value(&plain, a).is_ok());
		ensure!(
			calls.iter().any(own),
			"fails before any serialized or deserialized: {error}"
		);
		if let Some(message) = message {
			ensure!(
				error.contains(message.as_str()),
				"fails with \"{error}\", not \"{message}\""
			);
		}
		if let Some(expected) = thrown {
			let actual = calls
				.iter()
				.rev()
				.find_map(|c| c.thrown.clone())
				.ok_or_else(|| anyhow!("fails with \"{error}\", which is not thrown"))?;
			let expected = match (actual.ty(), expected) {
				(Some(ty), Expr::Const(super::Value::UnionDescriminator(name)))
					if types[plain.resolve(ty)].name.item == *name =>
				{
					plain.coerce(Expr::Record(vec![]), ty)?
				}
				(Some(ty), Expr::Const(super::Value::UnionDescriminator(name))) => bail!(
					"throws {}, not {}",
					types[plain.resolve(ty)].name.item.as_str(),
					name.as_str()
				),
				(Some(ty), expected) => plain.coerce(expected.clone(), ty)?,
				(None, expected) => value(&plain, expected)?,
			};
			ensure!(
				expected.ty().map(|t| plain.resolve(t)) == actual.ty().map(|t| plain.resolve(t))
					&& const_eq(&actual, &expected),
				"throws {}, not {}",
				shown(&plain, &actual),
				shown(&plain, &expected)
			);
		}
		return Ok(Outcome {
			label: check.label.clone(),
			verdict: Verdict::Rejected(error),
			calls,
		});
	}
	let (actual, expected) = match &check.kind {
		CheckKind::Equals(a, b) => {
			let (a, b) = (value(&elab, a)?, value(&elab, b)?);
			match (a.ty(), b.ty()) {
				(Some(t), None) => (a, elab.coerce(b, t)?),
				(None, Some(t)) => (elab.coerce(a, t)?, b),
				(Some(_), Some(_)) | (None, None) => (a, b),
			}
		}
		CheckKind::Roundtrips(e) => {
			let value = elab.elaborate(e.clone())?;
			let ty = value.ty().ok_or_else(|| {
				anyhow!("roundtrips takes a typed value, write it as `Type(...)`")
			})?;
			let wire = super::domain::wire(types, reg, ty).unwrap_or(Wire::Bytes);
			let serialized = Expr::Call(
				codec(reg, wire, "serialized")?,
				vec![value.clone()],
				TypeId::default(),
			);
			let back = Expr::Cast(
				Box::new(Expr::Call(
					codec(reg, wire, "deserialized")?,
					vec![serialized],
					TypeId::default(),
				)),
				ty,
			);
			(elab.elaborate(back)?, value)
		}
		CheckKind::Rejects(..) => unreachable!("handled above"),
	};
	if let (Some(a), Some(b)) = (actual.ty(), expected.ty())
		&& elab.resolve(a) != elab.resolve(b)
	{
		bail!(
			"{} is a {}, {} is a {}",
			shown(&elab, &actual),
			elab.name(a),
			shown(&elab, &expected),
			elab.name(b)
		);
	}
	if !const_eq(&actual, &expected) {
		bail!(
			"{} is not {}",
			shown(&elab, &actual),
			shown(&elab, &expected)
		);
	}
	Ok(Outcome {
		label: check.label.clone(),
		verdict: Verdict::Equal { actual, expected },
		calls: trace.into_inner(),
	})
}

pub fn evaluate(types: &TypeMap, reg: &Registry, test: &Test) -> Result<Vec<Outcome>> {
	test.checks
		.iter()
		.map(|check| {
			outcome(types, reg, check).with_context(|| {
				let kind = match check.kind {
					CheckKind::Equals(..) => "equals",
					CheckKind::Roundtrips(_) => "roundtrips",
					CheckKind::Rejects(..) => "rejects",
				};
				format!("test({}) {kind}({:?})", test.name(), check.label)
			})
		})
		.collect()
}
