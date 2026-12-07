use std::cell::RefCell;

use anyhow::{Context as _, Result, anyhow, bail, ensure};

use crate::ast::{self, Ident};
use crate::hir;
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
	Rejects(Expr, Option<String>),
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

pub fn collect(ns: &hir::Namespace, path: &mut Vec<Ident>, out: &mut Vec<Test>) {
	for (name, test) in &ns.tests {
		let mut at = path.clone();
		at.push(name.clone());
		out.push(Test {
			path: at,
			checks: test
				.checks
				.iter()
				.map(|c| Check {
					label: c.label.clone(),
					kind: match &c.kind {
						hir::CheckKind::Equals(a, b) => {
							CheckKind::Equals(Expr::from_hir(a), Expr::from_hir(b))
						}
						hir::CheckKind::Roundtrips(e) => CheckKind::Roundtrips(Expr::from_hir(e)),
						hir::CheckKind::Rejects(e, m) => {
							CheckKind::Rejects(Expr::from_hir(e), m.clone())
						}
					},
				})
				.collect(),
		});
	}
	for (name, item) in &ns.items {
		if let hir::NamespaceItem::Inner(inner) = item
			&& !inner.overloads
		{
			path.push(name.clone());
			collect(inner, path, out);
			path.pop();
		}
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

fn shown(elab: &Elaborator, e: &Expr) -> String {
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
		.codec(wire)
		.ok_or_else(|| anyhow!("no specializer library encodes {wire:?} values"))?;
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
	if let CheckKind::Rejects(e, message) = &check.kind {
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
			let serialized = Expr::Call(codec(reg, wire, "serialized")?, vec![value.clone()]);
			let back = Expr::Cast(
				Box::new(Expr::Call(
					codec(reg, wire, "deserialized")?,
					vec![serialized],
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

pub fn check(types: &TypeMap, reg: &Registry) -> Result<()> {
	for test in &types.1 {
		evaluate(types, reg, test)?;
	}
	Ok(())
}
