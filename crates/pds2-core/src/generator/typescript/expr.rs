use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use super::meta::{Tokens, TsMeta, literal};
use crate::ast::{BinOp, FieldRefSegment};
use crate::generator::common::{self, scalar_of};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::JavaScript;
use crate::mir::{self, Construction, Expr, Field, Operation, Type, TypeKind, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{LowerCx, Names, Scalar, StructCodegen, TsDefault};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
	BitOr,
	BitAnd,
	Equality,
	Shift,
	Sum,
	Product,
	Unary,
	Postfix,
}

struct Ex {
	t: Tokens,
	p: Prec,
}

impl Ex {
	fn new(t: Tokens, p: Prec) -> Self {
		Self { t, p }
	}
	fn postfix(t: Tokens) -> Self {
		Self::new(t, Prec::Postfix)
	}
	fn at(self, min: Prec) -> Tokens {
		if self.p < min {
			quote!(($(self.t)))
		} else {
			self.t
		}
	}
}

fn read_reference(meta: &TsMeta, from_locals: bool, input: &Field) -> Tokens {
	let mut expr: Tokens = quote!(value);
	for (i, item) in input.0.iter().enumerate() {
		let from = item.from.get();
		expr = match &item.segment {
			FieldRefSegment::Arg(name) => {
				if item.local.get() {
					quote!($(common::bind_local(name)))
				} else {
					quote!($(common::arg_local(name)))
				}
			}
			FieldRefSegment::Down { to, .. } => {
				if i == 0 && from_locals {
					quote!($(common::local(to)))
				} else {
					let fname = if from.is_valid() {
						Names::field(meta, from, to.as_str())
					} else {
						to.as_str().to_owned()
					};
					quote!($expr.$fname)
				}
			}
			FieldRefSegment::Virtual(name) => {
				let f = meta.item(from, format!("virtual_{}", name.as_str()));
				quote!($f($expr))
			}
		};
	}
	expr
}

pub(super) fn read_or_const_reference(
	meta: &TsMeta,
	from_locals: bool,
	input: &Expr,
	param: TypeId,
) -> Tokens {
	match input {
		Expr::Field(field) => read_reference(meta, from_locals, field),
		Expr::Const(value) => meta.literal(value, param),
		e => lower(meta, e, from_locals).expect("validated before codegen"),
	}
}

fn wrap(s: Scalar, x: Ex) -> Ex {
	let operand = |x: Ex| x.at(Prec::Unary);
	match s {
		Scalar::I8 => Ex::new(quote!($(operand(x)) << 24 >> 24), Prec::Shift),
		Scalar::U8 => Ex::new(quote!($(operand(x)) & 0xff), Prec::BitAnd),
		Scalar::I16 => Ex::new(quote!($(operand(x)) << 16 >> 16), Prec::Shift),
		Scalar::U16 => Ex::new(quote!($(operand(x)) & 0xffff), Prec::BitAnd),
		Scalar::I32 => Ex::new(quote!($(operand(x)) | 0), Prec::BitOr),
		Scalar::U32 => Ex::new(quote!($(operand(x)) $(">>>") 0), Prec::Shift),
		Scalar::I64 => Ex::postfix(quote!(BigInt.asIntN(64, $(x.t)))),
		Scalar::U64 => Ex::postfix(quote!(BigInt.asUintN(64, $(x.t)))),
		Scalar::F32 => Ex::postfix(quote!(Math.fround($(x.t)))),
		Scalar::F64 | Scalar::Bool | Scalar::String | Scalar::Bytes => x,
	}
}

fn numeric_cast(from: Scalar, to: Scalar, x: Ex) -> Ex {
	let wide = |s: Scalar| matches!(s, Scalar::I64 | Scalar::U64);
	let float = |s: Scalar| matches!(s, Scalar::F32 | Scalar::F64);
	if float(to) {
		return wrap(
			to,
			if wide(from) {
				Ex::postfix(quote!(Number($(x.t))))
			} else {
				x
			},
		);
	}
	let x = if float(from) {
		Ex::postfix(quote!(Math.trunc($(x.t))))
	} else {
		x
	};
	match (wide(from), wide(to)) {
		(false, false) if from == Scalar::Bool => Ex::postfix(quote!(Number($(x.t)))),
		(true, true) => wrap(to, x),
		(false, true) => wrap(to, Ex::postfix(quote!(BigInt($(x.t))))),
		(true, false) => wrap(to, Ex::postfix(quote!(Number(BigInt.asIntN(32, $(x.t)))))),
		(false, false) => wrap(to, x),
	}
}

pub(super) fn args_passing_list(meta: &TsMeta, input: &Type) -> Vec<Tokens> {
	let params = &meta.types[input.target].params;
	params
		.iter()
		.map(|(name, param)| {
			let (_, field) = input
				.args
				.iter()
				.find(|(n, _)| n == name)
				.expect("argument for parameter");
			read_or_const_reference(meta, true, field, *param)
		})
		.collect()
}

pub(super) fn args_passing(meta: &TsMeta, input: &Type) -> Tokens {
	let vals = args_passing_list(meta, input);
	quote!($(for v in vals join(, ) => $v))
}

fn native_codegen<'m>(
	meta: &TsMeta<'m>,
	id: TypeId,
) -> Result<(&'m mir::NativeType, &'m dyn StructCodegen<JavaScript, TsDefault>)> {
	let TypeKind::Native(n) = &meta.types[id].kind else {
		bail!("{} is not a native", meta.name_str(id));
	};
	let (spec, _) = n
		.specializer
		.as_ref()
		.ok_or_else(|| anyhow!("{} has no specializer", meta.name_str(id)))?;
	let codegen = meta
		.reg
		.codegen_as::<TsDefault>(n)
		.ok_or_else(|| anyhow!("no typescript codegen for specializer {spec:?}"))?;
	Ok((n, codegen))
}

pub(super) fn lower(meta: &TsMeta, expr: &Expr, from_locals: bool) -> Result<Tokens> {
	Ok(lower_ex(meta, expr, from_locals)?.t)
}

fn literal_prec(value: &Value) -> Prec {
	match value {
		Value::Signed(n) if *n < 0 => Prec::Unary,
		Value::Float(f) if f.is_sign_negative() => Prec::Unary,
		_ => Prec::Postfix,
	}
}

fn lower_ex(meta: &TsMeta, expr: &Expr, from_locals: bool) -> Result<Ex> {
	let rec = |e: &Expr| lower(meta, e, from_locals);
	let sub = |e: &Expr| lower_ex(meta, e, from_locals);
	let elab = Elaborator::new(meta.types, meta.reg);
	let cx = LowerCx {
		names: meta,
		types: meta.types,
		elab: &elab,
		lower: &rec,
	};
	Ok(match expr {
		Expr::Var(name, _) => Ex::postfix(quote!($(name.as_str()))),
		Expr::Field(f) => Ex::postfix(read_reference(meta, from_locals, f)),
		Expr::Const(v) => bail!("untyped constant {v:?}"),
		Expr::Record(_) => bail!("untyped record"),
		Expr::Call(f, ..) => bail!("{f:?}(...) was not evaluated"),
		Expr::Op(op, args, ty) => lower_operation(meta, *op, args, *ty, from_locals)?,
		Expr::Typed(..) => bail!("typed expression was not elaborated"),
		Expr::List(items) => {
			let items = items.iter().map(rec).collect::<Result<Vec<_>>>()?;
			Ex::postfix(layout::array("[", items))
		}
		Expr::Construct(id, _) if meta.types.is_void(*id) => Ex::postfix(quote!(null)),
		Expr::Construct(id, Construction::Record(fields))
			if matches!(&meta.types[*id].kind, TypeKind::Native(n) if n.is_error && n.nested.is_empty()) =>
		{
			let fields = fields
				.iter()
				.map(|(name, value)| Ok(quote!($(name.as_str()): $(rec(value)?))))
				.collect::<Result<Vec<Tokens>>>()?;
			match fields.is_empty() {
				true => Ex::postfix(quote!({})),
				false => Ex::postfix(quote!({ $(for f in fields join (, ) => $f) })),
			}
		}
		Expr::Construct(id, c) => match (scalar_of(meta.types, *id), c) {
			(Some(_), Construction::Literal(v)) if meta.types[*id].nominal => {
				Ex::postfix(quote!(($(literal(meta.types, v, *id)) as $(Names::ty(meta, *id)))))
			}
			(Some(_), Construction::Literal(v)) => {
				Ex::new(literal(meta.types, v, *id), literal_prec(v))
			}
			_ => {
				let (n, codegen) = native_codegen(meta, *id)?;
				Ex::postfix(codegen.construct(&cx, *id, n, c)?)
			}
		},
		Expr::Cast(e, to) => {
			let from = e
				.ty()
				.ok_or_else(|| anyhow!("cast of an untyped expression"))?;
			if elab.wraps(*to, from) {
				return sub(e);
			}
			let from = elab.resolve(from);
			let numeric = |t: TypeId| scalar_of(meta.types, t).filter(|s| s.is_number());
			let flag = scalar_of(meta.types, from).filter(|s| *s == Scalar::Bool);
			match (numeric(from).or(flag), numeric(*to)) {
				(Some(f), Some(t)) => {
					let x = numeric_cast(f, t, sub(e)?);
					match meta.types.nominal(*to) {
						Some(id) => Ex::postfix(quote!(($(x.at(Prec::Unary)) as $(Names::ty(meta, id))))),
						None => x,
					}
				}
				_ => {
					let (n, codegen) = native_codegen(meta, from)?;
					Ex::postfix(codegen.cast(&cx, from, n, rec(e)?, *to)?)
				}
			}
		}
		Expr::Binary(op, a, b) if op.is_logical() => {
			let (a, b) = (sub(a)?, sub(b)?);
			Ex::postfix(quote!(($(a.t) $(op.symbol()) $(b.t))))
		}
		Expr::Binary(op, a, b) => {
			let ty = expr.ty().ok_or_else(|| anyhow!("untyped arithmetic"))?;
			let s = scalar_of(meta.types, ty)
				.filter(|s| s.is_number())
				.ok_or_else(|| anyhow!("arithmetic on a non-number"))?;
			let (a, b) = (sub(a)?, sub(b)?);
			let infix = |a: Ex, b: Ex| {
				let (left, right) = match op {
					BinOp::Add | BinOp::Sub => (Prec::Sum, Prec::Product),
					BinOp::Mul | BinOp::Div | BinOp::Rem => (Prec::Product, Prec::Unary),
					_ => unreachable!("comparison lowered as arithmetic"),
				};
				Ex::new(quote!($(a.at(left)) $(op.symbol()) $(b.at(right))), left)
			};
			match (op, s) {
				(BinOp::Mul, Scalar::I32 | Scalar::U32) => {
					wrap(s, Ex::postfix(quote!(Math.imul($(a.t), $(b.t)))))
				}
				(BinOp::Div, Scalar::F32 | Scalar::F64 | Scalar::I64 | Scalar::U64) => {
					wrap(s, infix(a, b))
				}
				(BinOp::Div, _) => wrap(s, Ex::postfix(quote!(Math.trunc($(infix(a, b).t))))),
				_ => wrap(s, infix(a, b)),
			}
		}
		Expr::Compare(op, a, b, _) => {
			let symbol = match op {
				BinOp::Eq => "===",
				BinOp::Ne => "!==",
				op => op.symbol(),
			};
			Ex::new(
				quote!($(sub(a)?.at(Prec::Shift)) $symbol $(sub(b)?.at(Prec::Shift))),
				Prec::Equality,
			)
		}
		Expr::Eq(a, b) => {
			let scalar = |e: &Expr| {
				e.ty()
					.and_then(|t| scalar_of(meta.types, t))
					.is_some_and(|s| s != Scalar::Bytes)
			};
			if scalar(a) && scalar(b) {
				Ex::new(
					quote!($(sub(a)?.at(Prec::Shift)) === $(sub(b)?.at(Prec::Shift))),
					Prec::Equality,
				)
			} else {
				Ex::postfix(quote!($(Names::runtime(meta, "equal"))($(rec(a)?), $(rec(b)?))))
			}
		}
		Expr::Match {
			scrutinee, arms, ..
		} => {
			let scr = rec(scrutinee)?;
			let mut branches = Vec::new();
			for (pat, rhs) in arms {
				let body = rec(rhs)?;
				branches.push(ts_match_branch(meta, quote!(__m), pat, quote!(return $body;))?);
			}
			let pds_err = Names::runtime(meta, "errors");
			Ex::postfix(quote! {
				(() => {
					const __m = $scr;
					$(for b in branches => $b$['\r'])
					throw new $pds_err.NoArmMatched.Error();
				})()
			})
		}
		Expr::Pattern(_) => bail!("pattern cannot be lowered as a value expression"),
	})
}

fn lower_operation(
	meta: &TsMeta,
	op: Operation,
	args: &[Expr],
	ty: TypeId,
	from_locals: bool,
) -> Result<Ex> {
	let given = args
		.iter()
		.map(|e| match e {
			Expr::Const(Value::String(s)) => Ok(quote!($(quoted(s.as_str())))),
			e => lower(meta, e, from_locals),
		})
		.collect::<Result<Vec<Tokens>>>()?;
	let is_text = |e: &Expr| {
		matches!(e, Expr::Const(_))
			|| e.ty()
				.is_some_and(|t| Elaborator::new(meta.types, meta.reg).is_text(t))
	};
	let scalar = scalar_of(meta.types, ty);
	let function = match op {
		Operation::Floor => "Math.floor",
		Operation::Ceil => "Math.ceil",
		Operation::Sqrt => "Math.sqrt",
		Operation::Round => {
			"((x) => Math.abs(x - Math.trunc(x)) < 0.5 ? Math.trunc(x) : Math.trunc(x) + Math.sign(x))"
		}
		Operation::Abs if matches!(scalar, Some(Scalar::I64)) => "((x) => x < 0n ? -x : x)",
		Operation::Abs => "Math.abs",
		Operation::Min => "((a, b) => a < b || b !== b ? a : b)",
		Operation::Max => "((a, b) => a > b || b !== b ? a : b)",
		Operation::Clamp => {
			"((x, low, high) => { if (!(low <= high)) throw new RangeError(\"clamp needs low <= high\"); return x < low ? low : x > high ? high : x; })"
		}
		Operation::Strip => "((s, prefix) => s.startsWith(prefix) ? s.slice(prefix.length) : s)",
		Operation::Size if is_text(&args[0]) => "((s) => new TextEncoder().encode(s).length)",
		Operation::Size => "((list) => list.length)",
		Operation::Concat => {
			let parts = args.iter().zip(given).map(|(e, t)| match is_text(e) {
				true => t,
				false => quote!(String($t)),
			});
			return Ok(Ex::postfix(quote!("".concat($(for p in parts join (, ) => $p)))));
		}
	};
	let x = Ex::postfix(quote!($function($(for a in given join (, ) => $a))));
	Ok(match scalar {
		Some(to) if op == Operation::Size => numeric_cast(Scalar::U32, to, x),
		Some(s) => wrap(s, x),
		None => x,
	})
}

fn ts_pattern_parts(
	meta: &TsMeta,
	subject: Tokens,
	pat: &mir::Pattern,
	conds: &mut Vec<Tokens>,
	bindings: &mut Vec<Tokens>,
) -> Result<()> {
	match pat {
		mir::Pattern::Wildcard => {}
		mir::Pattern::Bind(name, _) => {
			bindings.push(quote!(const $(common::bind_local(name)) = $subject;));
		}
		mir::Pattern::At(name, _, inner) => {
			bindings.push(quote!(const $(common::bind_local(name)) = $(&subject);));
			ts_pattern_parts(meta, subject, inner, conds, bindings)?;
		}
		mir::Pattern::Const(v) => bail!("unelaborated constant pattern {v:?}"),
		mir::Pattern::RawRecord { .. } => bail!("unelaborated record pattern"),
		mir::Pattern::Lit(e) => {
			let is_scalar = e
				.ty()
				.and_then(|t| scalar_of(meta.types, t))
				.is_some_and(|s| s != Scalar::Bytes);
			let val = lower(meta, e, false)?;
			if is_scalar {
				conds.push(quote!($subject === $val));
			} else {
				conds.push(quote!($(Names::runtime(meta, "equal"))($subject, $val)));
			}
		}
		mir::Pattern::Variant {
			ty,
			variant,
			payload,
		} => {
			match meta.types.ts_bool(*ty, variant.as_str()) {
				Some(b) => conds.push(quote!($(&subject) === $(b.to_string()))),
				None => {
					let vname = Names::variant(meta, *ty, variant.as_str());
					conds.push(quote!($(&subject).kind === $(quoted(vname))));
				}
			}
			if let Some(sub) = payload {
				let id = common::resolve_alias(meta.types, *ty);
				let empty = matches!(&meta.types[id].kind, TypeKind::Native(n)
					if n.fields.iter().any(|(f, t)| f == variant && meta.types.is_void(t.target)));
				let held = match empty {
					true => quote!($subject.tag),
					false => quote!($subject.value),
				};
				ts_pattern_parts(meta, held, sub, conds, bindings)?;
			}
		}
		mir::Pattern::Record { ty, fields, .. } => {
			for (fname, sub) in fields {
				let tname = Names::field(meta, *ty, fname.as_str());
				ts_pattern_parts(
					meta,
					quote!($(&subject).$tname),
					sub,
					conds,
					bindings,
				)?;
			}
		}
	}
	Ok(())
}

pub(super) fn ts_match_branch(
	meta: &TsMeta,
	subject: Tokens,
	pat: &mir::Pattern,
	body: Tokens,
) -> Result<Tokens> {
	let mut conds = Vec::new();
	let mut bindings = Vec::new();
	ts_pattern_parts(meta, subject, pat, &mut conds, &mut bindings)?;
	if conds.is_empty() {
		Ok(quote! {
			{
				$(for b in bindings => $b$['\r'])
				$body
			}
		})
	} else {
		let cond = quote!($(for (i, c) in conds.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$c));
		Ok(quote! {
			if ($cond) {
				$(for b in bindings => $b$['\r'])
				$body
			}
		})
	}
}

pub(super) fn ts_match_test(
	meta: &TsMeta,
	subject: Tokens,
	pat: &mir::Pattern,
) -> Result<Tokens> {
	let mut conds = Vec::new();
	let mut bindings = Vec::new();
	ts_pattern_parts(meta, subject, pat, &mut conds, &mut bindings)?;
	if conds.is_empty() {
		Ok(quote!(true))
	} else {
		Ok(quote!($(for (i, c) in conds.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$c)))
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::generator::render;
	use crate::specializer::expr::tests::{operations, schema};

	#[test]
	fn operations_in_typescript() {
		let (types, reg) = schema();
		let meta = TsMeta::new(&types, &reg).unwrap();
		let lines = operations(&Elaborator::new(&types, &reg)).into_iter().map(|(name, e)| {
			let code = render(&lower(&meta, &e, false).unwrap()).unwrap();
			format!("{name}: {}", code.trim_end())
		});
		insta::assert_snapshot!(lines.collect::<Vec<_>>().join("\n"));
	}
}
