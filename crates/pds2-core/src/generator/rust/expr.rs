use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::prelude::*;
use heck::ToSnakeCase as _;
use rust::Tokens;

use super::meta::{Represented, RustMeta};
use crate::ast::{BinOp, FieldRefSegment, Ident};
use crate::generator::common::{self, scalar_of};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Field, Operation, Type, TypeKind, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{LowerCx, Names, Scalar};
use crate::struct_ir::resolve_struct_ir;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
	Compare,
	Sum,
	Product,
	Cast,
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

enum Access {
	Ref(Tokens),
	Place(Tokens, bool),
	Value(Ex),
}

impl Access {
	fn base(self) -> Tokens {
		match self {
			Access::Ref(t) | Access::Place(t, _) => t,
			Access::Value(e) => e.at(Prec::Postfix),
		}
	}
	fn reference(self) -> Ex {
		match self {
			Access::Ref(t) => Ex::postfix(t),
			Access::Place(t, false) => Ex::new(quote!(&$t), Prec::Unary),
			Access::Place(t, true) => Ex::new(quote!(&*$t), Prec::Unary),
			Access::Value(e) => Ex::new(quote!(&$(e.at(Prec::Unary))), Prec::Unary),
		}
	}
	fn operand(self) -> Ex {
		match self {
			Access::Ref(t) | Access::Place(t, true) => Ex::new(quote!(*$t), Prec::Unary),
			Access::Place(t, false) => Ex::postfix(t),
			Access::Value(e) => e,
		}
	}
	fn owned(self, copy: bool) -> Ex {
		if copy {
			return self.operand();
		}
		match self {
			Access::Ref(t) | Access::Place(t, false) => Ex::postfix(quote!($t.clone())),
			Access::Place(t, true) => Ex::postfix(quote!((*$t).clone())),
			Access::Value(e) => e,
		}
	}
}

fn read(meta: &RustMeta, from_locals: bool, input: &Field) -> Access {
	let mut acc = Access::Ref(quote!(value));
	for (i, field) in input.0.iter().enumerate() {
		let from = field.from.get();
		acc = match &field.segment {
			FieldRefSegment::Arg(name) => {
				assert_eq!(i, 0);
				if field.local.get() {
					Access::Ref(quote!($(common::bind_local(name))))
				} else {
					Access::Ref(quote!(args.$(Names::arg(meta, from, name.as_str()))))
				}
			}
			FieldRefSegment::Down { to, .. } if i == 0 && from_locals => {
				// deserialize locals are f_-prefixed to avoid shadowing
				// `input`/`args`
				Access::Place(quote!($(common::local(to))), false)
			}
			FieldRefSegment::Down { to, .. } => {
				let boxed = from.is_valid() && meta.boxed_slot(from, to);
				let name = Names::field(meta, from, to.as_str());
				Access::Place(quote!($(acc.base()).$name), boxed)
			}
			FieldRefSegment::Virtual(name) => {
				let f = meta.virt(from, name.clone());
				Access::Value(Ex::postfix(quote!($f($(acc.reference().t)))))
			}
		};
	}
	acc
}

pub(super) fn read_or_const(
	meta: &RustMeta,
	from_locals: bool,
	input: &Expr,
	param: Option<TypeId>,
) -> Tokens {
	match input {
		Expr::Field(field) => read(meta, from_locals, field).reference().t,
		Expr::Const(v @ (Value::Signed(_) | Value::Unsigned(_))) => {
			let negative = matches!(v, Value::Signed(n) if *n < 0);
			let n = match v {
				Value::Signed(n) => n.to_string(),
				Value::Unsigned(n) => n.to_string(),
				_ => unreachable!(),
			};
			match param {
				Some(p) if !p.is_valid() => quote!(&$n),
				Some(p) => match scalar_of(meta.types, p).filter(|s| s.is_number()) {
					Some(s) => quote!(&$(literal(s, v).expect("an integer is a number literal"))),
					None if negative => quote!(&($n).try_into().expect("constant fits")),
					None => quote!(&$n.try_into().expect("constant fits")),
				},
				None if negative => quote!(&($n).try_into().expect("constant fits")),
				None => quote!(&$n.try_into().expect("constant fits")),
			}
		}
		Expr::Const(Value::Bool(b)) => quote!(&$(b.to_string())),
		Expr::Const(Value::String(s)) => quote!(&$(quoted(s.as_str())).to_owned()),
		Expr::Const(v) => unreachable!("untyped constant {v:?} as an argument"),
		e => lower_access(meta, e, from_locals)
			.expect("validated before codegen")
			.reference()
			.t,
	}
}

pub(super) fn operand(meta: &RustMeta, from_locals: bool, input: &Expr) -> Tokens {
	match input {
		Expr::Const(_) => quote!(*$(read_or_const(meta, from_locals, input, None))),
		e => lower_access(meta, e, from_locals)
			.expect("validated before codegen")
			.operand()
			.at(Prec::Sum),
	}
}

pub(super) fn args_passing(meta: &RustMeta, input: &Type) -> Tokens {
	let params = &meta.types[input.target].params;
	let fields = input
		.args
		.iter()
		.map(|(name, value)| {
			let param = params.iter().find(|(n, _)| n == name).map(|(_, t)| *t);
			layout::field(
				&Names::arg(meta, input.target, name.as_str()),
				read_or_const(meta, true, value, Some(param.unwrap_or_default())),
			)
		})
		.collect();
	layout::record(meta.args(input.target), fields)
}

fn literal(s: Scalar, value: &Value) -> Result<Tokens> {
	let suffix = match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		Scalar::Bool | Scalar::String | Scalar::Bytes => "",
	};
	let bytes = |b: &[u8]| {
		layout::array(
			"vec![",
			b.iter().map(|x| quote!($(format!("{x}_u8")))).collect(),
		)
	};
	Ok(match (s, value) {
		(Scalar::Bool, Value::Bool(b)) => quote!($(b.to_string())),
		(Scalar::String, Value::String(v)) => quote!(String::from($(quoted(v.as_str())))),
		(Scalar::Bytes, Value::String(v)) => bytes(v.as_bytes()),
		(Scalar::Bytes, Value::Bytes(v)) => bytes(v),
		(Scalar::F32 | Scalar::F64, Value::Float(f)) if f.is_finite() => {
			quote!($(format!("{f:?}_{suffix}")))
		}
		(s, Value::Signed(n)) if s.is_number() => quote!($(format!("{n}_{suffix}"))),
		(s, Value::Unsigned(n)) if s.is_number() => quote!($(format!("{n}_{suffix}"))),
		(s, v) => bail!("{v:?} is not a {s:?} literal"),
	})
}

/// A string that is only compared needs no `String`.
fn compared_str(meta: &RustMeta, e: &Expr) -> Option<Tokens> {
	match e {
		Expr::Construct(id, Construction::Literal(Value::String(s)))
			if meta.types.nominal(*id).is_none()
				&& resolve_struct_ir(meta.types, meta.reg, *id).ty.as_scalar()
					== Some(Scalar::String) =>
		{
			Some(quote!($(quoted(s.as_str()))))
		}
		_ => None,
	}
}

fn literal_prec(value: &Value) -> Prec {
	match value {
		Value::Signed(n) if *n < 0 => Prec::Unary,
		Value::Float(f) if f.is_sign_negative() => Prec::Unary,
		_ => Prec::Postfix,
	}
}

fn native_codegen<'m>(
	meta: &RustMeta<'m>,
	id: TypeId,
) -> Result<(&'m mir::NativeType, Represented<'m>)> {
	let TypeKind::Native(n) = &meta.types[id].kind else {
		bail!("{} is not a native", meta.name_str(id));
	};
	let (spec, _) = n
		.specializer
		.as_ref()
		.ok_or_else(|| anyhow!("{} has no specializer", meta.name_str(id)))?;
	let codegen = Represented::of(meta.reg, n, false, meta.owned)
		.ok_or_else(|| anyhow!("no rust codegen for specializer {spec:?}"))?;
	Ok((n, codegen))
}

pub(super) fn lower(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Tokens> {
	Ok(lower_ex(meta, expr, from_locals)?.t)
}

pub(super) fn lower_ref(meta: &RustMeta, expr: &Expr) -> Result<Tokens> {
	Ok(lower_access(meta, expr, false)?.reference().t)
}

fn lower_access(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Access> {
	Ok(match expr {
		Expr::Var(name, _) => Access::Ref(quote!($(name.as_str()))),
		Expr::Field(f) => read(meta, from_locals, f),
		e => Access::Value(lower_ex(meta, e, from_locals)?),
	})
}

fn lower_ex(meta: &RustMeta, expr: &Expr, from_locals: bool) -> Result<Ex> {
	let rec = |e: &Expr| lower(meta, e, from_locals);
	let sub = |e: &Expr| lower_ex(meta, e, from_locals);
	let owned = meta.owned_meta();
	let elab = Elaborator::new(meta.types, meta.reg);
	let cx = LowerCx {
		names: &owned,
		types: meta.types,
		elab: &elab,
		lower: &rec,
	};
	let meta_for_values = &owned;
	Ok(match expr {
		Expr::Var(_, ty) => lower_access(meta, expr, from_locals)?.owned(meta.copy(*ty)),
		Expr::Field(f) => {
			let ty = expr.ty().unwrap_or_default();
			read(meta, from_locals, f).owned(meta.copy(ty))
		}
		Expr::Const(v) => bail!("untyped constant {v:?}"),
		Expr::Record(_) => bail!("untyped record"),
		Expr::Call(f, args, ty) => match meta.calls {
			Some(calls) if ty.is_valid() => Ex::postfix(calls(f, args, *ty)?),
			_ => bail!("{f:?}(...) was not evaluated"),
		},
		Expr::Op(op, args, ty) => lower_operation(meta, *op, args, *ty, from_locals)?,
		Expr::Typed(..) => bail!("typed expression was not elaborated"),
		Expr::List(items) => {
			let items = items.iter().map(rec).collect::<Result<Vec<_>>>()?;
			Ex::postfix(layout::array("vec![", items))
		}
		Expr::Construct(id, _) if meta.types.is_void(*id) => Ex::postfix(quote!(())),
		Expr::Construct(id, Construction::Record(fields))
			if matches!(&meta.types[*id].kind, TypeKind::Native(n) if n.is_error && n.nested.is_empty()) =>
		{
			let fields = fields
				.iter()
				.map(|(name, value)| Ok(quote!($(name.as_str().to_snake_case()): $(rec(value)?))))
				.collect::<Result<Vec<Tokens>>>()?;
			Ex::postfix(
				quote!(crate::pds::$(meta.types[*id].name.item.as_str()) { $(for f in fields join (, ) => $f) }),
			)
		}
		Expr::Construct(id, c) => match (scalar_of(meta.types, *id), c) {
			(Some(s), Construction::Literal(v)) if meta.types[*id].nominal => {
				let name = meta
					.nominal_name(*id)
					.with_context(|| format!("nominal {:?} has no type name", meta.types[*id].name))?;
				Ex::postfix(quote!($(meta.imported(*id, name))($(literal(s, v)?))))
			}
			(Some(s), Construction::Literal(v)) => Ex::new(literal(s, v)?, literal_prec(v)),
			_ => {
				let (n, codegen) = native_codegen(meta_for_values, *id)?;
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
			let wrapped = meta.types.nominal(from).is_some();
			let from = elab.resolve(from);
			let numeric = |t: TypeId| scalar_of(meta.types, t).is_some_and(Scalar::is_number);
			let nominal = meta.types.nominal(*to);
			if wrapped || nominal.is_some() {
				let mut x = sub(e)?;
				if wrapped {
					x = Ex::postfix(quote!($(x.at(Prec::Postfix)).0));
				}
				let plain = elab.resolve(*to);
				if plain != from {
					ensure!(
						numeric(from) && numeric(plain),
						"only numbers can be cast to and from a nominal type"
					);
					x = Ex::new(
						quote!($(x.at(Prec::Cast)) as $(meta.ty(plain))),
						Prec::Cast,
					);
				}
				return Ok(match nominal {
					Some(id) => {
						let name = meta.nominal_name(id).with_context(|| {
							format!("nominal {:?} has no type name", meta.types[id].name)
						})?;
						Ex::postfix(quote!($(meta.imported(id, name))($(x.t))))
					}
					None => x,
				});
			}
			if scalar_of(meta.types, from) == Some(Scalar::Bool) && numeric(*to) {
				Ex::postfix(quote!($(meta.ty(*to))::from($(rec(e)?))))
			} else if numeric(from) && numeric(*to) {
				Ex::new(
					quote!($(sub(e)?.at(Prec::Cast)) as $(meta.ty(*to))),
					Prec::Cast,
				)
			} else {
				let (n, codegen) = native_codegen(meta_for_values, from)?;
				let value = lower_access(meta, e, from_locals)?.reference().t;
				Ex::postfix(codegen.cast(&cx, from, n, value, *to)?)
			}
		}
		Expr::Binary(op, a, b) if op.is_logical() => {
			let (a, b) = (sub(a)?, sub(b)?);
			Ex::postfix(quote!(($(a.t) $(op.symbol()) $(b.t))))
		}
		Expr::Binary(op, a, b) => {
			let ty = expr.ty().ok_or_else(|| anyhow!("untyped arithmetic"))?;
			let (a, b) = (sub(a)?, sub(b)?);
			match scalar_of(meta.types, ty) {
				Some(Scalar::F32 | Scalar::F64) => {
					let (left, right) = match op {
						BinOp::Add | BinOp::Sub => (Prec::Sum, Prec::Product),
						BinOp::Mul | BinOp::Div | BinOp::Rem => (Prec::Product, Prec::Cast),
						_ => bail!("comparison lowered as arithmetic"),
					};
					Ex::new(quote!($(a.at(left)) $(op.symbol()) $(b.at(right))), left)
				}
				Some(Scalar::Bool | Scalar::String | Scalar::Bytes) | None => {
					bail!("arithmetic on a non-number")
				}
				Some(_) => {
					let method = match op {
						BinOp::Add => "wrapping_add",
						BinOp::Sub => "wrapping_sub",
						BinOp::Mul => "wrapping_mul",
						BinOp::Div => "wrapping_div",
						BinOp::Rem => "wrapping_rem",
						_ => bail!("comparison lowered as arithmetic"),
					};
					Ex::postfix(quote!($(a.at(Prec::Postfix)).$method($(b.t))))
				}
			}
		}
		Expr::Compare(op, a, b, _) => {
			let a = lower_access(meta, a, from_locals)?.operand();
			let a = if a.p == Prec::Cast {
				quote!(($(a.t)))
			} else {
				a.at(Prec::Sum)
			};
			let b = lower_access(meta, b, from_locals)?.operand().at(Prec::Sum);
			Ex::new(quote!($a $(op.symbol()) $b), Prec::Compare)
		}
		Expr::Eq(a, b) => {
			let side = |e| match compared_str(meta, e) {
				Some(s) => Ok(s),
				None => Ok::<_, anyhow::Error>(
					lower_access(meta, e, from_locals)?.operand().at(Prec::Sum),
				),
			};
			let (a, b) = (side(a)?, side(b)?);
			Ex::new(quote!($a == $b), Prec::Compare)
		}
		Expr::Match {
			scrutinee, arms, ..
		} => {
			let scr = lower_access(meta, scrutinee, from_locals)?.reference().t;
			let mut arm_tokens = Vec::new();
			let mut needs_fallback = false;
			for (pat, rhs) in arms {
				let mut guards = Vec::new();
				let mut unbox = Vec::new();
				let mut tmp_idx = 0usize;
				let mut used = std::collections::BTreeSet::new();
				rhs.walk(&mut |e| match e {
					Expr::Var(name, _) => {
						used.insert(name.clone());
					}
					Expr::Field(f) => {
						if let Some(first) = f.0.first()
							&& first.local.get()
							&& let FieldRefSegment::Arg(name) = &first.segment
						{
							used.insert(name.clone());
						}
					}
					_ => {}
				});
				let rpat = lower_rust_pattern(
					meta,
					pat,
					&|name| used.contains(name),
					&mut guards,
					&mut unbox,
					&mut tmp_idx,
				)?;
				if !guards.is_empty() {
					needs_fallback = true;
				}
				let body = lower(meta, rhs, from_locals)?;
				let guard_tok = if guards.is_empty() {
					quote!()
				} else {
					quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
				};
				if unbox.is_empty() {
					arm_tokens.push(quote!($rpat$guard_tok => $body,));
				} else {
					arm_tokens.push(quote! {
						$rpat$guard_tok => {
							$(for u in unbox => $u$['\r'])
							$body
						}
					});
				}
			}
			// If scrutinee is not a variant enum and has no catch-all, Rust needs a fallback arm.
			let scr_ty = scrutinee.ty().unwrap_or_default();
			let has_catchall = arms
				.iter()
				.any(|(p, _)| matches!(p, mir::Pattern::Wildcard | mir::Pattern::Bind(..)));
			if !has_catchall && (needs_fallback || !elab.is_variant_type(scr_ty)) {
				arm_tokens.push(quote!(_ => unreachable!("non-exhaustive match"),));
			}
			Ex::postfix(quote!(match $scr $(layout::block(arm_tokens))))
		}
		Expr::Pattern(_) => bail!("pattern cannot be lowered as a value expression"),
	})
}

fn lower_operation(
	meta: &RustMeta,
	op: Operation,
	args: &[Expr],
	ty: TypeId,
	from_locals: bool,
) -> Result<Ex> {
	let reference = |e: &Expr| -> Result<Tokens> {
		Ok(lower_access(meta, e, from_locals)?.reference().t)
	};
	Ok(Ex::postfix(match (op, args) {
		(Operation::Strip, [text, Expr::Const(Value::String(prefix))]) => {
			let text = reference(text)?;
			let links = vec![
				quote!(.strip_prefix($(quoted(prefix.as_str())))),
				quote!(.unwrap_or($(&text))),
				quote!(.to_owned()),
			];
			layout::chain(quote!(($(&text))), links, quote!())
		}
		(Operation::Size, [value]) => {
			quote!((($(reference(value)?)).len() as $(meta.ty(ty))))
		}
		(Operation::Concat, _) => {
			let mut format = String::new();
			let mut given = Vec::new();
			for arg in args {
				if let Expr::Const(Value::String(s)) = arg {
					format.push_str(&s.replace('{', "{{").replace('}', "}}"));
				} else {
					format.push_str("{}");
					given.push(reference(arg)?);
				}
			}
			quote!(format!($(quoted(format)), $(for a in given join (, ) => $a)))
		}
		(_, [first, rest @ ..]) => {
			let rest = rest
				.iter()
				.map(|e| lower(meta, e, from_locals))
				.collect::<Result<Vec<_>>>()?;
			quote!(($(lower(meta, first, from_locals)?)).$(op.name())($(for a in rest join (, ) => $a)))
		}
		(_, []) => bail!("{}(...) without values", op.name()),
	}))
}

fn lower_rust_pattern(
	meta: &RustMeta,
	pat: &mir::Pattern,
	bind: &dyn Fn(&Ident) -> bool,
	guards: &mut Vec<Tokens>,
	unbox: &mut Vec<Tokens>,
	tmp_idx: &mut usize,
) -> Result<Tokens> {
	Ok(match pat {
		mir::Pattern::Wildcard => quote!(_),
		mir::Pattern::Bind(name, _) => {
			if bind(name) {
				quote!($(common::bind_local(name)))
			} else {
				quote!(_)
			}
		}
		mir::Pattern::At(name, _, inner) => {
			let sub = lower_rust_pattern(meta, inner, bind, guards, unbox, tmp_idx)?;
			if bind(name) {
				quote!($(common::bind_local(name)) @ $sub)
			} else {
				sub
			}
		}
		mir::Pattern::Const(v) => bail!("unelaborated constant pattern {v:?}"),
		mir::Pattern::RawRecord { .. } => bail!("unelaborated record pattern"),
		mir::Pattern::Lit(e) => {
			let inline_lit = match e.as_ref() {
				Expr::Construct(id, Construction::Literal(v)) => match scalar_of(meta.types, *id) {
					Some(s) if s.is_number() && !matches!(s, Scalar::F32 | Scalar::F64) => {
						Some(literal(s, v)?)
					}
					Some(Scalar::Bool) => Some(literal(Scalar::Bool, v)?),
					_ => None,
				},
				_ => None,
			};
			if let Some(tok) = inline_lit {
				tok
			} else {
				let tmp = format!("__p{}", *tmp_idx);
				*tmp_idx += 1;
				let val = match compared_str(meta, e) {
					Some(s) => s,
					None => lower(meta, e, false)?,
				};
				let ty = e.ty().unwrap_or_default();
				if meta.copy(ty) {
					guards.push(quote!(*$(&tmp) == $val));
				} else {
					guards.push(quote!($(&tmp) == &$val));
				}
				quote!($tmp)
			}
		}
		mir::Pattern::Variant {
			ty,
			variant,
			payload,
		} => {
			let ty_path = meta.imported(*ty, "Ty");
			let v = Names::variant(meta, *ty, variant.as_str());
			let id = common::resolve_alias(meta.types, *ty);
			let tagged = match &meta.types[id].kind {
				TypeKind::Native(n) => {
					let model = meta.reg.value_model_of(n);
					model.is_some_and(|m| m.kept_tag(n, variant).is_some())
						&& n.fields
							.iter()
							.any(|(f, t)| f == variant && !meta.types.is_void(t.target))
				}
				TypeKind::Alias(_) => false,
			};
			let tag = quote!($(if tagged => _,$[' ']));
			match payload {
				None => quote!($ty_path::$v),
				Some(sub) => {
					if meta.boxed_slot(*ty, variant) {
						let tmp = format!("__box_{}", *tmp_idx);
						*tmp_idx += 1;
						match sub.as_ref() {
							mir::Pattern::Wildcard => quote!($ty_path::$v($(&tag)_)),
							mir::Pattern::Bind(name, _) => {
								if bind(name) {
									unbox.push(
										quote!(let $(common::bind_local(name)) = $(&tmp).as_ref();),
									);
									quote!($ty_path::$v($(&tag)$tmp))
								} else {
									quote!($ty_path::$v($(&tag)_))
								}
							}
							_ => {
								let inner_p = lower_rust_pattern(
									meta, sub, bind, guards, unbox, tmp_idx,
								)?;
								guards.push(quote!(matches!($(&tmp).as_ref(), $inner_p)));
								quote!($ty_path::$v($(&tag)$tmp))
							}
						}
					} else {
						let inner_p = lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
						quote!($ty_path::$v($(&tag)$inner_p))
					}
				}
			}
		}
		mir::Pattern::Record { ty, fields, rest } => {
			let ty_path = meta.imported(*ty, "Ty");
			let mut parts = Vec::new();
			for (fname, sub) in fields {
				let rfield = Names::field(meta, *ty, fname.as_str());
				if meta.boxed_slot(*ty, fname) {
					let tmp = format!("__box_{}", *tmp_idx);
					*tmp_idx += 1;
					match sub {
						mir::Pattern::Wildcard => parts.push(quote!($rfield: _)),
						mir::Pattern::Bind(name, _) => {
							if bind(name) {
								unbox.push(
									quote!(let $(common::bind_local(name)) = $(&tmp).as_ref();),
								);
								parts.push(quote!($rfield: $tmp));
							} else {
								parts.push(quote!($rfield: _));
							}
						}
						_ => {
							let inner_p =
								lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
							guards.push(quote!(matches!($(&tmp).as_ref(), $inner_p)));
							parts.push(quote!($rfield: $tmp));
						}
					}
				} else {
					let inner_p = lower_rust_pattern(meta, sub, bind, guards, unbox, tmp_idx)?;
					parts.push(quote!($rfield: $inner_p));
				}
			}
			let need_dots = *rest || {
				matches!(&meta.types[*ty].kind, TypeKind::Native(n) if n.fields.len() > fields.len())
			};
			if need_dots {
				parts.push(quote!(..));
			}
			quote!($ty_path { $(for (i, p) in parts.into_iter().enumerate() => $(if i > 0 => ,$[' '])$p) })
		}
	})
}

pub(super) fn rust_match_branch(
	meta: &RustMeta,
	subject: Tokens,
	pat: &mir::Pattern,
	body: Tokens,
) -> Result<Tokens> {
	let mut guards = Vec::new();
	let mut unbox = Vec::new();
	let mut tmp_idx = 0usize;
	let body_str = body.to_string().unwrap_or_default();
	let rpat = lower_rust_pattern(
		meta,
		pat,
		&|name| {
			let local = common::bind_local(name);
			body_str
				.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
				.any(|w| w == local)
		},
		&mut guards,
		&mut unbox,
		&mut tmp_idx,
	)?;
	let irrefutable =
		guards.is_empty() && matches!(pat, mir::Pattern::Wildcard | mir::Pattern::Bind(..));
	let guard_tok = if guards.is_empty() {
		quote!()
	} else {
		quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
	};
	Ok(quote! {
		match $subject {
			$rpat$guard_tok => {
				$(for u in unbox => $u$['\r'])
				$body
			}
			$(if !irrefutable => _ => {})
		}
	})
}

pub(super) fn rust_match_test(
	meta: &RustMeta,
	subject: Tokens,
	pat: &mir::Pattern,
) -> Result<Tokens> {
	let mut guards = Vec::new();
	let mut unbox = Vec::new();
	let mut tmp_idx = 0usize;
	let rpat = lower_rust_pattern(meta, pat, &|_| false, &mut guards, &mut unbox, &mut tmp_idx)?;
	let guard_tok = if guards.is_empty() {
		quote!()
	} else {
		quote!($[' ']if $(for (i, g) in guards.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$g))
	};
	Ok(quote!(matches!($subject, $rpat$guard_tok)))
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::generator::render;
	use crate::specializer::expr::tests::{operations, schema};

	#[test]
	fn operations_in_rust() {
		let (types, reg) = schema();
		let meta = RustMeta::new(&types, &reg, None).unwrap();
		let lines = operations(&Elaborator::new(&types, &reg)).into_iter().map(|(name, e)| {
			let code = render(&lower(&meta, &e, false).unwrap()).unwrap();
			format!("{name}: {}", code.trim_end())
		});
		insta::assert_snapshot!(lines.collect::<Vec<_>>().join("\n"));
	}
}
