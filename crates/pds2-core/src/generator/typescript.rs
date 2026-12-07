use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use crate::lang::{JavaScript, js};
use anyhow::{Context as _, Result, anyhow, bail};
use genco::prelude::*;

use std::rc::Rc;

use super::GeneratorOutput;
use super::common::{self, sanitize, scalar_of};
use super::layout;
use super::naming::{self, Modules};
use crate::ast::{BinOp, FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Field, Type, TypeKind, TypeMap, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{
	CheckCx, LowerCx, Names, NativeCodegen, NativeCodegenCtx, Registry, Scalar, specialization_use,
};

type Tokens = js::Tokens;

struct TsMeta<'a> {
	raw_names: Rc<BTreeMap<TypeId, String>>,
	modules: Rc<Modules>,
	here: Vec<String>,
	types: &'a TypeMap,
	reg: &'a Registry,
	inlining: RefCell<BTreeSet<TypeId>>,
}

impl<'a> TsMeta<'a> {
	fn new(types: &'a TypeMap, reg: &'a Registry) -> Result<Self> {
		Ok(Self {
			raw_names: Rc::new(
				types
					.0
					.iter()
					.map(|(id, ty)| (*id, ty.name.readable_name()))
					.collect(),
			),
			modules: Rc::new(naming::raw_modules(types)?),
			here: vec![],
			types,
			reg,
			inlining: RefCell::default(),
		})
	}
	fn at(&self, id: TypeId) -> Self {
		let path = self.modules.path(id);
		Self {
			raw_names: self.raw_names.clone(),
			modules: self.modules.clone(),
			here: path[..path.len() - 1]
				.iter()
				.map(|m| m.stem.clone())
				.collect(),
			types: self.types,
			reg: self.reg,
			inlining: RefCell::default(),
		}
	}
	fn up(&self) -> String {
		"../".repeat(self.here.len() + 1)
	}
	fn name_str(&self, id: TypeId) -> String {
		assert!(id.is_valid());
		format!("pds_{}", self.raw_names[&id])
	}
	fn module(&self, id: TypeId) -> js::Import {
		let path = self.modules.path(id);
		let (dir, file) = path.split_at(path.len() - 1);
		let here: Vec<&str> = self.here.iter().map(String::as_str).collect();
		let dir: Vec<&str> = dir.iter().map(|m| m.stem.as_str()).collect();
		let (up, rest) = naming::relative(&here, &dir);
		let prefix = if up == 0 {
			"./".to_owned()
		} else {
			"../".repeat(up)
		};
		let target = rest
			.into_iter()
			.chain([file[0].stem.as_str()])
			.collect::<Vec<_>>()
			.join("/");
		let alias = std::iter::once("pds")
			.chain(path.iter().map(|m| m.ident.as_str()))
			.collect::<Vec<_>>()
			.join("$");
		js::import(format!("{prefix}{target}.ts"), alias).into_wildcard()
	}
	fn item(&self, id: TypeId, item: impl Into<String>) -> Tokens {
		let module = self.module(id);
		let item = item.into();
		quote!($module.$item)
	}
	fn inline_ty(&self, id: TypeId) -> Option<Tokens> {
		let TypeKind::Native(native) = &self.types[id].kind else {
			return None;
		};
		let codegen = self.reg.codegen_of::<JavaScript>(native)?;
		if !self.inlining.borrow_mut().insert(id) {
			return None;
		}
		let ty = codegen.inline_ty(id, native, self);
		self.inlining.borrow_mut().remove(&id);
		ty
	}
	fn native_codegen(
		&self,
		id: TypeId,
	) -> Option<(&mir::NativeType, &dyn NativeCodegen<JavaScript>)> {
		let TypeKind::Native(native) = &self.types[id].kind else {
			return None;
		};
		Some((native, self.reg.codegen_of::<JavaScript>(native)?))
	}
	fn nullable(&self, id: TypeId) -> bool {
		match &self.types[id].kind {
			TypeKind::Alias(t) => self.nullable(t.target),
			_ => {
				self.types.is_void(id)
					|| self.native_codegen(id).is_some_and(|(n, c)| c.nullable(n))
			}
		}
	}
	fn literal(&self, value: &Value, ty: TypeId) -> Tokens {
		literal(self.types, value, ty)
	}
}

pub(crate) fn literal(types: &TypeMap, value: &Value, ty: TypeId) -> Tokens {
	let scalar = ty.is_valid().then(|| scalar_of(types, ty)).flatten();
	let wide = matches!(scalar, Some(Scalar::I64 | Scalar::U64));
	let bytes = |b: &[u8]| {
		let items = b.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
		quote!(new Uint8Array([$items]))
	};
	let int = |n: String| -> Tokens {
		if wide {
			quote!($(format!("{n}n")))
		} else {
			quote!($n)
		}
	};
	match value {
		Value::Signed(n) => int(n.to_string()),
		Value::Unsigned(n) => int(n.to_string()),
		Value::Bool(b) => quote!($(b.to_string())),
		Value::Float(f) => quote!($(format!("{f:?}"))),
		Value::Bytes(b) => bytes(b),
		Value::Bits(b) => {
			let text: String = b.iter().map(|b| if *b { '1' } else { '0' }).collect();
			quote!($(quoted(text)))
		}
		Value::Nibbles(n) => {
			let text: String = n.iter().map(|d| format!("{d:x}")).collect();
			quote!($(quoted(text)))
		}
		Value::String(s) if scalar == Some(Scalar::Bytes) => bytes(s.as_bytes()),
		Value::String(s) => quote!($(quoted(s.as_str()))),
		Value::UnionDescriminator(id) => {
			quote!({ kind: $(quoted(sanitize(id.as_str()))) })
		}
	}
}

impl Names<JavaScript> for TsMeta<'_> {
	fn ty(&self, id: TypeId) -> Tokens {
		self.inline_ty(id).unwrap_or_else(|| {
			let module = self.module(id).into_type();
			quote!($module.Ty)
		})
	}
	fn serialize(&self, id: TypeId) -> Tokens {
		self.item(id, "serialize")
	}
	fn deserialize(&self, id: TypeId) -> Tokens {
		self.item(id, "deserialize")
	}
	fn size_of(&self, id: TypeId) -> Tokens {
		self.item(id, "size_of")
	}
	fn boxed(&self, owner: TypeId, slot: &Ident) -> bool {
		self.native_codegen(owner).is_some_and(|(n, c)| {
			c.wraps_nullable(n, slot)
				&& specialization_use(n, slot.as_str()).is_some_and(|u| self.nullable(u.target))
		})
	}
	fn slot_ty(&self, owner: TypeId, slot: &Ident, target: TypeId) -> Tokens {
		let ty = Names::ty(self, target);
		if self.boxed(owner, slot) {
			quote!({ value: $ty })
		} else {
			ty
		}
	}
	fn slot_new(&self, owner: TypeId, slot: &Ident, value: Tokens) -> Tokens {
		if self.boxed(owner, slot) {
			quote!({ value: $value })
		} else {
			value
		}
	}
	fn scalar(&self, id: TypeId) -> Option<Scalar> {
		scalar_of(self.types, id)
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		TsMeta::item(self, id, name)
	}
	fn runtime(&self, item: &str) -> Tokens {
		quote!($(js::import(format!("{}pds.ts", self.up()), item)))
	}
	fn runtime_type(&self, item: &str) -> Tokens {
		quote!($(js::import(format!("{}pds.ts", self.up()), item).into_type()))
	}
}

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
	let mut expr: Tokens = quote!(_0);
	for (i, item) in input.0.iter().enumerate() {
		expr = match &item.segment {
			FieldRefSegment::Arg(name) => quote!(args.$(name.as_str())),
			FieldRefSegment::Down { to, .. } => {
				if i == 0 && from_locals {
					quote!($(common::local(to)))
				} else {
					quote!($expr.$(to.as_str()))
				}
			}
			FieldRefSegment::Virtual(name) => {
				let f = meta.item(item.from.get(), format!("virtual_{}", name.as_str()));
				quote!($f($expr))
			}
		};
	}
	expr
}

fn read_or_const_reference(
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
		(true, true) => wrap(to, x),
		(false, true) => wrap(to, Ex::postfix(quote!(BigInt($(x.t))))),
		(true, false) => wrap(to, Ex::postfix(quote!(Number(BigInt.asIntN(32, $(x.t)))))),
		(false, false) => wrap(to, x),
	}
}

fn args_passing(meta: &TsMeta, input: &Type) -> Tokens {
	let params = &meta.types[input.target].params;
	let args: Vec<Tokens> = input
		.args
		.iter()
		.map(|(name, field)| {
			let param = params
				.iter()
				.find(|(n, _)| n == name)
				.map(|(_, t)| *t)
				.unwrap_or_default();
			layout::field(
				name.as_str(),
				read_or_const_reference(meta, true, field, param),
			)
		})
		.collect();
	layout::record(quote!(), args)
}

fn native_codegen<'m>(
	meta: &TsMeta<'m>,
	id: TypeId,
) -> Result<(&'m mir::NativeType, &'m dyn NativeCodegen<JavaScript>)> {
	let TypeKind::Native(n) = &meta.types[id].kind else {
		bail!("{} is not a native", meta.name_str(id));
	};
	let (spec, _) = n
		.specializer
		.as_ref()
		.ok_or_else(|| anyhow!("{} has no specializer", meta.name_str(id)))?;
	let codegen = meta
		.reg
		.codegen_of::<JavaScript>(n)
		.ok_or_else(|| anyhow!("no typescript codegen for specializer {spec:?}"))?;
	Ok((n, codegen))
}

fn lower(meta: &TsMeta, expr: &Expr, from_locals: bool) -> Result<Tokens> {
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
		Expr::Call(f, _) => bail!("{f:?}(...) was not evaluated"),
		Expr::Typed(..) => bail!("typed expression was not elaborated"),
		Expr::List(items) => {
			let items = items.iter().map(rec).collect::<Result<Vec<_>>>()?;
			Ex::postfix(layout::array("[", items))
		}
		Expr::Construct(id, _) if meta.types.is_void(*id) => Ex::postfix(quote!(null)),
		Expr::Construct(id, c) => match (scalar_of(meta.types, *id), c) {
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
			let from = elab.resolve(from);
			let numeric = |t: TypeId| scalar_of(meta.types, t).filter(|s| s.is_number());
			match (numeric(from), numeric(*to)) {
				(Some(f), Some(t)) => numeric_cast(f, t, sub(e)?),
				_ => {
					let (n, codegen) = native_codegen(meta, from)?;
					Ex::postfix(codegen.cast(&cx, from, n, rec(e)?, *to)?)
				}
			}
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
					BinOp::Mul | BinOp::Div => (Prec::Product, Prec::Unary),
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
	})
}

pub fn generator(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	let root = TsMeta::new(input, reg)?;
	let virtuals_used = common::virtuals_used(input);
	let elab = Elaborator::new(input, reg);
	let elaborated = common::elaborate(&elab)?;
	for def in input.0.values() {
		for e in def.exprs() {
			if !matches!(e, Expr::Field(_) | Expr::Const(_)) {
				lower(&root, e, true).with_context(|| format!("in {:?}", def.name))?;
			}
		}
	}

	for (id, ty) in &input.0 {
		let meta = root.at(*id);
		let pinput = &Names::runtime_type(&meta, "Input");
		let poutput = &Names::runtime_type(&meta, "Output");
		let has_args = !ty.params.is_empty();
		let param_ty = |par: TypeId| -> Tokens {
			if par.is_valid() {
				Names::ty(&meta, par)
			} else {
				quote!(number)
			}
		};
		let args_struct = if has_args {
			quote! {
				export type Args = {
					$(for (name, par) in ty.params.iter() join($['\r']) => $(name.as_str()): $(param_ty(*par));)
				};
			}
		} else {
			quote!()
		};
		let args_param = || -> Tokens {
			if has_args {
				quote!(args: Args)
			} else {
				quote!()
			}
		};
		let body: Tokens = match &ty.kind {
			TypeKind::Alias(target) => {
				let de_args = std::iter::once(quote!(input))
					.chain(
						(!input[target.target].params.is_empty())
							.then(|| args_passing(&meta, target)),
					)
					.collect();
				quote! {
					export type Ty = $(Names::ty(&meta, target.target));

					export function serialize(_0: Ty, output: $poutput): void {
						$(meta.item(target.target, "serialize"))(_0, output);
					}

					export function deserialize(input: $pinput): Ty {
						return $(layout::call(meta.item(target.target, "deserialize"), de_args));
					}

					export function size_of(_0: Ty): number {
						return $(meta.item(target.target, "size_of"))(_0);
					}
				}
			}
			TypeKind::Native(native) => match &native.specializer {
				Some((specializer, variant)) => {
					let resolve = |n: &str| {
						meta.raw_names
							.iter()
							.find(|(_, v)| v.as_str() == n)
							.map(|(k, _)| *k)
					};
					if crate::mir::domain::wire(input, reg, *id)
						== Some(crate::specializer::Wire::Bits)
					{
						anyhow::bail!(
							"{} reads and writes bits, TypeScript has no bits runtime",
							input[*id].name.readable_name()
						);
					}
					let Some(codegen) = reg.codegen_of::<JavaScript>(native) else {
						anyhow::bail!("no typescript codegen for specializer {specializer:?}");
					};
					let args_struct_gen = || args_struct.clone();
					let pass_args = |u: &Type| -> Tokens {
						if input[u.target].params.is_empty() {
							quote!()
						} else {
							args_passing(&meta, u)
						}
					};
					let virtual_used =
						|name: &str| virtuals_used.contains(&(*id, Ident::new(name)));
					codegen
						.generate(&NativeCodegenCtx {
							id: *id,
							variant,
							native,
							params: &ty.params,
							names: &meta,
							resolve: &resolve,
							args_struct: &args_struct_gen,
							args_param: &args_param,
							pass_args: &pass_args,
							types: input,
							elab: &elab,
							exprs: elaborated.exprs(*id),
							cast_to: elaborated.cast_to(*id),
							virtual_used: &virtual_used,
							read: &|v, from_locals| {
								read_or_const_reference(&meta, from_locals, v, TypeId::default())
							},
							operand: &|v, from_locals| {
								read_or_const_reference(&meta, from_locals, v, TypeId::default())
							},
							lower: &|e, from_locals| lower(&meta, e, from_locals),
							view: false,
							take: false,
							type_name: None,
							declared: &Default::default(),
							move_only: false,
							wire: crate::specializer::Wire::Bytes,
						})
						.with_context(|| format!("typescript codegen for {:?}", ty.name))?
				}
				None => {
					let native_import =
						&js::import(format!("{}pds_native.ts", meta.up()), meta.name_str(*id));
					quote! {
						export type Ty = ReturnType<typeof $native_import.deserialize>;
						export const serialize = $native_import.serialize;
						export const deserialize = $native_import.deserialize;
						export const size_of = $native_import.size_of;
					}
				}
			},
		};
		output.insert(
			root.modules.file(*id, "ts").into(),
			super::render(&body).expect("formatting should succeed"),
		);
	}

	if let Some(tests) = test_file(&root, input, reg)? {
		let file = std::path::PathBuf::from("tests.test.ts");
		if output.contains_key(&file) {
			bail!("tests.test.ts is taken by a module, rename the type that generates it");
		}
		output.insert(file, super::render(&tests)?);
	}

	for (path, children) in root.modules.dirs(input.0.keys().copied()) {
		let exports = children.iter().map(|(m, is_dir)| {
			let file = if *is_dir {
				format!("./{}/mod.ts", m.stem)
			} else {
				format!("./{}.ts", m.stem)
			};
			quote!(export * as $(&m.ident) from $(quoted(file));)
		});
		let index: Tokens = quote!($(for e in exports join($['\r']) => $e));
		let stems: Vec<&str> = path.iter().map(|m| m.stem.as_str()).collect();
		let file = if stems.is_empty() {
			"mod.ts".to_owned()
		} else {
			format!("{}/mod.ts", stems.join("/"))
		};
		output.insert(
			file.into(),
			super::render(&index).expect("formatting should succeed"),
		);
	}
	Ok(())
}

fn test_value(meta: &TsMeta, e: &Expr) -> Result<Tokens> {
	Ok(match e {
		Expr::Const(Value::Bytes(b)) => {
			let bytes: Vec<String> = b.iter().map(|b| format!("{b:#04x}")).collect();
			quote!(new Uint8Array([$(bytes.join(", "))]))
		}
		Expr::Const(Value::String(s)) => quote!($(quoted(s.as_str()))),
		Expr::Const(Value::Bool(b)) => quote!($(b.to_string())),
		Expr::Const(v) => bail!("{v:?} has no type, cast one side of the check"),
		e => lower(meta, e, false)?,
	})
}

fn test_file(root: &TsMeta, input: &TypeMap, reg: &Registry) -> Result<Option<Tokens>> {
	if input.1.is_empty() {
		return Ok(None);
	}
	let elab = Elaborator::new(input, reg);
	let lower_value = |e: &Expr| lower(root, e, false);
	let assert_equals = &quote!($(js::import("@std/assert", "assertEquals")));
	let mut tests = Vec::new();
	for test in &input.1 {
		let mut body: Vec<Tokens> = Vec::new();
		let mut seen = BTreeSet::new();
		for outcome in mir::test::evaluate(input, reg, test)? {
			let label = outcome.label.as_str();
			let cx = CheckCx {
				elab: &elab,
				names: root,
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
					.ts_check(&cx, call)
					.with_context(|| format!("test({}) {label}: {}", test.name(), call.callee))?
				else {
					continue;
				};
				body.push(check);
			}
			if let mir::test::Verdict::Equal { actual, expected } = &outcome.verdict {
				let actual = test_value(root, actual)?;
				let expected = test_value(root, expected)?;
				body.push(quote!($assert_equals($actual, $expected, $(quoted(label)));));
			}
		}
		tests.push(quote! {
			Deno.test($(quoted(test.name())), () => {
				$(for b in body join ($['\r']) => $b)
			});
		});
	}
	Ok(Some(layout::paragraphs(tests)))
}
