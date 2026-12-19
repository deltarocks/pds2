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
use super::requirements::{self, Bounds, Requirements};
use super::layout::Layout as _;
use crate::specializer::{IoRequirements, ts_narrowed, ts_size_context};
use crate::ast::{BinOp, FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Field, Type, TypeKind, TypeMap, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{
	CheckCx, Direction, LowerCx, Names, StructCodegen, CodeCx, NativeCx, TsCx, Registry, Scalar, TsDefault, Wire, repr_name,
	specialization_use,
};

type Tokens = js::Tokens;

struct TsMeta<'a> {
	raw_names: Rc<BTreeMap<TypeId, String>>,
	modules: Rc<Modules>,
	fields: Rc<BTreeMap<TypeId, naming::Scope>>,
	variants: Rc<BTreeMap<TypeId, naming::Scope>>,
	here: Vec<String>,
	types: &'a TypeMap,
	reg: &'a Registry,
	inlining: RefCell<BTreeSet<TypeId>>,
	wire: Wire,
	codecs: Rc<common::Codecs>,
	requirements: Rc<Requirements<'a, JavaScript>>,
	codec: Option<Rc<str>>,
}

impl<'a> TsMeta<'a> {
	fn new(types: &'a TypeMap, reg: &'a Registry) -> Result<Self> {
		let mut fields = BTreeMap::new();
		let mut variants = BTreeMap::new();
		for (id, def) in &types.0 {
			if let Some(truthy) = &def.ts_bool {
				let TypeKind::Native(n) = &def.kind else {
					bail!("ts_bool on {:?}, which is not a union", def.name);
				};
				reg.codegen_as::<TsDefault>(n)
					.with_context(|| format!("no TypeScript codegen for {:?}", def.name))?
					.check_ts_bool(types, n, truthy)
					.with_context(|| format!("in {:?}", def.name))?;
			}
			if def.mangle
				&& let TypeKind::Native(n) = &def.kind
				&& let Some(layout) = reg.layout_of(n)
			{
				let m = layout.members(n);
				if !m.fields.is_empty() {
					fields.insert(
						*id,
						naming::Scope::mangled(
							naming::Case::Snake,
							m.fields.iter().map(Ident::as_str),
						),
					);
				}
				if !m.variants.is_empty() {
					variants.insert(
						*id,
						naming::Scope::mangled(
							naming::Case::Snake,
							m.variants.iter().map(Ident::as_str),
						),
					);
				}
			}
		}
		let codecs = common::codecs::<TsDefault>(types, reg)?;
		let requirements = requirements::analyze::<TsDefault>(types, reg, &codecs)?;
		Ok(Self {
			raw_names: Rc::new(
				types
					.0
					.iter()
					.map(|(id, ty)| (*id, ty.name.readable_name()))
					.collect(),
			),
			modules: Rc::new(naming::raw_modules(types)?),
			fields: Rc::new(fields),
			variants: Rc::new(variants),
			here: vec![],
			types,
			reg,
			inlining: RefCell::default(),
			wire: Wire::Bytes,
			codecs: Rc::new(codecs),
			requirements: Rc::new(requirements),
			codec: None,
		})
	}
	fn at(&self, id: TypeId) -> Self {
		let path = self.modules.path(id);
		Self {
			raw_names: self.raw_names.clone(),
			modules: self.modules.clone(),
			fields: self.fields.clone(),
			variants: self.variants.clone(),
			here: path[..path.len() - 1]
				.iter()
				.map(|m| m.stem.clone())
				.collect(),
			types: self.types,
			reg: self.reg,
			inlining: RefCell::default(),
			wire: crate::mir::domain::wire(self.types, self.reg, id).unwrap_or(Wire::Bytes),
			codecs: self.codecs.clone(),
			requirements: self.requirements.clone(),
			codec: self.codec.clone(),
		}
	}
	fn requirements(&self, id: TypeId) -> Bounds<JavaScript> {
		self.requirements_in(id, self.codec.as_deref())
	}
	fn required_codec(&self, id: TypeId, codec: Option<&str>) -> Option<&Ident> {
		self.codecs.get(&id).and_then(|set| {
			codec
				.and_then(|c| set.iter().find(|s| s.as_str() == c))
				.or(set.first())
		})
	}
	fn requirements_in(&self, id: TypeId, codec: Option<&str>) -> Bounds<JavaScript> {
		let codec = self.required_codec(id, codec);
		let declared = |bound: &str| -> Tokens {
			quote!($(js::import(format!("{}pds_native.ts", self.up()), bound).into_type()))
		};
		self.requirements
			.of(id, codec.map(Ident::as_str), self, &declared)
	}
	fn io_type(&self, item: &str) -> Tokens {
		match self.reg.ts_io(self.wire).and_then(|io| io.namespace) {
			Some(namespace) => quote!($(Names::runtime_type(self, namespace)).$item),
			None => Names::runtime_type(self, item),
		}
	}
	fn with_codec(&self, id: TypeId, codec: Option<&str>) -> Self {
		Self {
			codec: codec.map(Rc::from),
			..self.at(id)
		}
	}
	fn codec_name(&self, id: TypeId, name: &str, codec: Option<&str>) -> String {
		match (codec, self.codecs.get(&id)) {
			(Some(codec), Some(set)) if !set.is_empty() => {
				let codec = match set.iter().any(|s| s.as_str() == codec) {
					true => codec,
					false => set[0].as_str(),
				};
				format!("{name}_{codec}")
			}
			_ => name.to_owned(),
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
		let codegen = self.reg.codegen_as::<TsDefault>(native)?;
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
	) -> Option<(&mir::NativeType, &dyn StructCodegen<JavaScript, TsDefault>)> {
		let TypeKind::Native(native) = &self.types[id].kind else {
			return None;
		};
		Some((native, self.reg.codegen_as::<TsDefault>(native)?))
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
		if let Value::UnionDescriminator(id) = value
			&& ty.is_valid()
		{
			if let Some(b) = self.types.ts_bool(ty, id.as_str()) {
				return quote!($(b.to_string()));
			}
			return quote!({ kind: $(quoted(Names::variant(self, ty, id.as_str()))) });
		}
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
			let text: String = b.iter().map(|b| if b { '1' } else { '0' }).collect();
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
		self.codec_fn(id, "serialize", None)
	}
	fn deserialize(&self, id: TypeId) -> Tokens {
		self.codec_fn(id, "deserialize", None)
	}
	fn size_of(&self, id: TypeId) -> Tokens {
		self.codec_fn(id, "size_of", None)
	}
	fn sized_in_context(&self, id: TypeId) -> bool {
		let codec = self.required_codec(id, self.codec.as_deref());
		self.requirements
			.has(id, codec.map(Ident::as_str), Direction::Size)
	}
	fn codec_fn(&self, id: TypeId, name: &str, codec: Option<&str>) -> Tokens {
		let name = self.codec_name(id, name, codec.or(self.codec.as_deref()));
		self.item(id, &name)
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
	fn nominal(&self, id: TypeId) -> bool {
		self.types.nominal(id).is_some()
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
	fn field(&self, owner: TypeId, name: &str) -> String {
		let mut id = owner;
		while id.is_valid()
			&& let TypeKind::Alias(t) = &self.types[id].kind
		{
			id = t.target;
		}
		self.fields
			.get(&id)
			.map_or_else(|| name.to_owned(), |s| s.get(name))
	}
	fn variant(&self, owner: TypeId, name: &str) -> String {
		let mut id = owner;
		while id.is_valid()
			&& let TypeKind::Alias(t) = &self.types[id].kind
		{
			id = t.target;
		}
		self.variants
			.get(&id)
			.map_or_else(|| name.to_owned(), |s| s.get(name))
	}
	fn arg(&self, _owner: TypeId, name: &str) -> String {
		common::arg_local(&Ident::new(name))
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

fn args_passing_list(meta: &TsMeta, input: &Type) -> Vec<Tokens> {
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

fn args_passing(meta: &TsMeta, input: &Type) -> Tokens {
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
			(Some(_), Construction::Literal(v)) if meta.types[*id].nominal => Ex::postfix(
				quote!(($(literal(meta.types, v, *id)) as $(Names::ty(meta, *id)))),
			),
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
				ts_pattern_parts(meta, quote!($subject.value), sub, conds, bindings)?;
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

fn ts_match_branch(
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

fn ts_match_test(meta: &TsMeta, subject: Tokens, pat: &mir::Pattern) -> Result<Tokens> {
	let mut conds = Vec::new();
	let mut bindings = Vec::new();
	ts_pattern_parts(meta, subject, pat, &mut conds, &mut bindings)?;
	if conds.is_empty() {
		Ok(quote!(true))
	} else {
		Ok(quote!($(for (i, c) in conds.into_iter().enumerate() => $(if i > 0 => $[' ']&&$[' '])$c)))
	}
}

pub fn generator(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	common::check_nominals(input)?;
	let root = TsMeta::new(input, reg)?;
	let virtuals_used = common::virtuals_used(input);
	let elab = Elaborator::new(input, reg);
	let elaborated = common::elaborate(&elab)?;
	for def in input.0.values() {
		for e in def.exprs() {
			if !matches!(e, Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_)) {
				lower(&root, e, true).with_context(|| format!("in {:?}", def.name))?;
			}
		}
	}

	for (id, ty) in &input.0 {
		let meta = root.at(*id);
		let has_args = !ty.params.is_empty();
		let param_ty = |par: TypeId| -> Tokens {
			if par.is_valid() {
				Names::ty(&meta, par)
			} else {
				quote!(number)
			}
		};
		let args_struct = quote!();
		let args_param = || -> Tokens {
			if !has_args {
				return quote!();
			}
			let params: Vec<Tokens> = ty
				.params
				.iter()
				.map(|(name, par)| quote!($(common::arg_local(name)): $(param_ty(*par))))
				.collect();
			quote!($(for p in params join(, ) => $p))
		};
		let body: Tokens = match &ty.kind {
			TypeKind::Alias(target) => {
				let de_args: Vec<Tokens> = std::iter::once(quote!(input))
					.chain(args_passing_list(&meta, target))
					.collect();
				let extra = args_param();
				let brand = ty.nominal.then(|| ty.name.readable_name());
				let declaration = quote! {
					export type Ty = $(Names::ty(&meta, target.target))$(for b in &brand => $[' ']& { readonly __brand: $(quoted(b.as_str())) });
				};
				let functions = |meta: &TsMeta, suffix: &str| -> Tokens {
					let bounds = meta.requirements(*id);
					let pinput = &ts_narrowed(meta.io_type("Input"), &bounds.input);
					let poutput = &ts_narrowed(meta.io_type("Output"), &bounds.output);
					quote! {
						export function serialize$suffix(_0: Ty, output: $poutput): void {
							$(Names::serialize(meta, target.target))(_0, output);
						}

						export function deserialize$suffix(input: $pinput$(if !extra.is_empty() => , $(&extra))): Ty {
							return $(layout::call(Names::deserialize(meta, target.target), de_args.clone()))$(if ty.nominal => $[' ']as Ty);
						}

						export function size_of$suffix(_0: Ty$(ts_size_context(&bounds.size))): number {
							return $(Names::sized(meta, target.target, quote!(_0)));
						}
					}
				};
				let set: Vec<&str> = meta
					.codecs
					.get(id)
					.into_iter()
					.flatten()
					.map(Ident::as_str)
					.collect();
				let coded = !common::supported_codecs::<TsDefault>(input, reg, *id).is_empty();
				let mut parts = vec![declaration];
				if !coded {
					parts.push(functions(&meta, ""));
				}
				for codec in &set {
					parts.push(functions(
						&meta.with_codec(*id, Some(codec)),
						&format!("_{codec}"),
					));
				}
				if let [codec] = *set {
					parts.push(plain_names(codec));
				}
				layout::paragraphs(parts)
			}
			TypeKind::Native(native) => match &native.specializer {
				Some((specializer, variant)) => {
					let Some(codegen) = reg.codegen_as::<TsDefault>(native) else {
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
					let with = |meta: &TsMeta,
					            run: &dyn Fn(&TsCx) -> Result<Tokens>|
					 -> Result<Tokens> {
						let bounds = &meta.requirements(*id);
						run(&TsCx {
							requirements: IoRequirements {
								input: &bounds.input,
								output: &bounds.output,
								size: &bounds.size,
							},
							core: NativeCx {
								id: *id,
								variant,
								native,
								params: &ty.params,
								names: meta,
								types: input,
								elab: &elab,
								lower: &|e, from_locals| lower(meta, e, from_locals),
								match_branch: &|subject, pat, body| {
									ts_match_branch(meta, subject, pat, body)
								},
								match_test: &|subject, pat| ts_match_test(meta, subject, pat),
							},
							code: CodeCx {
								args_struct: &args_struct_gen,
								args_param: &args_param,
								pass_args: &pass_args,
								exprs: elaborated.exprs(*id),
								cast_to: elaborated.cast_to(*id),
								virtual_used: &virtual_used,
								read: &|v, from_locals| {
									read_or_const_reference(meta, from_locals, v, TypeId::default())
								},
							},
						})
					};
					let functions = reg.functions_as::<TsDefault>(native);
					if functions.is_empty() {
						with(&meta, &|ctx| codegen.generate(ctx))
							.with_context(|| format!("typescript codegen for {:?}", ty.name))?
					} else {
						let set: Vec<&str> = meta
							.codecs
							.get(id)
							.into_iter()
							.flatten()
							.map(Ident::as_str)
							.collect();
						let mut parts = vec![
							with(&meta, &|ctx| codegen.declare(ctx))
								.with_context(|| format!("declaration of {:?}", ty.name))?,
						];
						for codec in &set {
							let (_, of_codec) = functions
								.iter()
								.find(|(name, _)| name == codec)
								.with_context(|| format!("{:?} has no codec {codec}", ty.name))?;
							parts.push(
								with(&meta.with_codec(*id, Some(codec)), &|ctx| {
									of_codec.functions(ctx)
								})
								.with_context(|| format!("{codec} functions of {:?}", ty.name))?,
							);
						}
						if let [codec] = *set {
							parts.push(plain_names(codec));
						}
						layout::paragraphs(parts)
					}
				}
				None if native.is_error => quote!(export type Ty = unknown;),
				None if !meta.codecs.contains_key(id) => {
					let module = quoted(format!("{}pds_native.ts", meta.up()));
					quote!(export type Ty = ReturnType<typeof import($module).$(meta.name_str(*id)).deserialize>;)
				}
				None => {
					let native_import =
						&js::import(format!("{}pds_native.ts", meta.up()), meta.name_str(*id));
					quote! {
						export type Ty = ReturnType<typeof $native_import.deserialize>;
						export const serialize = $native_import.serialize;
						export const deserialize = $native_import.deserialize;
						export const size_of = $native_import.size_of;
						$(for codec in meta.codecs.get(id).into_iter().flatten() join($['\r']) =>
							export {
								deserialize as deserialize_$(codec.as_str()),
								serialize as serialize_$(codec.as_str()),
								size_of as size_of_$(codec.as_str()),
							};
						)
					}
				}
			},
		};
		output.insert(
			root.modules.file(*id, "ts").into(),
			super::render(&body).expect("formatting should succeed"),
		);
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

fn plain_names(codec: &str) -> Tokens {
	quote! {
		export {
			deserialize_$codec as deserialize,
			serialize_$codec as serialize,
			size_of_$codec as size_of,
		};
	}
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

pub(crate) fn test_file(
	input: &TypeMap,
	reg: &Registry,
	tests: &[mir::test::Test],
) -> Result<Tokens> {
	let root = &TsMeta::new(input, reg)?;
	let elab = Elaborator::new(input, reg);
	let lower_value = |e: &Expr| lower(root, e, false);
	let requirement = |id: TypeId, codec: Option<&str>, direction| {
		let bounds = root.requirements_in(id, codec);
		let list = match direction {
			crate::specializer::Direction::Input => bounds.input,
			crate::specializer::Direction::Output => bounds.output,
			crate::specializer::Direction::Size => bounds.size,
		};
		list.first().map(JavaScript::text)
	};
	let assert_equals = &quote!($(js::import("@std/assert", "assertEquals")));
	let mut fns = Vec::new();
	let mut names = BTreeSet::new();
	for test in tests {
		let mut name = test.name();
		let mut n = 2;
		while !names.insert(name.clone()) {
			name = format!("{} {n}", test.name());
			n += 1;
		}
		let mut body: Vec<Tokens> = Vec::new();
		let mut seen = BTreeSet::new();
		for outcome in mir::test::evaluate(input, reg, test)? {
			let label = outcome.label.as_str();
			let cx = CheckCx {
				requirement: &requirement,
				repr: &repr_name::<TsDefault>(),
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
		fns.push(quote! {
			Deno.test($(quoted(&name)), () => {
				$(for b in body join ($['\r']) => $b)
			});
		});
	}
	Ok(layout::paragraphs(fns))
}
