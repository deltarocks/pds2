use std::cell::RefCell;

use anyhow::{Context as _, Result, anyhow, bail, ensure};

use super::{Function, Registry, Scalar};
use crate::ast::{self, BinOp, Ident};
use crate::generator::common::{sanitize, scalar_of};
use crate::hir::TypeId;
use crate::mir::{self, Construction, Expr, Operation, TypeKind, TypeMap, Value};
use crate::struct_ir::{self, resolve_struct_ir};

pub trait ValueModel {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		bail!("{} can't be written as {}", cx.name(id), describe(value))
	}
	fn casts(&self, _cx: &Elaborator, _id: TypeId, _native: &mir::NativeType) -> Vec<TypeId> {
		vec![]
	}
	fn exprs(&self, _cx: &Elaborator, _id: TypeId, _native: &mir::NativeType) -> Vec<Expr> {
		vec![]
	}
	fn literal(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Expr> {
		cx.construction_literal(c)
	}
	fn variant(&self, _native: &mir::NativeType, _name: &Ident) -> Option<(Ident, TypeId)> {
		None
	}
	fn kept_tag(&self, _native: &mir::NativeType, _variant: &Ident) -> Option<TypeId> {
		None
	}
	/// If this native transparently wraps a single inner type (e.g. `bits`, `padded`),
	/// return that inner `TypeId` so pattern matching sees through it.
	fn unwrap_type(&self, _cx: &Elaborator, _id: TypeId, _native: &mir::NativeType) -> Option<TypeId> {
		None
	}
}

pub fn source(e: &Expr) -> Result<ast::Value> {
	let name = |n: &str| ast::Value::Item(ast::Item::simple_builder(n).build());
	Ok(match e {
		Expr::Const(Value::Signed(n)) => ast::Value::Int(*n),
		Expr::Const(Value::Unsigned(n)) => {
			ast::Value::Int(i128::try_from(*n).map_err(|_| anyhow!("{n} is too large to write"))?)
		}
		Expr::Const(Value::Float(f)) => {
			ensure!(f.is_finite(), "{f} can't be written");
			ast::Value::Float(ast::Float(*f))
		}
		Expr::Const(Value::Bool(b)) => name(if *b { "true" } else { "false" }),
		Expr::Const(Value::String(s)) => ast::Value::String {
			string: s.clone(),
			is_block: false,
		},
		Expr::Const(Value::Bytes(b)) => ast::Value::Bytes(b.clone()),
		Expr::Const(Value::Bits(b)) => ast::Value::Bits(b.clone()),
		Expr::Const(Value::Nibbles(n)) => ast::Value::Nibbles(n.clone()),
		Expr::Const(Value::UnionDescriminator(n)) => name(n.as_str()),
		Expr::Record(fields) => ast::Value::Record(
			fields
				.iter()
				.map(|(n, e)| Ok((n.clone(), source(e)?)))
				.collect::<Result<_>>()?,
		),
		Expr::List(items) => ast::Value::List(items.iter().map(source).collect::<Result<_>>()?),
		e => bail!("{} is not a literal", describe(e)),
	})
}

pub fn wrapped(reg: &Registry, native: &mir::NativeType) -> Option<TypeId> {
	reg.struct_lowering_of(native).filter(|l| l.casts_from_value())?;
	super::specialization_use(native, super::VALUE).map(|t| t.target)
}

impl Scalar {
	pub fn literal(&self, value: &Value) -> Option<Value> {
		if let (Scalar::Bytes, Some(bytes)) = (self, value.bytes()) {
			return Some(Value::Bytes(bytes));
		}
		self.accepts(value).then(|| value.clone())
	}

	fn accepts(&self, value: &Value) -> bool {
		match (self, value) {
			(Scalar::Bool, v) => matches!(v, Value::Bool(_)),
			(Scalar::String | Scalar::Bytes, v) => matches!(v, Value::String(_)),
			(Scalar::F32 | Scalar::F64, v) => {
				matches!(v, Value::Signed(_) | Value::Unsigned(_) | Value::Float(_))
			}
			(s, Value::Signed(n)) => s.range().contains(n),
			(s, Value::Unsigned(n)) => i128::try_from(*n).is_ok_and(|n| s.range().contains(&n)),
			_ => false,
		}
	}

	fn range(self) -> std::ops::RangeInclusive<i128> {
		match self {
			Scalar::I8 => i8::MIN.into()..=i8::MAX.into(),
			Scalar::U8 => 0..=u8::MAX.into(),
			Scalar::I16 => i16::MIN.into()..=i16::MAX.into(),
			Scalar::U16 => 0..=u16::MAX.into(),
			Scalar::I32 => i32::MIN.into()..=i32::MAX.into(),
			Scalar::U32 => 0..=u32::MAX.into(),
			Scalar::I64 => i64::MIN.into()..=i64::MAX.into(),
			Scalar::U64 => 0..=u64::MAX.into(),
			_ => i128::MIN..=i128::MAX,
		}
	}
}

pub const CONCAT: &str = "..";

impl Function for Operation {
	fn call(&self, cx: &Elaborator, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let name = self.name();
		let given = |e: &Expr| {
			let e = cx.elaborate(e.clone())?;
			let ty = e
				.ty()
				.ok_or_else(|| anyhow!("{name}(...) needs a typed value"))?;
			Ok::<_, anyhow::Error>((e, ty))
		};
		let numbers = |what: &str, fits: fn(Scalar) -> bool| {
			let [first, rest @ ..] = args else {
				bail!("{name}(...) needs a value");
			};
			let (first, ty) = given(first)?;
			ensure!(
				cx.types.nominal(ty).is_none() && cx.numeric(ty).is_some_and(fits),
				"{name}(...) takes a {what}, got {}",
				cx.name(ty)
			);
			let mut args = vec![first];
			for e in rest {
				args.push(cx.coerce(e.clone(), ty)?);
			}
			Ok(Some(Expr::Op(*self, args, ty)))
		};
		match (self, args) {
			(Self::Floor | Self::Ceil | Self::Round | Self::Sqrt, [_]) => {
				numbers("float", Scalar::is_float)
			}
			(Self::Abs, [_]) => numbers("signed number", |s| s.is_float() || s.range().contains(&-1)),
			(Self::Min | Self::Max, [_, _]) | (Self::Clamp, [_, _, _]) => {
				numbers("number", Scalar::is_number)
			}
			(Self::Strip, [text, prefix @ Expr::Const(Value::String(_))]) => {
				let (text, ty) = given(text)?;
				ensure!(cx.is_text(ty), "strip(...) takes a text");
				Ok(Some(Expr::Op(*self, vec![text, prefix.clone()], ty)))
			}
			(Self::Size, [value]) => {
				let (value, of) = given(value)?;
				let list = matches!(
					resolve_struct_ir(cx.types, cx.reg, of).ty,
					struct_ir::Type::Seq { .. }
				);
				ensure!(
					list || cx.is_text(of),
					"size(...) takes a list or a text, got {}",
					cx.name(of)
				);
				let Some(ty) = ty else {
					return Ok(None);
				};
				ensure!(
					cx.types.nominal(ty).is_none() && cx.numeric(ty).is_some(),
					"size(...) is a number, not {}",
					cx.name(ty)
				);
				Ok(Some(Expr::Op(*self, vec![value], ty)))
			}
			(Self::Concat, _) => cx.concat(args, ty),
			_ => bail!("{name}(...) can't take these {} values", args.len()),
		}
	}
}

pub fn describe(e: &Expr) -> String {
	match e {
		Expr::Const(v) | Expr::Construct(_, Construction::Literal(v)) => format!("{v:?}"),
		Expr::Record(_) => "a record".to_owned(),
		Expr::List(_) => "a list".to_owned(),
		e => format!("{e:?}"),
	}
}

pub fn value_eq(a: &Value, b: &Value) -> bool {
	a.val_eq(b)
}

#[derive(Debug, Clone)]
pub struct Traced {
	pub callee: mir::Callee,
	pub args: Vec<Expr>,
	pub ty: Option<TypeId>,
	pub result: std::result::Result<Expr, String>,
	pub thrown: Option<Expr>,
}

pub trait LocalCalls {
	fn call(&self, name: &str, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>>;
}

pub struct Elaborator<'a> {
	pub types: &'a TypeMap,
	pub reg: &'a Registry,
	pub trace: Option<&'a RefCell<Vec<Traced>>>,
	pub local: Option<(&'a str, &'a dyn LocalCalls)>,
	/// the error the last `throw` read was given
	pub thrown: RefCell<Option<Expr>>,
	pub codecs: std::rc::Rc<crate::codec::eval::Known>,
}

impl<'a> Elaborator<'a> {
	pub fn new(types: &'a TypeMap, reg: &'a Registry) -> Self {
		Elaborator {
			types,
			reg,
			trace: None,
			local: None,
			thrown: RefCell::new(None),
			codecs: Default::default(),
		}
	}

	/// the failure of a native with an error of its `throws`, built from `fields`
	pub fn throw(
		&self,
		native: &mir::NativeType,
		error: &str,
		fields: Vec<(Ident, Expr)>,
	) -> anyhow::Error {
		let Some((_, id)) = native
			.throws
			.iter()
			.find(|(_, id)| self.types[*id].name.item.as_str() == error)
		else {
			return anyhow!("fails with {error}, which its native does not list in `throws`");
		};
		match self.build(*id, &Expr::Record(fields)) {
			Ok(value) => {
				let text = format!("thrown {}{}", self.name(*id), crate::mir::test::shown(self, &value));
				*self.thrown.borrow_mut() = Some(value);
				anyhow!(text)
			}
			Err(e) => e.context(format!("building {error}")),
		}
	}

	/// the failure of the runtime code with its error `name`, thrown as a value when the
	/// schema has that error
	pub fn throw_runtime(&self, name: &str) -> anyhow::Error {
		self.throw_runtime_with(name, vec![])
	}

	pub fn throw_runtime_with(&self, name: &str, fields: Vec<(&str, mir::Value)>) -> anyhow::Error {
		let fields = fields
			.into_iter()
			.map(|(n, v)| (Ident::new(n), Expr::Const(v)))
			.collect();
		let found = self.types.0.iter().find(|(_, def)| {
			def.name.item.as_str() == name
				&& matches!(&def.kind, mir::TypeKind::Native(n) if n.is_error && n.nested.is_empty())
		});
		if let Some((id, _)) = found
			&& let Ok(value) = self.build(*id, &Expr::Record(fields))
		{
			*self.thrown.borrow_mut() = Some(value);
			return anyhow!("thrown {name}");
		}
		anyhow!("fails with {name}")
	}

	/// a failure of compile-time evaluation that the runtime code reported: thrown as
	/// the value of its error
	pub fn runtime_failure(&self, e: anyhow::Error) -> anyhow::Error {
		let Some(runtime) = e.root_cause().downcast_ref::<pds_bytes_runtime::Error>() else {
			return e;
		};
		let debug = format!("{runtime:?}");
		let name = debug.split('(').next().unwrap_or_default().to_owned();
		let fields = match runtime {
			pds_bytes_runtime::Error::TrailingData(e) => {
				vec![("remaining", mir::Value::Unsigned(u128::from(e.remaining)))]
			}
			pds_bytes_runtime::Error::UnknownEnumValue(e) => {
				vec![("value", mir::Value::Signed(i128::from(e.value)))]
			}
			_ => vec![],
		};
		self.throw_runtime_with(&name, fields).context(format!("{e:#}"))
	}

	fn traced(
		&self,
		callee: &mir::Callee,
		args: &[Expr],
		ty: Option<TypeId>,
		result: &Result<Option<Expr>>,
	) {
		let result = match result {
			Ok(Some(e)) => Ok(e.clone()),
			Ok(None) => return,
			Err(e) => Err(format!("{e:#}")),
		};
		let thrown = self.thrown.borrow_mut().take().filter(|_| result.is_err());
		if let Some(trace) = self.trace {
			trace.borrow_mut().push(Traced {
				callee: callee.clone(),
				args: args.to_vec(),
				ty,
				result,
				thrown,
			});
		}
	}
}

impl Elaborator<'_> {
	pub fn resolve(&self, mut id: TypeId) -> TypeId {
		while let TypeKind::Alias(t) = &self.types[id].kind {
			id = t.target;
		}
		id
	}

	/// Resolve aliases and transparent single-value wrappers (such as `bits` / `padded`).
	pub fn unwrap_transparent(&self, mut id: TypeId) -> TypeId {
		loop {
			id = self.resolve(id);
			let Some((native, Some(model))) = self.native(id) else {
				return id;
			};
			match model.unwrap_type(self, id, native) {
				Some(inner) if inner != id => id = inner,
				_ => return id,
			}
		}
	}

	pub fn elaborate_pattern(
		&self,
		pat: mir::Pattern,
		ty: TypeId,
	) -> Result<(mir::Pattern, Vec<(Ident, TypeId)>)> {
		let mut bindings = Vec::new();
		let pat = self.elaborate_pat_inner(pat, ty, &mut bindings)?;
		Ok((pat, bindings))
	}

	fn elaborate_pat_inner(
		&self,
		pat: mir::Pattern,
		ty: TypeId,
		bindings: &mut Vec<(Ident, TypeId)>,
	) -> Result<mir::Pattern> {
		let unwrapped = self.unwrap_transparent(ty);
		match pat {
			mir::Pattern::Wildcard => Ok(mir::Pattern::Wildcard),
			mir::Pattern::Bind(name, _) => {
				let ty = self.types.nominal(ty).unwrap_or(unwrapped);
				bindings.push((name.clone(), ty));
				Ok(mir::Pattern::Bind(name, ty))
			}
			mir::Pattern::At(name, _, inner) => {
				bindings.push((name.clone(), unwrapped));
				let inner = self.elaborate_pat_inner(*inner, unwrapped, bindings)?;
				Ok(mir::Pattern::At(name, unwrapped, Box::new(inner)))
			}
			mir::Pattern::Lit(e) => Ok(mir::Pattern::Lit(e)),
			mir::Pattern::Variant {
				ty: _,
				variant,
				payload,
			} => {
				let (v_name, v_ty) = self.lookup_variant(unwrapped, &variant)?;
				let payload = match payload {
					Some(p) => {
						ensure!(
							!self.types.is_void(v_ty),
							"variant {v_name:?} of {} carries no value",
							self.name(unwrapped)
						);
						Some(Box::new(self.elaborate_pat_inner(*p, v_ty, bindings)?))
					}
					None => {
						ensure!(
							self.types.is_void(v_ty),
							"variant {v_name:?} of {} carries a value, write `({v_name}: ...)`",
							self.name(unwrapped)
						);
						None
					}
				};
				Ok(mir::Pattern::Variant {
					ty: unwrapped,
					variant: v_name,
					payload,
				})
			}
			mir::Pattern::Record {
				ty: _,
				fields,
				rest,
			} => self.elaborate_record_pat(unwrapped, fields, rest, bindings),
			mir::Pattern::Const(v) => {
				// Unit variant on a union/choice?
				if let Value::UnionDescriminator(name) = &v
					&& self.is_variant_type(unwrapped)
				{
					let (v_name, v_ty) = self.lookup_variant(unwrapped, name)?;
					ensure!(
						self.types.is_void(v_ty),
						"variant {v_name:?} of {} carries a value, write `({v_name}: ...)`",
						self.name(unwrapped)
					);
					return Ok(mir::Pattern::Variant {
						ty: unwrapped,
						variant: v_name,
						payload: None,
					});
				}
				let built = self.build(unwrapped, &Expr::Const(v))?;
				Ok(mir::Pattern::Lit(Box::new(built)))
			}
			mir::Pattern::RawRecord { fields, rest } => {
				if self.is_variant_type(unwrapped) {
					ensure!(
						!rest && fields.len() == 1,
						"a {} variant pattern names one variant, `(variant: pattern)`",
						self.name(unwrapped)
					);
					let (name, sub) = fields.into_iter().next().unwrap();
					let (v_name, v_ty) = self.lookup_variant(unwrapped, &name)?;
					let tag = self.native(unwrapped).and_then(|(n, model)| model?.kept_tag(n, &v_name));
					let empty = matches!(&sub, mir::Pattern::RawRecord { fields, rest: false } if fields.is_empty());
					if let Some(tag) = tag.filter(|_| self.types.is_void(v_ty) && !empty) {
						let sub = self.elaborate_pat_inner(sub, tag, bindings)?;
						return Ok(mir::Pattern::Variant {
							ty: unwrapped,
							variant: v_name,
							payload: Some(Box::new(sub)),
						});
					}
					if self.types.is_void(v_ty) {
						ensure!(
							matches!(sub, mir::Pattern::Wildcard)
								|| matches!(&sub, mir::Pattern::RawRecord { fields, rest: false } if fields.is_empty()),
							"variant {v_name:?} of {} carries no value",
							self.name(unwrapped)
						);
						return Ok(mir::Pattern::Variant {
							ty: unwrapped,
							variant: v_name,
							payload: None,
						});
					}
					let sub = self.elaborate_pat_inner(sub, v_ty, bindings)?;
					return Ok(mir::Pattern::Variant {
						ty: unwrapped,
						variant: v_name,
						payload: Some(Box::new(sub)),
					});
				}
				if self.types.is_void(unwrapped) && fields.is_empty() && !rest {
					return Ok(mir::Pattern::Wildcard);
				}
				self.elaborate_record_pat(unwrapped, fields, rest, bindings)
			}
		}
	}

	fn is_option(&self, id: TypeId) -> bool {
		let native = self.native(self.resolve(id)).and_then(|(n, _)| n.specializer.as_ref());
		native.is_some_and(|(name, _)| name.as_str() == "option")
	}

	pub fn is_variant_type(&self, id: TypeId) -> bool {
		let id = self.unwrap_transparent(id);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return false;
		};
		!self.reg.members_of(self.types, id, n).variants.is_empty()
	}

	pub fn lookup_variant(&self, id: TypeId, name: &Ident) -> Result<(Ident, TypeId)> {
		let id = self.unwrap_transparent(id);
		let TypeKind::Native(n) = &self.types[id].kind else {
			bail!("{} has no variants", self.name(id));
		};
		if let Some(found) = self.reg.value_model_of(n).and_then(|m| m.variant(n, name)) {
			return Ok(found);
		}
		let found = n
			.fields
			.iter()
			.find(|(f, _)| sanitize(f.as_str()) == sanitize(name.as_str()))
			.map(|(f, t)| (f.clone(), t.target))
			.ok_or_else(|| {
				let known: Vec<&str> = n.fields.iter().map(|(f, _)| f.as_str()).collect();
				anyhow!(
					"{} has no variant {name:?}, expected one of {known:?}",
					self.name(id)
				)
			})?;
		ensure!(
			!self.reg.is_never(self.types, found.1),
			"variant {name:?} of {} throws, it has no value",
			self.name(id)
		);
		Ok(found)
	}

	fn elaborate_record_pat(
		&self,
		id: TypeId,
		fields: Vec<(Ident, mir::Pattern)>,
		rest: bool,
		bindings: &mut Vec<(Ident, TypeId)>,
	) -> Result<mir::Pattern> {
		let TypeKind::Native(n) = &self.types[id].kind else {
			bail!("{} is not a record", self.name(id));
		};
		// Stored fields only (exclude virtual_field items in containers)
		let stored: Vec<(&Ident, TypeId)> = if n.body.len() == n.fields.len() {
			n.body
				.iter()
				.zip(&n.fields)
				.filter(|(b, _)| b.kind.as_str() != "virtual_field")
				.map(|(_, (name, t))| (name, t.target))
				.collect()
		} else {
			n.fields.iter().map(|(name, t)| (name, t.target)).collect()
		};
		let mut out = Vec::new();
		for (name, sub) in fields {
			let Some((canonical, fty)) = stored.iter().find(|(f, _)| *f == &name) else {
				bail!("{} has no field {name:?}", self.name(id));
			};
			let sub = self
				.elaborate_pat_inner(sub, *fty, bindings)
				.with_context(|| format!("field {name:?}"))?;
			out.push(((*canonical).clone(), sub));
		}
		if !rest {
			for (name, fty) in &stored {
				if !out.iter().any(|(f, _)| f == *name) && !self.types.is_void(*fty) {
					bail!(
						"pattern for {} omits field {name:?}; add `, ..` to ignore remaining fields",
						self.name(id)
					);
				}
			}
		}
		Ok(mir::Pattern::Record {
			ty: id,
			fields: out,
			rest,
		})
	}

	pub(super) fn native(&self, id: TypeId) -> Option<(&mir::NativeType, Option<&dyn ValueModel>)> {
		let TypeKind::Native(n) = &self.types[id].kind else {
			return None;
		};
		let model = self.reg.value_model_of(n);
		Some((n, model))
	}

	fn call(&self, callee: &mir::Callee, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let library = callee.library.as_ref().map(Ident::as_str);
		let name = callee.name.as_str();
		if let Some((local, calls)) = self.local
			&& library == Some(local)
		{
			return calls.call(name, ty, args);
		}
		let function = self
			.reg
			.function(library, name)
			.ok_or_else(|| anyhow!("no function `{callee}` is registered"))?;
		let called = function.call(self, ty, args);
		self.traced(callee, args, ty, &called);
		called
	}

	pub fn is_text(&self, ty: TypeId) -> bool {
		resolve_struct_ir(self.types, self.reg, ty).ty.as_scalar() == Some(Scalar::String)
	}

	fn concat(&self, args: &[Expr], ty: Option<TypeId>) -> Result<Option<Expr>> {
		let args = args
			.iter()
			.map(|arg| match arg {
				Expr::Call(..) => self.elaborate(arg.clone()),
				e => self.operand(e.clone()),
			})
			.collect::<Result<Vec<_>>>()?;
		if let Some(values) = args.iter().map(|e| e.as_value().cloned()).collect::<Option<Vec<_>>>() {
			let joined =
				Value::concat(&values).ok_or_else(|| anyhow!("`..` joins strings, got {values:?}"))?;
			return Ok(Some(Expr::Const(joined)));
		}
		let mut text = None;
		for arg in &args {
			match arg.ty() {
				_ if matches!(arg, Expr::Const(Value::String(_))) => {}
				Some(own) if self.is_text(own) => text = text.or(Some(own)),
				Some(own)
					if self.types.nominal(own).is_none()
						&& self.numeric(own).is_some_and(|s| !s.is_float()) => {}
				own => bail!(
					"`..` joins strings and whole numbers, got {}",
					own.map_or_else(|| describe(arg), |ty| self.name(ty))
				),
			}
		}
		let Some(ty) = text.or(ty) else {
			return Ok(None);
		};
		ensure!(self.is_text(ty), "`..` makes a text, not {}", self.name(ty));
		Ok(Some(Expr::Op(Operation::Concat, args, ty)))
	}

	pub fn build(&self, ty: TypeId, value: &Expr) -> Result<Expr> {
		if let Expr::Call(f, args, own) = value
			&& !own.is_valid()
		{
			let e = self
				.call(f, Some(ty), args)?
				.ok_or_else(|| anyhow!("{f}(...) can't be built as {}", self.name(ty)))?;
			return self.typed(e, ty);
		}
		let id = self.resolve(ty);
		let construction = if self.types.is_void(id) {
			ensure!(
				matches!(value, Expr::Record(f) if f.is_empty()),
				"{} carries no data, write it as `()`, got {}",
				self.name(id),
				describe(value)
			);
			Construction::Record(vec![])
		} else if let Some(s) = scalar_of(self.types, id) {
			let literal = match value {
				Expr::Const(v) if let Some(v) = s.literal(v) => Construction::Literal(v),
				v => bail!("{} can't be written as {}", self.name(id), describe(v)),
			};
			return Ok(Expr::Construct(self.types.nominal(ty).unwrap_or(id), literal));
		} else if matches!(&self.types[id].kind, mir::TypeKind::Native(n) if n.is_error && n.nested.is_empty())
		{
			let mir::TypeKind::Native(native) = &self.types[id].kind else {
				unreachable!("matched above");
			};
			let Expr::Record(given) = value else {
				bail!(
					"{} is written as a record `(field: value, ...)`, got {}",
					self.name(id),
					describe(value)
				);
			};
			for (name, _) in given {
				ensure!(
					native.fields.iter().any(|(n, _)| n == name),
					"{} has no field {name:?}",
					self.name(id)
				);
			}
			let mut fields = Vec::new();
			for (name, ty) in &native.fields {
				let (_, value) = given
					.iter()
					.find(|(n, _)| n == name)
					.ok_or_else(|| anyhow!("{} needs field {name:?}", self.name(id)))?;
				fields.push((name.clone(), self.coerce(value.clone(), ty.target)?));
			}
			Construction::Record(fields)
		} else {
			let (native, model) = self
				.native(id)
				.ok_or_else(|| anyhow!("{} can't be written as a value", self.name(id)))?;
			let model =
				model.ok_or_else(|| anyhow!("{} can't be written as a value", self.name(id)))?;
			model.construct(self, id, native, value)?
		};
		Ok(Expr::Construct(id, construction))
	}

	pub fn literal(&self, e: &Expr) -> Result<Expr> {
		Ok(match e {
			Expr::Const(_) => e.clone(),
			Expr::Record(fields) => self.record_literal(fields)?,
			Expr::List(items) => self.list_literal(items)?,
			Expr::Construct(id, _) if self.types.is_void(*id) => Expr::Record(vec![]),
			Expr::Construct(id, c) => match (scalar_of(self.types, *id), c) {
				(Some(Scalar::F32), Construction::Literal(Value::Float(f))) => {
					let short = (*f as f32).to_string().parse().unwrap_or(*f);
					Expr::Const(Value::Float(short))
				}
				(Some(_), Construction::Literal(v)) => Expr::Const(v.clone()),
				(_, Construction::Record(fields))
					if matches!(&self.types[*id].kind, mir::TypeKind::Native(n) if n.is_error) =>
				{
					Expr::Record(
						fields
							.iter()
							.map(|(n, e)| Ok((n.clone(), self.literal(e)?)))
							.collect::<Result<_>>()?,
					)
				}
				_ => {
					let (native, model) = self
						.native(*id)
						.ok_or_else(|| anyhow!("{} has no literal form", self.name(*id)))?;
					let model =
						model.ok_or_else(|| anyhow!("{} has no literal form", self.name(*id)))?;
					model.literal(self, *id, native, c)?
				}
			},
			e => bail!("{} is not a constant value", describe(e)),
		})
	}

	pub fn record_literal(&self, fields: &[(Ident, Expr)]) -> Result<Expr> {
		Ok(Expr::Record(
			fields
				.iter()
				.map(|(n, e)| {
					Ok((
						n.clone(),
						self.literal(e).with_context(|| format!("field {n:?}"))?,
					))
				})
				.collect::<Result<_>>()?,
		))
	}

	pub fn list_literal(&self, items: &[Expr]) -> Result<Expr> {
		Ok(Expr::List(
			items
				.iter()
				.enumerate()
				.map(|(i, e)| self.literal(e).with_context(|| format!("item {i}")))
				.collect::<Result<_>>()?,
		))
	}

	pub fn construction_literal(&self, c: &Construction) -> Result<Expr> {
		Ok(match c {
			Construction::Literal(v) => Expr::Const(v.clone()),
			Construction::Wrap(e) => self.literal(e)?,
			Construction::Record(fields) => self.record_literal(fields)?,
			Construction::List(items) => self.list_literal(items)?,
			Construction::Variant(n, p) => match p.as_slice() {
				[] => Expr::Const(Value::UnionDescriminator(n.clone())),
				[v] => Expr::Record(vec![(n.clone(), self.literal(v)?)]),
				_ => bail!(
					"variant {n:?} holding {} values has no literal form",
					p.len()
				),
			},
		})
	}

	pub fn construct(&self, ty: TypeId, value: &Value) -> Option<Expr> {
		self.build(ty, &Expr::Const(value.clone())).ok()
	}

	pub fn casts(&self, ty: TypeId) -> Vec<TypeId> {
		let id = self.resolve(ty);
		match self.native(id) {
			Some((native, Some(model))) => model.casts(self, id, native),
			_ => vec![],
		}
	}

	pub fn exprs(&self, id: TypeId) -> Result<Vec<Expr>> {
		let Some((native, Some(model))) = self.native(id) else {
			return Ok(vec![]);
		};
		model
			.exprs(self, id, native)
			.into_iter()
			.map(|e| self.elaborate(e))
			.collect()
	}

	pub fn name(&self, id: TypeId) -> String {
		self.types[id].name.readable_name()
	}

	pub fn resolve_name(&self, name: &str) -> Result<TypeId> {
		self.types
			.0
			.iter()
			.find(|(_, d)| d.name.readable_name() == name)
			.map(|(id, _)| *id)
			.ok_or_else(|| anyhow!("the `{name}` native is not declared"))
	}

	fn compare(&self, subject: Expr, value: &Value) -> Result<Expr> {
		let ty = subject
			.ty()
			.ok_or_else(|| anyhow!("{value:?} compared with an untyped expression"))?;
		if let Some(c) = self.construct(ty, value) {
			return Ok(Expr::Eq(Box::new(subject), Box::new(c)));
		}
		for to in self.casts(ty) {
			if let Ok(e) = self.compare(Expr::Cast(Box::new(subject.clone()), to), value) {
				return Ok(e);
			}
		}
		bail!("{value:?} can't be compared with {}", self.name(ty))
	}

	fn numeric(&self, ty: TypeId) -> Option<Scalar> {
		scalar_of(self.types, ty).filter(|s| s.is_number())
	}

	pub fn operand(&self, e: Expr) -> Result<Expr> {
		if e.is_untyped_literal() {
			Ok(e)
		} else {
			self.elaborate(e)
		}
	}

	pub fn typed(&self, e: Expr, ty: TypeId) -> Result<Expr> {
		if let Expr::Compare(op, a, b, own) = e {
			if own.is_valid() {
				return Ok(Expr::Compare(op, a, b, own));
			}
			ensure!(
				scalar_of(self.types, self.resolve(ty)) == Some(Scalar::Bool),
				"{} gives a bool, not {}",
				op.symbol(),
				self.name(ty)
			);
			return Ok(Expr::Compare(op, a, b, ty));
		}
		if e.is_untyped_literal() {
			self.build(ty, &e)
		} else {
			Ok(e)
		}
	}

	pub fn coerce(&self, e: Expr, ty: TypeId) -> Result<Expr> {
		if let Expr::Match {
			scrutinee, arms, ..
		} = e
		{
			return self.elaborate_match(*scrutinee, arms, Some(ty));
		}
		let e = self.typed(self.operand(e)?, ty)?;
		let got = e
			.ty()
			.ok_or_else(|| anyhow!("expected {}, got an untyped value", self.name(ty)))?;
		if self.resolve(got) != self.resolve(ty) && self.is_option(ty) {
			return self.build(ty, &e);
		}
		ensure!(
			self.resolve(got) == self.resolve(ty),
			"expected {}, got {}; cast it explicitly",
			self.name(ty),
			self.name(got)
		);
		Ok(e)
	}

	fn elaborate_match(
		&self,
		scrutinee: Expr,
		arms: Vec<(mir::Pattern, Expr)>,
		expected: Option<TypeId>,
	) -> Result<Expr> {
		let scrutinee = self.elaborate(scrutinee)?;
		let scrutinee_ty = scrutinee
			.ty()
			.ok_or_else(|| anyhow!("match scrutinee has no type"))?;
		let mut out_arms = Vec::with_capacity(arms.len());
		let mut result_ty = expected;
		for (pat, rhs) in arms {
			let (pat, _) = self.elaborate_pattern(pat, scrutinee_ty)?;
			let rhs = match result_ty {
				Some(ty) => self.coerce(rhs, ty)?,
				None => {
					let rhs = self.elaborate(rhs)?;
					result_ty = rhs.ty();
					rhs
				}
			};
			out_arms.push((pat, rhs));
		}
		let ty = result_ty.ok_or_else(|| anyhow!("match expression has no result type"))?;
		// Check variant exhaustiveness when no catch-all arm is present
		let unwrapped = self.unwrap_transparent(scrutinee_ty);
		if self.is_variant_type(unwrapped) {
			let has_catchall = out_arms
				.iter()
				.any(|(p, _)| matches!(p, mir::Pattern::Wildcard | mir::Pattern::Bind(..)));
			if !has_catchall {
				let TypeKind::Native(n) = &self.types[unwrapped].kind else {
					unreachable!();
				};
				for (v, ty) in &n.fields {
					if self.reg.is_never(self.types, ty.target) {
						continue;
					}
					let covered = out_arms.iter().any(|(p, _)| match p {
						mir::Pattern::Variant { variant, .. } => variant == v,
						mir::Pattern::At(_, _, inner) => {
							matches!(inner.as_ref(), mir::Pattern::Variant { variant, .. } if variant == v)
						}
						_ => false,
					});
					ensure!(
						covered,
						"non-exhaustive match on {}: missing variant {v:?}",
						self.name(unwrapped)
					);
				}
			}
		}
		Ok(Expr::Match {
			scrutinee: Box::new(scrutinee),
			arms: out_arms,
			ty,
		})
	}

	fn binary(&self, op: BinOp, a: Expr, b: Expr) -> Result<Expr> {
		if op.is_logical() {
			let (a, b) = (self.elaborate(a)?, self.elaborate(b)?);
			if let (Expr::Const(Value::Bool(x)), Expr::Const(Value::Bool(y))) = (&a, &b) {
				let res = match op {
					BinOp::And => *x && *y,
					BinOp::Or => *x || *y,
					_ => unreachable!(),
				};
				return Ok(Expr::Const(Value::Bool(res)));
			}
			return Ok(Expr::Binary(op, Box::new(a), Box::new(b)));
		}
		let (a, b) = (self.operand(a)?, self.operand(b)?);
		if let (Expr::Const(x), Expr::Const(y)) = (&a, &b) {
			let int = |v: &Value| match v {
				Value::Signed(n) => Some(*n),
				Value::Unsigned(n) => i128::try_from(*n).ok(),
				_ => None,
			};
			let (Some(x), Some(y)) = (int(x), int(y)) else {
				bail!("{} needs numbers, got {x:?} and {y:?}", op.symbol());
			};
			let n = op
				.eval(x, y)
				.ok_or_else(|| anyhow!("{x} {} {y} overflows", op.symbol()))?;
			return Ok(Expr::Const(Value::Signed(n)));
		}
		let ty = a
			.ty()
			.or_else(|| b.ty())
			.ok_or_else(|| anyhow!("{} of untyped operands", op.symbol()))?;
		let (a, b) = (self.typed(a, ty)?, self.typed(b, ty)?);
		let (ta, tb) = (
			a.ty().map(|t| self.resolve(t)),
			b.ty().map(|t| self.resolve(t)),
		);
		ensure!(
			ta == tb,
			"{} of different types {:?} and {:?}, cast one explicitly",
			op.symbol(),
			ta.map(|t| self.name(t)),
			tb.map(|t| self.name(t))
		);
		ensure!(
			self.numeric(ty).is_some(),
			"{} needs numbers, got {}",
			op.symbol(),
			self.name(ty)
		);
		Ok(Expr::Binary(op, Box::new(a), Box::new(b)))
	}

	fn comparison(&self, op: BinOp, a: Expr, b: Expr, ty: TypeId) -> Result<Expr> {
		let (a, b) = (self.operand(a)?, self.operand(b)?);
		if let (Expr::Const(x), Expr::Const(y)) = (&a, &b) {
			let int = |v: &Value| match v {
				Value::Signed(n) => Some(*n),
				Value::Unsigned(n) => i128::try_from(*n).ok(),
				_ => None,
			};
			let (Some(x), Some(y)) = (int(x), int(y)) else {
				bail!("{} needs numbers, got {x:?} and {y:?}", op.symbol());
			};
			let result = op
				.compare(x, y)
				.ok_or_else(|| anyhow!("{} is not a comparison", op.symbol()))?;
			return self.typed_comparison(Expr::Const(Value::Bool(result)), ty);
		}
		let operands = a
			.ty()
			.or_else(|| b.ty())
			.ok_or_else(|| anyhow!("{} of untyped operands", op.symbol()))?;
		let plain = |e: Expr| {
			let ty = e.ty()?;
			let bare = self.types.nominal(ty).map(|_| self.resolve(ty));
			Some(match bare {
				Some(bare) => Expr::Cast(Box::new(e), bare),
				None => e,
			})
		};
		let untyped = || anyhow!("{} of an untyped value", op.symbol());
		let a = plain(self.typed(a, operands)?).ok_or_else(untyped)?;
		let b = plain(self.typed(b, operands)?).ok_or_else(untyped)?;
		let (ta, tb) = (
			a.ty().map(|t| self.resolve(t)),
			b.ty().map(|t| self.resolve(t)),
		);
		ensure!(
			ta == tb,
			"{} of different types {:?} and {:?}, cast one explicitly",
			op.symbol(),
			ta.map(|t| self.name(t)),
			tb.map(|t| self.name(t))
		);
		ensure!(
			self.numeric(operands).is_some(),
			"{} needs numbers, got {}",
			op.symbol(),
			self.name(operands)
		);
		self.typed_comparison(
			Expr::Compare(op, Box::new(a), Box::new(b), TypeId::default()),
			ty,
		)
	}

	fn typed_comparison(&self, e: Expr, ty: TypeId) -> Result<Expr> {
		if ty.is_valid() {
			self.typed(e, ty)
		} else {
			Ok(e)
		}
	}

	pub fn wraps(&self, outer: TypeId, inner: TypeId) -> bool {
		let outer = self.resolve(outer);
		let TypeKind::Native(native) = &self.types[outer].kind else {
			return false;
		};
		wrapped(self.reg, native)
			.is_some_and(|t| self.resolve(t) == self.resolve(inner) || self.wraps(t, inner))
	}

	fn cast(&self, e: Expr, to: TypeId) -> Result<Expr> {
		let e = self.operand(e)?;
		if matches!(&e, Expr::Compare(.., ty) if !ty.is_valid()) {
			return self.typed(e, to);
		}
		if e.is_untyped_literal() {
			return self.typed(e, to);
		}
		let e = match e {
			Expr::Binary(op, a, b) if op.is_logical() => {
				return Ok(Expr::Binary(
					op,
					Box::new(self.cast(*a, to)?),
					Box::new(self.cast(*b, to)?),
				));
			}
			e => e,
		};
		let from = e
			.ty()
			.ok_or_else(|| anyhow!("cast of an untyped expression"))?;
		let same = self.resolve(from) == self.resolve(to);
		if same && self.types.nominal(from) == self.types.nominal(to) {
			return Ok(e);
		}
		let numeric = self.numeric(from).is_some() && self.numeric(to).is_some();
		let flag = scalar_of(self.types, from) == Some(Scalar::Bool)
			&& self.numeric(to).is_some_and(|s| !s.is_float())
			&& self.types.nominal(from).or(self.types.nominal(to)).is_none();
		ensure!(
			same || numeric || flag || self.casts(from).contains(&to) || self.wraps(to, from),
			"{} can't be cast to {}",
			self.name(from),
			self.name(to)
		);
		Ok(Expr::Cast(Box::new(e), to))
	}

	pub fn elaborate(&self, expr: Expr) -> Result<Expr> {
		Ok(match expr {
			Expr::Binary(op, a, b) => self.binary(op, *a, *b)?,
			Expr::Compare(op, a, b, ty) => self.comparison(op, *a, *b, ty)?,
			Expr::Eq(a, b) => match (*a, *b) {
				(Expr::Const(a), Expr::Const(b)) => bail!("{a:?} compared with {b:?}"),
				(x, Expr::Const(v)) | (Expr::Const(v), x) => {
					self.compare(self.elaborate(x)?, &v)?
				}
				(a, b) => {
					let (a, b) = (self.elaborate(a)?, self.elaborate(b)?);
					let (ta, tb) = (
						a.ty().map(|t| self.resolve(t)),
						b.ty().map(|t| self.resolve(t)),
					);
					ensure!(
						ta.is_some() && ta == tb,
						"comparison of different types {:?} and {:?}",
						ta.map(|t| self.name(t)),
						tb.map(|t| self.name(t))
					);
					Expr::Eq(Box::new(a), Box::new(b))
				}
			},
			Expr::Cast(e, to) => self.cast(*e, to)?,
			Expr::Typed(e, ty) => self.coerce(*e, ty)?,
			Expr::Match {
				scrutinee,
				arms,
				ty,
			} => self.elaborate_match(*scrutinee, arms, ty.is_valid().then_some(ty))?,
			Expr::Pattern(p) => Expr::Pattern(p),
			Expr::Call(f, args, ty) if !ty.is_valid() => self
				.call(&f, None, &args)?
				.ok_or_else(|| anyhow!("{f}(...) needs a type, write it as `Type(...)`"))?,
			e if e.is_untyped_literal() => {
				bail!("{} needs a type, write it as `Type(...)`", describe(&e))
			}
			e => e,
		})
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::hir;

	pub(crate) fn schema() -> (TypeMap, Registry) {
		let scalars = ["bool", "u8", "i32", "i64", "u64", "f32", "f64", "string", "bytes"];
		let mut schema: String = scalars
			.iter()
			.map(|s| format!("@scalar {s} def_native({s});\n"))
			.collect();
		schema.push_str("def(Id) { nominal; } => i32;\n");
		let reg = Registry::default();
		let hir = hir::parse_ast(ast::parse(&schema).unwrap(), &reg).unwrap();
		(mir::from_hir(&hir, &reg).unwrap(), reg)
	}

	fn var(elab: &Elaborator, name: &str) -> Expr {
		Expr::Var(Ident::new(&format!("a_{name}")), elab.resolve_name(name).unwrap())
	}

	fn called(name: &str, args: Vec<Expr>) -> Expr {
		let f = mir::Callee {
			library: None,
			name: Ident::new(name),
		};
		Expr::Call(f, args, TypeId::default())
	}

	fn text(s: &str) -> Expr {
		Expr::Const(Value::String(s.to_owned()))
	}

	pub(crate) fn operations(elab: &Elaborator) -> Vec<(String, Expr)> {
		let int = |n| Expr::Const(Value::Signed(n));
		let mut out = Vec::new();
		for name in ["floor", "ceil", "round", "sqrt"] {
			for ty in ["f32", "f64"] {
				out.push((name, ty, vec![var(elab, ty)]));
			}
		}
		for ty in ["i32", "i64", "f64"] {
			out.push(("abs", ty, vec![var(elab, ty)]));
		}
		for ty in ["u8", "u64", "f32"] {
			out.push(("min", ty, vec![var(elab, ty), int(7)]));
			out.push(("max", ty, vec![var(elab, ty), int(7)]));
			out.push(("clamp", ty, vec![var(elab, ty), int(1), int(7)]));
		}
		out.push(("strip", "string", vec![var(elab, "string"), text("a\"b")]));
		for ty in ["i32", "u8", "i64", "f32"] {
			out.push(("size", ty, vec![var(elab, "string")]));
		}
		out.push(("size", "i32", vec![var(elab, "bytes")]));
		let joined = vec![text("{a}"), var(elab, "string"), var(elab, "i64"), var(elab, "u8")];
		out.push(("..", "string", joined));
		out.into_iter()
			.map(|(name, ty, args)| {
				let ty = elab.resolve_name(ty).unwrap();
				let e = elab.coerce(called(name, args), ty).unwrap();
				assert!(matches!(&e, Expr::Op(op, _, own) if op.name() == name && *own == ty));
				(name.to_owned(), e)
			})
			.chain(["i32", "i64"].map(|to| {
				let to = elab.resolve_name(to).unwrap();
				let flag = Expr::Cast(Box::new(var(elab, "bool")), to);
				("bool".to_owned(), elab.elaborate(flag).unwrap())
			}))
			.collect()
	}

	#[test]
	fn operations_check_their_values() {
		let (types, reg) = schema();
		let elab = Elaborator::new(&types, &reg);
		let var = |name| var(&elab, name);
		let error = |name: &str, ty: &str, args| {
			let ty = elab.resolve_name(ty).unwrap();
			format!("{:#}", elab.coerce(called(name, args), ty).unwrap_err())
		};
		insta::assert_snapshot!(
			[
				error("floor", "i32", vec![var("i32")]),
				error("abs", "u8", vec![var("u8")]),
				error("abs", "Id", vec![var("Id")]),
				error("min", "i32", vec![var("i32"), var("u8")]),
				error("min", "i32", vec![var("i32")]),
				error("strip", "string", vec![var("string"), var("string")]),
				error("size", "i32", vec![var("i64")]),
				error("size", "string", vec![var("string")]),
				error("..", "string", vec![text("a"), var("f64")]),
				error("..", "i32", vec![text("a"), var("i32")]),
			]
			.join("\n")
		);
		let e = elab.coerce(called("..", vec![text("a"), text("b")]), elab.resolve_name("string").unwrap());
		assert!(matches!(e.unwrap().as_value(), Some(Value::String(s)) if s == "ab"));
	}
}
