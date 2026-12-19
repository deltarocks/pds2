use anyhow::{Result, anyhow, bail, ensure};
use genco::prelude::*;

use super::expr::Elaborator;
use super::{Codec, LeanModel, LowerCx, Names, NativeCx, Registry, StructCodegen};
use crate::ast::{FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::lang::Lean;
use crate::mir::{self, Construction, Expr, Pattern, TypeKind, TypeMap, Value};

pub type Tokens = genco::Tokens<Lean>;

pub struct Selection;

impl Codec<LeanModel> for Selection {
	const NAME: &'static str = "selection";
}

pub struct Totality;

impl Codec<LeanModel> for Totality {
	const NAME: &'static str = "totality";
}

pub trait Model {
	fn content(&self, _native: &mir::NativeType) -> Option<TypeId> {
		None
	}
	fn selects(&self, _cx: &ModelCx, _id: TypeId, _native: &mir::NativeType) -> Result<bool> {
		Ok(false)
	}
	fn field(
		&self,
		_cx: &ModelCx,
		_id: TypeId,
		_native: &mir::NativeType,
		_field: &Ident,
		_value: &Tokens,
	) -> Result<Option<Tokens>> {
		Ok(None)
	}
	fn virtual_value(
		&self,
		_cx: &ModelCx,
		_id: TypeId,
		_native: &mir::NativeType,
		_name: &Ident,
		_value: &Tokens,
	) -> Result<Option<Tokens>> {
		Ok(None)
	}
}

const KEYWORDS: &[&str] = &[
	"at", "by", "class", "def", "deriving", "do", "else", "end", "extends", "for", "from", "fun",
	"have", "if", "import", "in", "instance", "let", "match", "namespace", "open", "section",
	"show", "structure", "then", "theorem", "to", "universe", "variable", "where", "with",
];

pub fn ident(name: &str) -> String {
	if KEYWORDS.contains(&name) {
		format!("\u{ab}{name}\u{bb}")
	} else {
		name.to_owned()
	}
}

pub fn text(text: impl Into<String>) -> Tokens {
	let mut out = Tokens::new();
	out.append(genco::tokens::ItemStr::from(text.into()));
	out
}

pub struct ModelCx<'a> {
	pub types: &'a TypeMap,
	pub reg: &'a Registry,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a dyn Names<Lean>,
	pub free: bool,
}

impl<'a> ModelCx<'a> {
	pub fn free(&self) -> Self {
		ModelCx {
			types: self.types,
			reg: self.reg,
			elab: self.elab,
			names: self.names,
			free: true,
		}
	}

	pub fn of(ctx: &'a NativeCx<'a, Lean>) -> Self {
		ModelCx {
			types: ctx.types,
			reg: ctx.elab.reg,
			elab: ctx.elab,
			names: ctx.names,
			free: false,
		}
	}

	pub fn name(&self, id: TypeId) -> Tokens {
		self.names.ty(id)
	}

	fn readable(&self, id: TypeId) -> String {
		self.types[id].name.readable_name()
	}

	pub fn native(&self, id: TypeId) -> Option<&'a mir::NativeType> {
		match &self.types[id].kind {
			TypeKind::Native(n) => Some(n),
			TypeKind::Alias(_) => None,
		}
	}

	pub fn model(&self, id: TypeId) -> Option<(&'a mir::NativeType, &'a dyn Model)> {
		let native = self.native(id)?;
		Some((native, self.reg.model_of(native)?))
	}

	pub fn resolve(&self, mut id: TypeId) -> Result<TypeId> {
		for _ in 0..64 {
			match &self.types[id].kind {
				TypeKind::Alias(t) => {
					ensure!(
						t.args.is_empty(),
						"{} binds arguments of its target, which is not modelled",
						self.readable(id)
					);
					id = t.target;
				}
				TypeKind::Native(n) => match self.reg.model_of(n).and_then(|m| m.content(n)) {
					Some(content) => id = content,
					None => return Ok(id),
				},
			}
		}
		bail!("{} never resolves to a type", self.readable(id))
	}

	pub fn is_void(&self, id: TypeId) -> bool {
		matches!(&self.types[id].kind, TypeKind::Native(n) if n.is_void)
	}

	pub fn is_never(&self, id: TypeId) -> bool {
		self.reg.is_never(self.types, id)
	}

	pub fn selects(&self, id: TypeId) -> Result<bool> {
		let id = self.resolve(id)?;
		match self.model(id) {
			Some((native, model)) => model.selects(self, id, native),
			None => Ok(false),
		}
	}

	pub fn value(&self, v: &Value) -> Result<Tokens> {
		Ok(text(match v {
			Value::Unsigned(n) => n.to_string(),
			Value::Signed(n) if *n >= 0 => n.to_string(),
			Value::Signed(n) => format!("({n})"),
			Value::Bool(b) => b.to_string(),
			Value::UnionDescriminator(name) => format!(".{}", ident(name.as_str())),
			other => bail!("{other:?} is not modelled"),
		}))
	}

	pub fn pattern(&self, p: &Pattern, binds: bool) -> Result<Tokens> {
		Ok(match p {
			Pattern::Wildcard => quote!(_),
			Pattern::Bind(_, _) if !binds => quote!(_),
			Pattern::Bind(name, _) => text(ident(name.as_str())),
			Pattern::Const(v) => self.value(v)?,
			Pattern::Variant {
				ty,
				variant,
				payload,
			} => {
				let owner = self.resolve(*ty)?;
				let native = self
					.native(owner)
					.ok_or_else(|| anyhow!("{} has no variants", self.readable(owner)))?;
				let (_, target) = native
					.fields
					.iter()
					.find(|(n, _)| n == variant)
					.ok_or_else(|| {
						anyhow!("{} has no variant {variant:?}", self.readable(owner))
					})?;
				let head = ident(variant.as_str());
				match payload {
					Some(inner) => quote!(.$head $(self.pattern(inner, binds)?)),
					None if self.is_void(target.target) => quote!(.$head),
					None => quote!(.$head _),
				}
			}
			other => bail!("the pattern {other:?} is not modelled"),
		})
	}

	pub fn path(&self, owner: TypeId, this: Option<&str>, field: &mir::Field) -> Result<Tokens> {
		let mut at = this.map(text);
		let mut ty = owner;
		for item in &field.0 {
			let next = match &item.segment {
				FieldRefSegment::Arg(name) => text(ident(name.as_str())),
				FieldRefSegment::Down { to, .. } => {
					let base = at
						.clone()
						.ok_or_else(|| anyhow!("{field:?} reads a field outside a value"))?;
					let holder = self.resolve(ty)?;
					let special = match self.model(holder) {
						Some((native, model)) => model.field(self, holder, native, to, &base)?,
						None => None,
					};
					match special {
						Some(read) => {
							ensure!(
								holder == owner,
								"{field:?} reads a computed field of another type, which is not modelled"
							);
							read
						}
						None => quote!($base.$(ident(to.as_str()))),
					}
				}
				FieldRefSegment::Virtual(name) => {
					let base = at
						.clone()
						.ok_or_else(|| anyhow!("{field:?} reads @{name:?} outside a value"))?;
					let holder = self.resolve(ty)?;
					let read = match self.model(holder) {
						Some((native, model)) => {
							model.virtual_value(self, holder, native, name, &base)?
						}
						None => None,
					};
					read.ok_or_else(|| {
						anyhow!(
							"{} has no @{} in the model",
							self.readable(holder),
							name.as_str()
						)
					})?
				}
			};
			at = Some(next);
			ty = item.to.get();
		}
		at.ok_or_else(|| anyhow!("{field:?} is empty"))
	}

	pub fn expr(&self, owner: TypeId, this: Option<&str>, e: &Expr) -> Result<Tokens> {
		Ok(match e {
			Expr::Field(f) => self.path(owner, this, f)?,
			Expr::Const(v) => self.value(v)?,
			Expr::Cast(e, _) | Expr::Typed(e, _) => self.expr(owner, this, e)?,
			Expr::Construct(ty, c) => {
				let codegen = self
					.native(*ty)
					.and_then(|n| Some((n, self.reg.codegen_as::<LeanModel>(n)?)));
				match (codegen, c) {
					(Some((native, codegen)), c) => {
						let lower = |e: &Expr| self.expr(owner, this, e);
						let cx = LowerCx {
							names: self.names,
							types: self.types,
							elab: self.elab,
							lower: &lower,
						};
						codegen.construct(&cx, *ty, native, c)?
					}
					(None, Construction::Literal(v)) => self.value(v)?,
					(None, Construction::Wrap(e)) => self.expr(owner, this, e)?,
					(None, c) => {
						bail!("{} is not built from {c:?} in the model", self.readable(*ty))
					}
				}
			}
			Expr::Match {
				scrutinee, arms, ..
			} => {
				let scrutinee = self.expr(owner, this, scrutinee)?;
				let arms = arms
					.iter()
					.map(|(pattern, value)| {
						Ok((self.pattern(pattern, true)?, self.expr(owner, this, value)?))
					})
					.collect::<Result<Vec<_>>>()?;
				quote! {
					(match $scrutinee with
						$(for (pattern, value) in arms join ($['\r']) => | $pattern => $value))
				}
			}
			other => bail!("{other:?} is not modelled"),
		})
	}

	pub fn params(&self, id: TypeId) -> Tokens {
		let params = &self.types[id].params;
		quote! {
			$(if !params.is_empty() => $[' '])$(for (name, ty) in params join ($[' ']) =>
				($(ident(name.as_str())) : $(self.name(*ty))))
		}
	}

	pub fn selected(
		&self,
		owner: TypeId,
		this: Option<&str>,
		ty: &mir::Type,
		value: Tokens,
	) -> Result<Option<Tokens>> {
		if !self.selects(ty.target)? {
			return Ok(None);
		}
		let target = self.resolve(ty.target)?;
		let mut args = Vec::new();
		for (param, _) in &self.types[target].params {
			let (_, arg) = ty.args.iter().find(|(n, _)| n == param).ok_or_else(|| {
				anyhow!("{} is used without {param:?}", self.readable(target))
			})?;
			args.push(self.expr(owner, this, arg)?);
		}
		Ok(Some(quote! {
			$(self.name(target)).Selected$(for arg in args => $[' ']$arg) $value
		}))
	}

	pub fn structure(&self, id: TypeId, fields: &[&(Ident, mir::Type)]) -> Tokens {
		quote! {
			structure $(self.name(id)) where
				$(for (field, ty) in fields join ($['\r']) => $(ident(field.as_str())) : $(self.name(ty.target)))
		}
	}

	pub fn inductive(&self, id: TypeId, native: &mir::NativeType) -> Tokens {
		quote! {
			inductive $(self.name(id)) where
				$(for (variant, ty) in native.fields.iter().filter(|(_, ty)| !self.is_never(ty.target)) join ($['\r']) =>
					$(if self.is_void(ty.target) {
						| $(ident(variant.as_str()))
					} else {
						| $(ident(variant.as_str())) (value : $(self.name(ty.target)))
					})
				)
		}
	}
}

pub fn record(cx: &LowerCx<Lean>, id: TypeId, c: &Construction) -> Result<Tokens> {
	let Construction::Record(fields) = c else {
		bail!("expected a record, got {c:?}");
	};
	let fields = fields
		.iter()
		.map(|(n, e)| Ok((ident(n.as_str()), (cx.lower)(e)?)))
		.collect::<Result<Vec<_>>>()?;
	Ok(quote! {
		({ $(for (name, value) in fields join (, ) => $name := $value) } : $(cx.names.ty(id)))
	})
}

pub fn variant(cx: &LowerCx<Lean>, id: TypeId, c: &Construction) -> Result<Tokens> {
	let Construction::Variant(variant, payload) = c else {
		bail!("expected a variant, got {c:?}");
	};
	let payload = payload
		.iter()
		.map(|e| (cx.lower)(e))
		.collect::<Result<Vec<_>>>()?;
	Ok(quote! {
		($(cx.names.ty(id)).$(ident(variant.as_str()))$(for value in payload => $[' ']$value))
	})
}

pub fn wrapped(cx: &LowerCx<Lean>, c: &Construction) -> Result<Tokens> {
	match c {
		Construction::Wrap(e) => (cx.lower)(e),
		c => bail!("expected a wrapped value, got {c:?}"),
	}
}

pub struct Wrapper;

impl Model for Wrapper {
	fn content(&self, native: &mir::NativeType) -> Option<TypeId> {
		super::specialization_use(native, super::VALUE).map(|t| t.target)
	}
}

impl StructCodegen<Lean, LeanModel> for Wrapper {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let content = self
			.content(ctx.native)
			.ok_or_else(|| anyhow!("{:?} wraps no value", ctx.id))?;
		Ok(quote!(abbrev $(cx.name(ctx.id)) := $(cx.name(content))))
	}
	fn construct(
		&self,
		cx: &LowerCx<Lean>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		wrapped(cx, c)
	}
}

pub struct Empty;

impl StructCodegen<Lean, LeanModel> for Empty {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(quote!(abbrev $(ModelCx::of(ctx).name(ctx.id)) := Unit))
	}
	fn construct(
		&self,
		_cx: &LowerCx<Lean>,
		_id: TypeId,
		_native: &mir::NativeType,
		_c: &Construction,
	) -> Result<Tokens> {
		Ok(quote!(()))
	}
}

pub struct Variants;

impl StructCodegen<Lean, LeanModel> for Variants {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(ModelCx::of(ctx).inductive(ctx.id, ctx.native))
	}
	fn construct(
		&self,
		cx: &LowerCx<Lean>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		variant(cx, id, c)
	}
}
