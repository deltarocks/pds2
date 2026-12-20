use anyhow::{Result, anyhow};
use genco::prelude::*;

use super::{LeanModel, NativeCx, StructCodegen};
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::lang::Lean;
use crate::mir;

pub type Tokens = genco::Tokens<Lean>;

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

pub fn structure(ctx: &NativeCx<Lean>, id: TypeId, fields: &[&(Ident, mir::Type)]) -> Tokens {
	quote! {
		structure $(ctx.names.ty(id)) where
			$(for (field, ty) in fields join ($['\r']) => $(ident(field.as_str())) : $(ctx.names.ty(ty.target)))
	}
}

pub fn inductive(ctx: &NativeCx<Lean>, id: TypeId, native: &mir::NativeType) -> Tokens {
	let reg = ctx.elab.reg;
	quote! {
		inductive $(ctx.names.ty(id)) where
			$(for (variant, ty) in native.fields.iter().filter(|(_, ty)| !reg.is_never(ctx.types, ty.target)) join ($['\r']) =>
				$(if ctx.types.is_void(ty.target) {
					| $(ident(variant.as_str()))
				} else {
					| $(ident(variant.as_str())) (value : $(ctx.names.ty(ty.target)))
				})
			)
	}
}

pub struct Wrapper;

impl StructCodegen<Lean, LeanModel> for Wrapper {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let content = super::specialization_use(ctx.native, super::VALUE)
			.ok_or_else(|| anyhow!("{:?} wraps no value", ctx.id))?
			.target;
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := $(ctx.names.ty(content))))
	}
}

pub struct Empty;

impl StructCodegen<Lean, LeanModel> for Empty {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := Unit))
	}
}

pub struct Variants;

impl StructCodegen<Lean, LeanModel> for Variants {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(inductive(ctx, ctx.id, ctx.native))
	}
}

pub struct ListOf;

impl StructCodegen<Lean, LeanModel> for ListOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let elem = super::specialization_use(ctx.native, super::VALUE)
			.ok_or_else(|| anyhow!("{:?} has no Value type", ctx.id))?
			.target;
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := List $(ctx.names.ty(elem))))
	}
}

pub struct OptionOf;

impl StructCodegen<Lean, LeanModel> for OptionOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let elem = super::specialization_use(ctx.native, super::VALUE)
			.ok_or_else(|| anyhow!("{:?} has no Value type", ctx.id))?
			.target;
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := Option $(ctx.names.ty(elem))))
	}
}

pub struct MapOf;

impl StructCodegen<Lean, LeanModel> for MapOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let key = super::specialization_use(ctx.native, "Key")
			.ok_or_else(|| anyhow!("{:?} has no Key type", ctx.id))?
			.target;
		let val = super::specialization_use(ctx.native, super::VALUE)
			.ok_or_else(|| anyhow!("{:?} has no Value type", ctx.id))?
			.target;
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := List ($(ctx.names.ty(key)) $("×") $(ctx.names.ty(val)))))
	}
}

pub struct BytesOf;

impl StructCodegen<Lean, LeanModel> for BytesOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := List UInt8))
	}
}

pub struct StringOf;

impl StructCodegen<Lean, LeanModel> for StringOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := String))
	}
}

pub struct RecordOf;

impl StructCodegen<Lean, LeanModel> for RecordOf {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let fields: Vec<&(Ident, mir::Type)> = ctx.native.fields.iter().collect();
		Ok(structure(ctx, ctx.id, &fields))
	}
}

pub struct Never;

impl StructCodegen<Lean, LeanModel> for Never {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(quote!(abbrev $(ctx.names.ty(ctx.id)) := Empty))
	}
}
