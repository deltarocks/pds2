use std::collections::BTreeSet;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::prelude::*;
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::hir::TypeId;
use pds2_core::lang::Lean;
use pds2_core::mir::{self, Construction, Expr, Pattern, Value};
use pds2_core::specializer::model::{
	self, Model, ModelCx, Selection, Tokens, Totality, ident,
};
use pds2_core::specializer::{FunctionCodegen, LeanModel, LowerCx, NativeCx, StructCodegen};

use crate::container::Container;
use crate::union::Union;

fn virtuals(native: &mir::NativeType) -> Vec<(&Ident, Option<&Expr>)> {
	native
		.body
		.iter()
		.filter(|item| item.kind.as_str() == "virtual_field")
		.filter_map(|item| {
			let value = item
				.args
				.iter()
				.find(|(n, _)| n.as_str() == "value")
				.map(|(_, e)| e);
			Some((item.name.as_ref()?, value))
		})
		.collect()
}

fn fields(native: &mir::NativeType) -> Vec<&(Ident, mir::Type)> {
	let virtuals = virtuals(native);
	native
		.fields
		.iter()
		.filter(|(name, _)| !virtuals.iter().any(|(v, _)| *v == name))
		.collect()
}

impl Model for Container {
	fn selects(&self, cx: &ModelCx, _id: TypeId, native: &mir::NativeType) -> Result<bool> {
		for (_, ty) in fields(native) {
			if cx.selects(ty.target)? {
				return Ok(true);
			}
		}
		Ok(false)
	}
	fn field(
		&self,
		cx: &ModelCx,
		id: TypeId,
		native: &mir::NativeType,
		field: &Ident,
		value: &Tokens,
	) -> Result<Option<Tokens>> {
		if !virtuals(native).iter().any(|(v, _)| *v == field) {
			return Ok(None);
		}
		if cx.free {
			return Ok(Some(model::text(ident(field.as_str()))));
		}
		let params = &cx.types[id].params;
		Ok(Some(quote! {
			($(cx.name(id)).$(ident(field.as_str()))$(for (p, _) in params => $[' ']$(ident(p.as_str()))) $value)
		}))
	}
}

impl StructCodegen<Lean, LeanModel> for Container {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		Ok(ModelCx::of(ctx).structure(ctx.id, &fields(ctx.native)))
	}
	fn construct(
		&self,
		cx: &LowerCx<Lean>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		model::record(cx, id, c)
	}
}

impl FunctionCodegen<Lean, Selection, LeanModel> for Container {
	fn functions(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let (id, native) = (ctx.id, ctx.native);
		let name = &cx.name(id);
		let fields = fields(native);
		let params = &cx.params(id);
		let virtuals = virtuals(native);
		let mut out = Tokens::new();
		for (field, value) in &virtuals {
			let Some(value) = value else {
				continue;
			};
			let (_, ty) = native
				.fields
				.iter()
				.find(|(n, _)| n == *field)
				.ok_or_else(|| anyhow!("virtual field {field:?} has no type"))?;
			let value = cx
				.expr(id, Some("v"), value)
				.with_context(|| format!("virtual field {field:?}"))?;
			quote_in! { out =>
				@[simp] def $name.$(ident(field.as_str()))$params (v : $name) : $(cx.name(ty.target)) :=
					$value
				$['\n']
			}
		}
		if !cx.selects(id)? {
			return Ok(out);
		}
		let mut parts = Vec::new();
		for (field, ty) in &fields {
			let value = quote!(v.$(ident(field.as_str())));
			parts.extend(cx.selected(id, Some("v"), ty, value)?);
		}
		quote_in! { out =>
			@[simp] def $name.Selected$params (v : $name) : Prop :=
				$(for part in parts join ($[' ']$("/\\")$['\r']) => $part)
			$['\n']
		}
		if !cx.types[id].params.is_empty() || virtuals.iter().all(|(_, v)| v.is_none()) {
			return Ok(out);
		}
		let mut scrutinees = Vec::new();
		for (_, value) in &virtuals {
			let Some(value) = value else {
				continue;
			};
			value.walk(&mut |e| {
				let Expr::Match { scrutinee, .. } = e else {
					return;
				};
				let Some([item]) = scrutinee.as_field().map(|f| f.0.as_slice()) else {
					return;
				};
				if let FieldRefSegment::Down { to, .. } = &item.segment
					&& let Some(at) = fields.iter().position(|(n, _)| n == to)
					&& !scrutinees.contains(&at)
				{
					scrutinees.push(at);
				}
			});
		}
		let binders: Vec<String> = (0..fields.len()).map(|i| format!("f{i}")).collect();
		let cases: Vec<String> = scrutinees.iter().map(|at| format!("f{at}")).collect();
		let free = cx.free();
		let mut free_parts = Vec::new();
		for (field, ty) in &fields {
			let value = quote!(v.$(ident(field.as_str())));
			free_parts.extend(free.selected(id, Some("v"), ty, value)?);
		}
		let mut determined: Vec<(String, Tokens, bool)> = Vec::new();
		for (field, value) in &virtuals {
			let read = fields.iter().any(|(_, ty)| {
				ty.args.iter().any(|(_, arg)| {
					arg.as_field().and_then(|f| f.0.first()).is_some_and(|item| {
						matches!(&item.segment, FieldRefSegment::Down { to, .. } if to == *field)
					})
				})
			});
			if value.is_none() || !read {
				continue;
			}
			let (_, ty) = native
				.fields
				.iter()
				.find(|(n, _)| n == *field)
				.ok_or_else(|| anyhow!("virtual field {field:?} has no type"))?;
			let declared = cx
				.native(cx.resolve(ty.target)?)
				.is_some_and(|n| cx.reg.codegen_as::<LeanModel>(n).is_some());
			determined.push((ident(field.as_str()), cx.name(ty.target), declared));
		}
		quote_in! { out =>
			theorem $name.virtual_fields_select (v : $name) : $name.Selected v := by
				cases v with
				| mk$(for binder in &binders => $[' ']$binder) =>
					$(for field in &cases => cases $field <;>$[' '])simp
			$['\n']
		}
		if !determined.is_empty() {
			quote_in! { out =>
				theorem $name.virtual_fields_determined $(for (field, ty, _) in &determined join ($[' ']) => ($field : $ty)) (v : $name) : $(for part in free_parts join ($[' ']$("/\\")$[' ']) => $part) -> $(for (field, _, _) in &determined join ($[' ']$("/\\")$[' ']) => $field = $name.$field v) := by
					intro h
					cases v with
					| mk$(for binder in &binders => $[' ']$binder) =>
						$(for field in &cases => cases $field <;>$[' '])$(for (field, _, declared) in &determined => $(if *declared => cases $field <;>$[' ']))simp_all <;> (rename_i x; cases x; simp_all)
				$['\n']
			}
		}
		Ok(out)
	}
}

type Arm<'a> = &'a (Ident, mir::Type);

enum Tag<'a> {
	Consts {
		arms: Vec<(Arm<'a>, &'a Value)>,
		thrown: Vec<&'a Value>,
		rest_thrown: bool,
	},
	Patterns(Vec<(Option<Arm<'a>>, &'a Pattern)>),
}

fn tag<'a>(cx: &ModelCx, native: &'a mir::NativeType) -> Result<Option<(&'a Expr, Tag<'a>)>> {
	let Some((_, tag)) = native.ref_args.iter().find(|(n, _)| n.as_str() == "tag") else {
		return Ok(None);
	};
	let mut consts = Vec::new();
	let mut thrown = Vec::new();
	let mut rest_thrown = false;
	let mut patterns = Vec::new();
	let items = native
		.body
		.iter()
		.filter(|item| matches!(item.kind.as_str(), "variant" | "default"));
	for (item, arm) in items.zip(&native.fields) {
		let (variant, ty) = arm;
		let never = cx.is_never(ty.target);
		if never && item.kind.as_str() == "default" {
			rest_thrown = true;
			continue;
		}
		let matched = Some(item)
			.filter(|item| item.kind.as_str() == "variant")
			.and_then(|item| item.args.iter().find(|(n, _)| n.as_str() == "match"))
			.map(|(_, e)| e)
			.ok_or_else(|| anyhow!("variant {variant:?} has no `match`"))?;
		match (matched, never) {
			(Expr::Const(v) | Expr::Pattern(Pattern::Const(v)), false) => consts.push((arm, v)),
			(Expr::Const(v) | Expr::Pattern(Pattern::Const(v)), true) => thrown.push(v),
			(Expr::Pattern(Pattern::Wildcard), true) => rest_thrown = true,
			(Expr::Pattern(p), false) => patterns.push((Some(arm), p)),
			(Expr::Pattern(p), true) => patterns.push((None, p)),
			(other, _) => bail!("variant {variant:?} matches {other:?}, which is not modelled"),
		}
	}
	if !patterns.is_empty() {
		ensure!(
			thrown.is_empty(),
			"a union that matches patterns throws on a pattern or by default, not on a constant"
		);
	}
	Ok(Some((
		tag,
		match (consts.is_empty(), patterns.is_empty()) {
			(false, true) => Tag::Consts {
				arms: consts,
				thrown,
				rest_thrown,
			},
			(true, false) => Tag::Patterns(patterns),
			(true, true) => bail!("every arm of the union throws, there is nothing to model"),
			_ => bail!("a union matches either constants or patterns"),
		},
	)))
}

impl Model for Union {
	fn selects(&self, cx: &ModelCx, _id: TypeId, native: &mir::NativeType) -> Result<bool> {
		Ok(tag(cx, native)?.is_some())
	}
	fn virtual_value(
		&self,
		cx: &ModelCx,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		value: &Tokens,
	) -> Result<Option<Tokens>> {
		if name.as_str() != "tag" {
			return Ok(None);
		}
		ensure!(
			matches!(tag(cx, native)?, Some((_, Tag::Consts { .. }))),
			"{:?} has no tag to read back: its variants match patterns",
			cx.types[id].name
		);
		Ok(Some(quote!(($(cx.name(id)).tag $value))))
	}
}

struct Row<'a> {
	variant: String,
	arm: Tokens,
	value: Tokens,
	raw: &'a Value,
}

struct Consts<'a> {
	tag_ty: TypeId,
	rows: Vec<Row<'a>>,
	thrown: Vec<Tokens>,
	rest_thrown: bool,
}

fn consts<'a>(cx: &ModelCx, native: &'a mir::NativeType) -> Result<Option<Consts<'a>>> {
	let Some((
		tag,
		Tag::Consts {
			arms,
			thrown,
			rest_thrown,
		},
	)) = tag(cx, native)?
	else {
		return Ok(None);
	};
	let tag_ty = tag.ty().ok_or_else(|| anyhow!("the tag has no type"))?;
	let mut rows = Vec::new();
	for ((variant, ty), raw) in arms {
		ensure!(
			!cx.selects(ty.target)?,
			"variant {variant:?} holds a tagged value under a constant tag, which is not modelled"
		);
		let head = ident(variant.as_str());
		rows.push(Row {
			arm: if cx.is_void(ty.target) {
				quote!(.$(&head))
			} else {
				quote!(.$(&head) _)
			},
			variant: head,
			value: cx.value(raw)?,
			raw,
		});
	}
	let thrown = thrown
		.into_iter()
		.map(|raw| cx.value(raw))
		.collect::<Result<Vec<_>>>()?;
	Ok(Some(Consts {
		tag_ty,
		rows,
		thrown,
		rest_thrown,
	}))
}

impl StructCodegen<Lean, LeanModel> for Union {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let (id, native) = (ctx.id, ctx.native);
		let declaration = cx.inductive(id, native);
		let Some(Consts { tag_ty, rows, .. }) = consts(&cx, native)? else {
			return Ok(declaration);
		};
		let name = &cx.name(id);
		let tag_name = &cx.name(tag_ty);
		let numeric = rows
			.iter()
			.all(|row| matches!(row.raw, Value::Unsigned(_) | Value::Signed(_)));
		let select: Tokens = if numeric {
			quote! {
				$(for row in &rows join ($['\r']) =>
					if tag = $(&row.value) then Option.some .$(&row.variant) else)
				Option.none
			}
		} else {
			let exhaustive = match rows.first().map(|row| row.raw) {
				Some(Value::Bool(_)) => {
					rows.iter().any(|row| matches!(row.raw, Value::Bool(false)))
						&& rows.iter().any(|row| matches!(row.raw, Value::Bool(true)))
				}
				_ => {
					let resolved = cx.resolve(tag_ty)?;
					let all = cx.native(resolved).map_or(0, |n| n.fields.len());
					let named: BTreeSet<String> =
						rows.iter().map(|row| format!("{:?}", row.raw)).collect();
					named.len() == all
				}
			};
			quote! {
				match tag with
				$(for row in &rows join ($['\r']) =>
					| $(&row.value) => Option.some .$(&row.variant))
				$(if !exhaustive => | _ => Option.none)
			}
		};
		Ok(quote! {
			$declaration
			$['\n']
			inductive $name.Arm where
				$(for row in &rows join ($['\r']) => | $(&row.variant))
			$['\n']
			def $name.arm : $name -> $name.Arm
				$(for row in &rows join ($['\r']) => | $(&row.arm) => .$(&row.variant))
			$['\n']
			def $name.tag : $name -> $tag_name
				$(for row in &rows join ($['\r']) => | $(&row.arm) => $(&row.value))
			$['\n']
			def $name.select (tag : $tag_name) : Option $name.Arm :=
				$select
		})
	}
	fn construct(
		&self,
		cx: &LowerCx<Lean>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		model::variant(cx, id, c)
	}
}

impl FunctionCodegen<Lean, Selection, LeanModel> for Union {
	fn functions(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let (id, native) = (ctx.id, ctx.native);
		let name = &cx.name(id);
		let Some((tag, matches)) = tag(&cx, native)? else {
			return Ok(Tokens::new());
		};
		let tag_value = cx.expr(id, None, tag)?;
		let params = &cx.params(id);
		Ok(match matches {
			Tag::Consts { thrown, .. } => {
				let thrown = thrown
					.into_iter()
					.map(|raw| cx.value(raw))
					.collect::<Result<Vec<_>>>()?;
				let tag_ty = tag
					.ty()
					.ok_or_else(|| anyhow!("the tag of {:?} has no type", cx.types[id].name))?;
				let tag_name = &cx.name(tag_ty);
				quote! {
					theorem $name.select_tag (v : $name) : $name.select v.tag = Option.some v.arm := by
						cases v <;> rfl
					$['\n']
					theorem $name.select_determines (tag : $tag_name) (v : $name) : $name.select tag = Option.some v.arm -> tag = v.tag := by
						intro h
						cases v <;> simp only [$name.select, $name.arm] at h <;> ($("repeat'") split at h) <;> simp_all [$name.tag]
					$['\n']
					@[simp] theorem $name.select_iff (tag : $tag_name) (v : $name) : $name.select tag = Option.some v.arm <-> tag = v.tag :=
						Iff.intro ($name.select_determines tag v) (fun h => by subst h; exact $name.select_tag v)
					$['\n']
					@[simp] def $name.Selected$params (v : $name) : Prop :=
						$name.select $tag_value = Option.some v.arm
					$['\n']
					$(if !thrown.is_empty() {
						theorem $name.select_thrown : $(for value in &thrown join ($[' ']$("/\\")$[' ']) => $name.select $value = Option.none) := by
							simp [$name.select]
						$['\n']
					})
				}
			}
			Tag::Patterns(patterns) => {
				let mut rows = Vec::new();
				let live = patterns.iter().rposition(|(arm, _)| arm.is_some()).map_or(0, |at| at + 1);
				for (arm, pattern) in &patterns[..live] {
					let Some((variant, ty)) = arm else {
						rows.push((cx.pattern(pattern, false)?, quote!(_), quote!(False)));
						continue;
					};
					let holds = if cx.is_void(ty.target) {
						None
					} else {
						cx.selected(id, None, ty, quote!(value))?
					};
					let head = ident(variant.as_str());
					let value: Tokens = match (&holds, cx.is_void(ty.target)) {
						(_, true) => quote!(.$head),
						(Some(_), false) => quote!(.$head value),
						(None, false) => quote!(.$head _),
					};
					let pattern = cx.pattern(pattern, holds.is_some())?;
					rows.push((pattern, value, holds.unwrap_or_else(|| quote!(True))));
				}
				quote! {
					@[simp] def $name.Selected$params (v : $name) : Prop :=
						match $tag_value, v with
						$(for (pattern, value, holds) in rows join ($['\r']) =>
							| $pattern, $value => $holds)
						| _, _ => False
					$['\n']
				}
			}
		})
	}
}

impl FunctionCodegen<Lean, Totality, LeanModel> for Union {
	fn functions(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let Some(Consts {
			tag_ty,
			thrown,
			rest_thrown,
			..
		}) = consts(&cx, ctx.native)?
		else {
			return Ok(Tokens::new());
		};
		let name = &cx.name(ctx.id);
		let tag_name = &cx.name(tag_ty);
		let none: Tokens = match thrown.is_empty() {
			true => quote!(Not ($name.select tag = Option.none)),
			false => quote!($name.select tag = Option.none -> $(for value in &thrown join ($[' ']$("\\/")$[' ']) => tag = $value)),
		};
		Ok(quote! {
			$(if !rest_thrown {
				theorem $name.select_total (tag : $tag_name) : $none := by
					first | (cases tag <;> simp [$name.select]; done) | (revert tag; decide)
				$['\n']
			})
			theorem $name.tag_injective (a b : $name) : a.tag = b.tag -> a.arm = b.arm := by
				cases a <;> cases b <;> simp [$name.tag, $name.arm]
			$['\n']
		})
	}
}
