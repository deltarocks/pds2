mod ir;
#[cfg(not(prefer_ir))]
mod rust;
#[cfg(not(prefer_ir))]
mod ts;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust as grust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use pds2_core::ast::Ident;
use pds2_core::generator::common::scalar_of;
use pds2_core::generator::layout::{self, Layout};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
#[cfg(prefer_ir)]
use pds2_core::specializer::{CodecCx, FunctionCodegen, RustCx, RustRepr, RustWireCodec, TsWireCodec};
use pds2_core::specializer::{AstHir, BoxCost, LowerCx, Scalar, StructCodegen, TsCx, TsDefault};
use pds2_core::struct_ir::{
	Field, FieldDefault, StructEnv, StructIr, StructLowering, SumRepr, Type, Variant,
};

#[derive(Clone, Copy)]
pub struct Message;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wire {
	Varint = 0,
	I64 = 1,
	Len = 2,
	I32 = 5,
}

pub enum Label<'a> {
	Required,
	Implicit,
	Optional,
	Repeated,
	Oneof(&'a str),
}

#[derive(Clone, Copy)]
pub enum Zero {
	Scalar(Scalar),
	Enum(TypeId),
}

pub struct MessageField<'a> {
	pub name: &'a Ident,
	pub number: u32,
	pub label: Label<'a>,
	pub ty: &'a mir::Type,
}

fn is_message(native: &mir::NativeType) -> bool {
	matches!(&native.specializer, Some((s, _)) if s.as_str() == "message")
}

pub(super) fn embedded_message(types: &TypeMap, u: &mir::Type) -> Option<(TypeId, Vec<TypeId>)> {
	let mut chain = vec![u.target];
	let mut id = u.target;
	while let TypeKind::Alias(t) = &types[id].kind {
		id = t.target;
		chain.push(id);
	}
	match &types[id].kind {
		TypeKind::Native(n) if is_message(n) => Some((id, chain)),
		_ => None,
	}
}

pub fn view(native: &mir::NativeType) -> Option<Vec<MessageField<'_>>> {
	if !is_message(native) {
		return None;
	}
	native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let number = match item.constant("number")? {
				Value::Signed(n) => u32::try_from(*n).ok()?,
				Value::Unsigned(n) => u32::try_from(*n).ok()?,
				_ => return None,
			};
			let label = match item.kind.as_str() {
				"field" => Label::Required,
				"implicit" => Label::Implicit,
				"optional" => Label::Optional,
				"repeated" => Label::Repeated,
				"oneof" => match item.constant("group")? {
					Value::String(g) => Label::Oneof(g),
					_ => return None,
				},
				_ => return None,
			};
			Some(MessageField {
				name,
				number,
				label,
				ty,
			})
		})
		.collect()
}

pub fn zero_of(types: &TypeMap, id: TypeId) -> Result<Zero> {
	if let Some(s) = scalar_of(types, id) {
		return Ok(Zero::Scalar(s));
	}
	let mut target = id;
	while let TypeKind::Alias(t) = &types[target].kind {
		target = t.target;
	}
	match &types[target].kind {
		TypeKind::Native(n) if crate::enumeration::view(n).is_some() => Ok(Zero::Enum(target)),
		_ => bail!(
			"{} has no zero value, an implicit field holds a scalar or an enum",
			types[id].name.readable_name()
		),
	}
}

pub fn zero(elab: &Elaborator, id: TypeId) -> Result<Expr> {
	let value = match zero_of(elab.types, id)? {
		Zero::Scalar(Scalar::Bool) => Value::Bool(false),
		Zero::Scalar(Scalar::String) => Value::String(String::new()),
		Zero::Scalar(Scalar::Bytes) => Value::Bytes(vec![]),
		Zero::Scalar(Scalar::F32 | Scalar::F64) => Value::Float(0.0),
		Zero::Scalar(_) | Zero::Enum(_) => Value::Signed(0),
	};
	elab.build(id, &Expr::Const(value))
}

#[cfg(not(prefer_ir))]
fn reaches_required(types: &TypeMap, msg: TypeId, visited: &mut Vec<TypeId>) -> bool {
	if visited.contains(&msg) {
		return false;
	}
	visited.push(msg);
	let TypeKind::Native(n) = &types[msg].kind else {
		return false;
	};
	view(n).into_iter().flatten().any(|f| match f.label {
		Label::Required => true,
		Label::Optional | Label::Oneof(_) => {
			embedded_message(types, f.ty).is_some_and(|(m, _)| reaches_required(types, m, visited))
		}
		Label::Implicit | Label::Repeated => false,
	})
}

#[cfg(not(prefer_ir))]
pub(super) fn whole(types: &TypeMap, fields: &[MessageField]) -> Vec<bool> {
	fields
		.iter()
		.map(|f| match f.label {
			Label::Required | Label::Optional | Label::Oneof(_) => embedded_message(types, f.ty)
				.is_some_and(|(m, _)| reaches_required(types, m, &mut vec![])),
			Label::Implicit | Label::Repeated => false,
		})
		.collect()
}

pub fn wire_of(types: &TypeMap, id: TypeId) -> Result<Wire> {
	let name = || types[id].name.readable_name();
	match &types[id].kind {
		TypeKind::Alias(t) => wire_of(types, t.target),
		TypeKind::Native(n) => {
			if let Some(attr) = n.attr("protobuf") {
				return Ok(match attr {
					[w] if w.as_str() == "varint" => Wire::Varint,
					[w] if w.as_str() == "i64" => Wire::I64,
					[w] if w.as_str() == "len" => Wire::Len,
					[w] if w.as_str() == "i32" => Wire::I32,
					w => bail!("{}: unknown protobuf wire type {w:?}", name()),
				});
			}
			if is_message(n) {
				return Ok(Wire::Len);
			}
			if let Some(e) = crate::enumeration::view(n) {
				return wire_of(types, e.tag.target);
			}
			bail!("{} has no protobuf wire type", name())
		}
	}
}

pub(super) struct Plan<'a> {
	pub(super) fields: Vec<MessageField<'a>>,
	pub(super) wires: Vec<Wire>,
	pub(super) groups: Vec<(&'a str, Vec<usize>)>,
	pub(super) by_number: Vec<usize>,
	#[allow(dead_code)]
	pub(super) zeros: Vec<Option<Zero>>,
}

pub(super) fn plan<'a>(types: &TypeMap, native: &'a mir::NativeType) -> Result<Plan<'a>> {
	let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
	let wires = fields
		.iter()
		.map(|f| wire_of(types, f.ty.target))
		.collect::<Result<Vec<_>>>()?;
	let zeros = fields
		.iter()
		.map(|f| match f.label {
			Label::Implicit => zero_of(types, f.ty.target)
				.with_context(|| format!("field {:?}", f.name))
				.map(Some),
			_ => Ok(None),
		})
		.collect::<Result<Vec<_>>>()?;
	let mut groups: Vec<(&str, Vec<usize>)> = Vec::new();
	for (i, f) in fields.iter().enumerate() {
		if let Label::Oneof(g) = f.label {
			match groups.iter_mut().find(|(n, _)| *n == g) {
				Some((_, members)) => members.push(i),
				None => groups.push((g, vec![i])),
			}
		}
	}
	let mut by_number: Vec<usize> = (0..fields.len()).collect();
	by_number.sort_by_key(|i| fields[*i].number);
	Ok(Plan {
		fields,
		wires,
		groups,
		by_number,
		zeros,
	})
}

fn entries<'f, 'c>(
	fields: &'f [MessageField<'f>],
	c: &'c Construction,
) -> Result<Vec<(&'f MessageField<'f>, &'c Expr)>> {
	let Construction::Record(given) = c else {
		bail!("message is constructed from a record, got {c:?}");
	};
	given
		.iter()
		.map(|(n, e)| {
			let f = fields
				.iter()
				.find(|f| f.name == n)
				.ok_or_else(|| anyhow!("no message field {n:?}"))?;
			Ok((f, e))
		})
		.collect()
}

fn with_base(head: grust::Tokens, fields: Vec<grust::Tokens>) -> grust::Tokens {
	let base = quote!(..Default::default());
	let fits =
		layout::flat_width(&fields, 2).is_some_and(|w| w + 22 <= <Rust as Layout>::RECORD_WIDTH);
	if fields.is_empty() || fits {
		quote!($head { $(for f in fields => $f,$[' ']) $base })
	} else {
		let mut out = head;
		out.space();
		out.append("{");
		out.indent();
		for f in fields {
			out.append(f);
			out.append(",");
			out.push();
		}
		out.append(base);
		out.unindent();
		out.append("}");
		out
	}
}

impl AstHir for Message {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ctx.body
			.iter()
			.map(|f| {
				let name = f.expect_name()?;
				ensure!(
					matches!(f.constant("number"), Some(hir::Value::Number(n)) if *n > 0),
					"{name:?} needs a positive `number`"
				);
				if f.kind.as_str() == "oneof" {
					ensure!(
						matches!(f.constant("group"), Some(hir::Value::String(_))),
						"oneof {name:?} needs a `group` string"
					);
				}
				let ty =
					f.ty.clone()
						.ok_or_else(|| anyhow!("{name:?} has no type"))?;
				Ok((name.clone(), ty))
			})
			.collect()
	}
}

fn construct_rust(
	cx: &LowerCx<Rust>,
	id: TypeId,
	native: &mir::NativeType,
	c: &Construction,
) -> Result<grust::Tokens> {
	let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
	let mut parts = Vec::new();
	for (f, e) in entries(&fields, c)? {
		let value = (cx.lower)(e)?;
		let field = cx.names.field(id, f.name.as_str());
		parts.push(match f.label {
			Label::Required | Label::Implicit => {
				layout::field(&field, cx.names.slot_new(id, f.name, value))
			}
			Label::Optional => layout::field(
				&field,
				quote!(Some($(cx.names.slot_new(id, f.name, value)))),
			),
			Label::Repeated => layout::field(&field, value),
			Label::Oneof(g) => {
				let member = cx.names.slot_new(id, f.name, value);
				let group = cx.names.item(id, &cx.names.member_type(id, g));
				let variant = cx.names.variant(id, f.name.as_str());
				layout::field(
					&cx.names.field(id, g),
					quote!(Some($group::$variant($member))),
				)
			}
		});
	}
	Ok(with_base(cx.names.ty(id), parts))
}

impl StructLowering for Message {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let fields = view(env.native).ok_or_else(|| anyhow!("malformed message"))?;
		if let Some(types) = env.types {
			plan(types, env.native)?;
		}
		let mut groups: Vec<(&str, Vec<Variant>)> = Vec::new();
		for f in &fields {
			if let Label::Oneof(g) = f.label {
				let var = Variant::with_payload(
					f.name.clone(),
					Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::Low),
				);
				match groups.iter_mut().find(|(n, _)| *n == g) {
					Some((_, vs)) => vs.push(var),
					None => groups.push((g, vec![var])),
				}
			}
		}
		let mut seen_groups: Vec<&str> = Vec::new();
		let mut out = Vec::new();
		for f in &fields {
			match f.label {
				Label::Required => {
					out.push(Field::named(
						f.name.clone(),
						Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::Low),
					));
				}
				Label::Implicit => {
					let default = env
						.types
						.and_then(|types| match zero_of(types, f.ty.target).ok() {
							Some(Zero::Enum(eid)) => match &types[eid].kind {
								TypeKind::Native(en) => {
									crate::enumeration::view(en).and_then(|ev| {
										ev.values
											.iter()
											.find(|(_, n)| *n == 0)
											.map(|(name, _)| FieldDefault::Variant((*name).clone()))
									})
								}
								_ => None,
							},
							_ => None,
						})
						.unwrap_or(FieldDefault::Zero);
					out.push(
						Field::named(
							f.name.clone(),
							Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::Low),
						)
						.with_default(default),
					);
				}
				Label::Optional => {
					out.push(Field::named(
						f.name.clone(),
						Type::option(Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::Low)),
					));
				}
				Label::Repeated => {
					out.push(Field::named(
						f.name.clone(),
						Type::seq(Type::ref_indirect(f.ty.target, Some(f.name.clone()))),
					));
				}
				Label::Oneof(g) => {
					if seen_groups.contains(&g) {
						continue;
					}
					seen_groups.push(g);
					let variants = groups
						.iter()
						.find(|(n, _)| *n == g)
						.map(|(_, vs)| vs.clone())
						.unwrap_or_default();
					let gid = Ident::new(g);
					out.push(Field::named(
						gid.clone(),
						Type::option(Type::Sum {
							name: Some(gid),
							variants,
							repr: SumRepr::Tagged,
						}),
					));
				}
			}
		}
		Ok(StructIr::nominal(Type::product(out)).with_derive_default(true))
	}
}

pds2_core::delegate_rust_struct_ir!(Message, construct: construct_rust, extra: |_| Ok(Vec::new()));

impl ValueModel for Message {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::Record(given) = value else {
			bail!(
				"{} is written as a record `(field: value, ...)`",
				cx.name(id)
			);
		};
		let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
		let mut groups = Vec::new();
		let mut out = Vec::new();
		for (n, e) in given {
			let f = fields
				.iter()
				.find(|f| f.name == n)
				.ok_or_else(|| anyhow!("{} has no field {n:?}", cx.name(id)))?;
			let e = match f.label {
				Label::Repeated => {
					let Expr::List(items) = e else {
						bail!("repeated field {n:?} is written as a list `[...]`");
					};
					Expr::List(
						items
							.iter()
							.enumerate()
							.map(|(i, item)| {
								cx.coerce(item.clone(), f.ty.target)
									.with_context(|| format!("item {i}"))
							})
							.collect::<Result<_>>()
							.with_context(|| format!("field {n:?}"))?,
					)
				}
				Label::Oneof(g) => {
					ensure!(!groups.contains(&g), "oneof {g:?} is set twice, by {n:?}");
					groups.push(g);
					cx.coerce(e.clone(), f.ty.target)
						.with_context(|| format!("field {n:?}"))?
				}
				Label::Required | Label::Implicit | Label::Optional => cx
					.coerce(e.clone(), f.ty.target)
					.with_context(|| format!("field {n:?}"))?,
			};
			out.push((n.clone(), e));
		}
		for f in fields.iter().filter(|f| matches!(f.label, Label::Required)) {
			ensure!(
				given.iter().any(|(n, _)| n == f.name),
				"{} needs its required field {:?}",
				cx.name(id),
				f.name
			);
		}
		Ok(Construction::Record(out))
	}
}

#[cfg(prefer_ir)]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Message {
	fn functions(&self, ctx: &RustCx) -> Result<grust::Tokens> {
		let codec_ctx = ctx.of_codec::<C, R>();
		let mut out = pds2_core::generator::rust::codec::emit_functions(&codec_ctx)?;
		if ctx.requirements.input.is_empty()
			&& ctx.requirements.output.is_empty()
			&& ctx.requirements.size.is_empty()
		{
			let (pinput, _, presult) = codec_ctx.io();
			let lt = codec_ctx.lt();
			let this = codec_ctx.this();
			let has_args = !ctx.core.params.is_empty();
			let mut ext_params = vec![quote!(input: &mut $pinput)];
			let ap = (ctx.code.args_param)();
			if !ap.is_empty() {
				ext_params.push(ap);
			}
			ext_params.push(quote!(out: &mut $this));
			let de_args = if has_args {
				quote!(&mut __merged_in, args)
			} else {
				quote!(&mut __merged_in)
			};
			let ser_fn = codec_ctx.func("serialize");
			let de_fn = codec_ctx.func("deserialize");
			let ext_fn = codec_ctx.func("deserialize_extend");
			out.push();
			out.push();
			quote_in!(out =>
				pub fn $ext_fn$lt$(codec_ctx.de_generics())($(for p in ext_params join(, ) => $p)) -> $presult<()>$(codec_ctx.de_where()) {
					let mut __buf = crate::pds::Output::new();
					$ser_fn(out, &mut __buf)?;
					__buf.write(&input.rest());
					let __bytes = __buf.into_inner();
					let mut __merged_in = crate::pds::Input::new(&__bytes);
					*out = $de_fn($de_args)?;
					Ok(())
				}
			);
		}
		Ok(out)
	}
}

#[cfg(prefer_ir)]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Message {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let codec_ctx = ctx.of_codec::<C>();
		codec_ctx.own_io(pds2_core::specializer::Direction::Input)?;
		let mut out = pds2_core::generator::typescript::codec::emit_functions(&codec_ctx)?;
		if ctx.requirements.input.is_empty()
			&& ctx.requirements.output.is_empty()
			&& ctx.requirements.size.is_empty()
		{
			let pinput = codec_ctx.input();
			let in_ctor = ctx.core.runtime("Input");
			let out_ctor = ctx.core.runtime("Output");
			let mut ext_params = vec![quote!(input: $pinput)];
			let ap = (ctx.code.args_param)();
			if !ap.is_empty() {
				ext_params.push(ap);
			}
			ext_params.push(quote!(out: Ty));
			let mut de_args = vec![quote!(new $in_ctor(__buf.into_inner()))];
			for (n, _) in ctx.core.params {
				de_args.push(quote!($(ctx.core.arg(n.as_str()))));
			}
			let ser_fn = codec_ctx.func("serialize");
			let de_fn = codec_ctx.func("deserialize");
			let ext_fn = codec_ctx.func("deserialize_extend");
			out.push();
			out.push();
			quote_in!(out =>
				export function $ext_fn($(for p in ext_params join(, ) => $p)): void {
					const __buf = new $out_ctor();
					$ser_fn(out, __buf);
					__buf.write(input.read_rest());
					const __merged = $de_fn($(for a in de_args join(, ) => $a));
					for (const __k of Object.keys(out)) {
						delete (out as Record<string, unknown>)[__k];
					}
					Object.assign(out, __merged);
				}
			);
		}
		Ok(out)
	}
}

impl StructCodegen<JavaScript, TsDefault> for Message {
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let Plan { fields, groups, .. } = plan(ctx.core.types, ctx.core.native)?;
		let names = ctx.core.names;
		let mut decl = Vec::new();
		let mut seen = Vec::new();
		for f in &fields {
			let name = ctx.core.field(f.name.as_str());
			decl.push(match f.label {
				Label::Required | Label::Implicit => quote!($name: $(names.ty(f.ty.target));),
				Label::Optional => quote!($name?: $(names.ty(f.ty.target));),
				Label::Repeated => quote!($name?: Array<$(names.ty(f.ty.target))>;),
				Label::Oneof(g) => {
					if seen.contains(&g) {
						continue;
					}
					seen.push(g);
					let gf = ctx.core.field(g);
					let members = &groups.iter().find(|(n, _)| *n == g).expect("collected").1;
					let mut member = quote!($gf?:);
					member.indent();
					for (k, i) in members.iter().enumerate() {
						if k > 0 {
							member.push();
						}
						let f = &fields[*i];
						let v = ctx.core.variant(f.name.as_str());
						member.append(
							quote!(| { kind: $(quoted(v)); value: $(names.ty(f.ty.target)) }),
						);
					}
					member.append(";");
					member.unindent();
					member
				}
			});
		}
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(layout::block(decl));
		})
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
		let given = entries(&fields, c)?;
		let mut parts = Vec::new();
		for (f, e) in &given {
			let value = (cx.lower)(e)?;
			parts.push(match f.label {
				Label::Oneof(g) => {
					let member = layout::record(
						quote!(),
						vec![
							quote!(kind: $(quoted(cx.names.variant(id, f.name.as_str())))),
							quote!(value: $value),
						],
					);
					layout::field(&cx.names.field(id, g), member)
				}
				_ => layout::field(&cx.names.field(id, f.name.as_str()), value),
			});
		}
		for f in &fields {
			if matches!(f.label, Label::Implicit) && !given.iter().any(|(g, _)| g.name == f.name) {
				let value = (cx.lower)(&zero(cx.elab, f.ty.target)?)?;
				parts.push(layout::field(&cx.names.field(id, f.name.as_str()), value));
			}
		}
		Ok(layout::record(quote!(), parts))
	}
}

impl StructCodegen<pds2_core::lang::Lean, pds2_core::specializer::LeanModel> for Message {
	fn declare(
		&self,
		ctx: &pds2_core::specializer::NativeCx<pds2_core::lang::Lean>,
	) -> Result<pds2_core::specializer::model::Tokens> {
		let fields = view(ctx.native).ok_or_else(|| anyhow!("malformed message"))?;
		let name = ctx.names.ty(ctx.id);
		let decls: Vec<pds2_core::specializer::model::Tokens> = fields
			.iter()
			.map(|f| {
				let fname = pds2_core::specializer::model::ident(f.name.as_str());
				let fty = ctx.names.ty(f.ty.target);
				match f.label {
					Label::Required => quote!($fname : $fty),
					Label::Repeated => quote!($fname : List $fty),
					Label::Optional | Label::Implicit | Label::Oneof(_) => {
						quote!($fname : Option $fty)
					}
				}
			})
			.collect();
		Ok(quote! {
			structure $name where
				$(for d in decls join ($['\r']) => $d)
		})
	}
}
