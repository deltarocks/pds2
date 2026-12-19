use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds_bytes_runtime::asn1::{self, Tag};
use pds2_core::ast::Ident;
use pds2_core::generator::common::local;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val, const_eq};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::reflect::list_of;
use pds2_core::specializer::{CodecCx, FunctionCodegen, 
	AstHir, BoxCost, Embed, LowerCx, Members, Names, StructCodegen, NativeLayout,
	SlotVisitor, VALUE, construct_vec, list_value, vec_of_value, visit_specialization, RustCx, RustCodecCx, RustRepr,
	RustWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, deref_slot, error, rules, tag_list, tag_pattern, tlv_functions};
use crate::tags::{Tags, distinct, own, show_tags, tags, value};
use crate::wire::{done, expect, peek, put, starts, written};

#[derive(Clone, Copy)]
pub struct Sequence {
	pub set: bool,
}

#[derive(Clone, Copy)]
enum Presence<'a> {
	Required,
	Optional,
	Default(&'a Expr),
}

struct Member<'a> {
	name: &'a Ident,
	ty: &'a mir::Type,
	presence: Presence<'a>,
	tags: Tags,
}

impl Sequence {
	fn what(&self) -> &'static str {
		if self.set { "set" } else { "sequence" }
	}

	fn members<'n>(
		&self,
		types: &mir::TypeMap,
		native: &'n mir::NativeType,
	) -> Result<Vec<Member<'n>>> {
		let members = native
			.body
			.iter()
			.zip(native.fields.iter())
			.map(|(item, (name, ty))| {
				let presence = match item.kind.as_str() {
					"field" => Presence::Required,
					"optional" => Presence::Optional,
					"default" => Presence::Default(
						item.arg("value")
							.ok_or_else(|| anyhow!("default {name:?} needs a `value`"))?,
					),
					k => bail!(
						"{} item {k:?} is not field, optional or default",
						self.what()
					),
				};
				let tags = tags(types, ty.target)
					.with_context(|| format!("{} member {name:?}", self.what()))?;
				Ok(Member {
					name,
					ty,
					presence,
					tags,
				})
			})
			.collect::<Result<Vec<_>>>()?;
		if self.set {
			if let Some(m) = members.iter().find(|m| m.tags == Tags::Any) {
				bail!("set member {:?} has no tag to tell it apart by", m.name);
			}
			distinct(types, members.iter().map(|m| (m.name, m.ty.target)))?;
			return Ok(members);
		}
		for (i, m) in members.iter().enumerate() {
			if matches!(m.presence, Presence::Required) {
				continue;
			}
			for n in &members[i + 1..] {
				ensure!(
					!m.tags.overlaps(&n.tags),
					"{:?} ({}) may be absent, and {:?} ({}) can't be told apart from it",
					m.name,
					show_tags(&m.tags),
					n.name,
					show_tags(&n.tags)
				);
				if matches!(n.presence, Presence::Required) {
					break;
				}
			}
		}
		Ok(members)
	}
}

fn default_value(cx: &Elaborator, m: &Member, d: &Expr) -> Result<Expr> {
	cx.coerce(d.clone(), m.ty.target)
		.with_context(|| format!("default of {:?}", m.name))
}

impl AstHir for Sequence {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ctx.body
			.iter()
			.map(|f| {
				let name = f.expect_name()?;
				if f.kind.as_str() == "default" {
					ensure!(
						f.args.contains_key(&Ident::new("value")),
						"default {name:?} needs a `value`"
					);
				}
				let ty =
					f.ty.clone()
						.ok_or_else(|| anyhow!("{} member {name:?} has no type", self.what()))?;
				Ok((name.clone(), ty))
			})
			.collect()
	}
}

impl NativeLayout for Sequence {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		for (name, ty) in &native.fields {
			v.slot(name, ty.target, Embed::Boxable(BoxCost::High));
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		Members {
			fields: native.fields.iter().map(|(n, _)| n.clone()).collect(),
			..Default::default()
		}
	}
}

impl ValueModel for Sequence {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::Record(given) = value else {
			bail!(
				"{} is written as a record `(member: value, ...)`",
				cx.name(id)
			);
		};
		let members = self.members(cx.types, native)?;
		for (n, _) in given {
			ensure!(
				members.iter().any(|m| m.name == n),
				"{} has no member {n:?}",
				cx.name(id)
			);
		}
		let mut out = Vec::new();
		for m in &members {
			let e = given.iter().find(|(n, _)| n == m.name).map(|(_, e)| e);
			let absent = matches!(e, Some(Expr::Const(Value::UnionDescriminator(n))) if n.as_str() == "none");
			let e = match (m.presence, e) {
				(Presence::Optional, _) if absent => continue,
				(_, Some(e)) => cx
					.coerce(e.clone(), m.ty.target)
					.with_context(|| format!("member {:?}", m.name))?,
				(Presence::Required, None) => bail!("{} needs member {:?}", cx.name(id), m.name),
				(Presence::Optional, None) => continue,
				(Presence::Default(d), None) => default_value(cx, m, d)?,
			};
			out.push((m.name.clone(), e));
		}
		Ok(Construction::Record(out))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Sequence {
	fn nominal(&self) -> bool {
		true
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let Construction::Record(given) = c else {
			bail!("{} is constructed from a record, got {c:?}", self.what());
		};
		let members = self.members(cx.types, native)?;
		let mut parts = Vec::new();
		for m in &members {
			let field = cx.names.field(id, m.name.as_str());
			let value = match given.iter().find(|(n, _)| n == m.name) {
				Some((_, e)) => cx.names.slot_new(id, m.name, (cx.lower)(e)?),
				None if matches!(m.presence, Presence::Optional) => quote!(None),
				None => bail!("member {:?} has no value", m.name),
			};
			let value = match (m.presence, given.iter().any(|(n, _)| n == m.name)) {
				(Presence::Optional, true) => quote!(Some($value)),
				_ => value,
			};
			parts.push(layout::field(&field, value));
		}
		Ok(layout::record(cx.names.ty(id), parts))
	}

	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Sequence {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Sequence {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		check(ctx)?;
		let members = self.members(ctx.core.types, ctx.core.native)?;
		own(ctx.core.types, ctx.core.id)?.context("a sequence has a tag")?;
		let names = ctx.core.names;
		let f = |m: &Member| ctx.core.field(m.name.as_str());
		let default_fn = |m: &Member| format!("default_{}", f(m));
		let decls = members.iter().map(|m| {
			let slot = ctx.core.slot_ty(m.name, m.ty.target);
			match m.presence {
				Presence::Optional => quote!(pub $(f(m)): Option<$slot>,),
				_ => quote!(pub $(f(m)): $slot,),
			}
		});
		let mut defaults = Vec::new();
		for m in &members {
			if let Presence::Default(d) = m.presence {
				let value = (ctx.core.lower)(&default_value(ctx.core.elab, m, d)?, false)?;
				defaults.push(quote! {
					fn $(default_fn(m))() -> $(names.ty(m.ty.target)) {
						$value
					}
				});
			}
		}
		Ok(quote! {
			$(ctx.derive())
			pub struct $(ctx.nominal()) $(layout::block(decls.collect()))

			$(for d in defaults join($['\r']) => $d)
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let members = self.members(ctx.core.types, ctx.core.native)?;
		let own = own(ctx.core.types, ctx.core.id)?.context("a sequence has a tag")?;
		let names = ctx.core.names;
		let a = &asn1();
		let r = &rules(rules_of);
		let missing = &match self.set {
			true => Some(ctx.core.thrown("MissingRequiredField")?),
			false => None,
		};
		let unexpected = &error("UnexpectedTag");
		let f = |m: &Member| ctx.core.field(m.name.as_str());
		let default_fn = |m: &Member| format!("default_{}", f(m));
		let differs = |m: &Member| quote!($(deref_slot(ctx, m.name, quote!(_0.$(f(m))))) != $(default_fn(m))());
		let present = |m: &Member| -> rust::Tokens {
			match &m.tags {
				Tags::Any => quote!(input.remaining() > 0),
				Tags::Of(t) => quote!($a::peek_in(input, $(tag_list(t)))?),
			}
		};
		let guarded = |m: &Member, emit: &dyn Fn(rust::Tokens) -> rust::Tokens| -> rust::Tokens {
			match m.presence {
				Presence::Required => emit(quote!(&_0.$(f(m)))),
				Presence::Optional => quote! {
					if let Some(v) = &_0.$(f(m)) {
						$(emit(quote!(v)))
					}
				},
				Presence::Default(_) => quote! {
					if $(differs(m)) {
						$(emit(quote!(&_0.$(f(m)))))
					}
				},
			}
		};
		let size = if members.is_empty() {
			quote!(0)
		} else {
			let adds = members
				.iter()
				.map(|m| guarded(m, &|v| quote!(n += $(names.size_of(m.ty.target))($v);)));
			quote! {
				let mut n = 0;
				$(for s in adds join($['\r']) => $s)
				n
			}
		};
		let ser = members
			.iter()
			.map(|m| {
				guarded(m, &|v| match self.set {
					true => {
						quote!(parts.push($a::encoded(|o| $(names.serialize(m.ty.target))($v, o))?);)
					}
					false => quote!($(names.serialize(m.ty.target))($v, output)?;),
				})
			})
			.collect::<Vec<_>>();
		let ser = match (self.set, members.is_empty()) {
			(false, _) => quote! {
				$(for s in ser join($['\r']) => $s)
				Ok(())
			},
			(true, true) => quote! {
				$r::write_set(output, Vec::new());
				Ok(())
			},
			(true, false) => quote! {
				let mut parts = Vec::new();
				$(for s in ser join($['\r']) => $s)
				$r::write_set(output, parts);
				Ok(())
			},
		};
		let de_of = |m: &Member| ctx.deserialize_call(m.ty);
		let check_default = |m: &Member| {
			quote! {
				if v == $(default_fn(m))() {
					$r::default_encoded()?;
				}
			}
		};
		let built = layout::record(
			quote!(Ty),
			members
				.iter()
				.map(|m| {
					let l = local(m.name);
					let value = match (self.set, m.presence) {
						(false, Presence::Optional) => quote!($l),
						(false, _) => ctx.core.slot_new(m.name, quote!($l)),
						(true, Presence::Required) => quote!($l.ok_or_else(|| $(missing.clone().expect("a set")) { field: $(quoted(m.name.as_str())).to_owned() })?),
						(true, Presence::Optional) => quote!($l),
						(true, Presence::Default(_)) => ctx.core.slot_new(
							m.name,
							quote! {
								match $l {
									Some(v) => {
										$(check_default(m))
										v
									}
									None => $(default_fn(m))(),
								}
							},
						),
					};
					layout::field(&f(m), value)
				})
				.collect(),
		);
		let de = if self.set {
			let arms = members
				.iter()
				.map(|m| {
					let l = local(m.name);
					let Tags::Of(t) = &m.tags else {
						bail!("set member {:?} has no tag to tell it apart by", m.name);
					};
					let read = match m.presence {
						Presence::Default(_) => quote!($(de_of(m))?),
						_ => ctx.core.slot_new(m.name, quote!($(de_of(m))?)),
					};
					Ok(quote!($(tag_pattern(t)) if $(&l).is_none() => $l = Some($read),))
				})
				.collect::<Result<Vec<_>>>()?;
			quote! {
				$a::constructed(constructed)?;
				$(for m in &members join($['\r']) => let mut $(local(m.name)) = None;)
				let mut last = None;
				while let Some(tag) = $a::peek(input)? {
					$r::set_order(&mut last, tag)?;
					match tag {
						$(for arm in arms join($['\r']) => $arm)
						_ => return Err($unexpected.into()),
					}
				}
				Ok($built)
			}
		} else {
			let reads = members.iter().map(|m| {
				let l = local(m.name);
				match m.presence {
					Presence::Required => quote!(let $l = $(de_of(m))?;),
					Presence::Optional => quote! {
						let $l = match $(present(m)) {
							true => Some($(ctx.core.slot_new(m.name, quote!($(de_of(m))?)))),
							false => None,
						};
					},
					Presence::Default(_) => quote! {
						let $l = match $(present(m)) {
							true => {
								let v = $(de_of(m))?;
								$(check_default(m))
								v
							}
							false => $(default_fn(m))(),
						};
					},
				}
			});
			quote! {
				$a::constructed(constructed)?;
				$(for r in reads join($['\r']) => $r)
				Ok($built)
			}
		};
		Ok(tlv_functions(ctx, rules_of, own, Body { ser, de, size }))
	}
}

fn tag_after(input: &Input, at: usize) -> Result<Tag> {
	peek(input)?.ok_or_else(|| anyhow!("byte {at}: the input ends"))
}

impl<C: Asn1Codec> Encoder<C> for Sequence {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let members = self.members(cx.types(), v.native)?;
		let own = own(cx.types(), v.id)?.context("a sequence has a tag")?;
		let Construction::Record(given) = v.c else {
			bail!("{} is constructed from a record", cx.name(v.id));
		};
		let scope = v.scope();
		let mut parts = Vec::new();
		for m in &members {
			let Some((_, e)) = given.iter().find(|(n, _)| n == m.name) else {
				ensure!(
					!matches!(m.presence, Presence::Required),
					"{} needs member {:?}",
					cx.name(v.id),
					m.name
				);
				continue;
			};
			if let Presence::Default(d) = m.presence
				&& const_eq(e, &default_value(cx.elab, m, d)?)
			{
				continue;
			}
			let mut part = Vec::new();
			cx.encode_use(m.ty, e, &scope, &mut part)
				.with_context(|| format!("member {:?}", m.name))?;
			parts.push(part);
		}
		let content = match self.set {
			true => written(|o| {
				asn1::write_set_with(o, parts, C::RULES.der());
				Ok(())
			})?,
			false => parts.concat(),
		};
		put(out, own, &content);
		Ok(())
	}

	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction> {
		let der = C::RULES.der();
		let name = cx.name(t.id);
		let members = self.members(cx.types(), t.native)?;
		let own = own(cx.types(), t.id)?.context("a sequence has a tag")?;
		let el = expect(input, own, der, &name)?;
		ensure!(
			el.constructed,
			"{name} is constructed, but is encoded primitive"
		);
		let mut content = el.content();
		let mut read: Vec<(Ident, Expr)> = Vec::new();
		let decode =
			|m: &Member, content: &mut Input, read: &mut Vec<(Ident, Expr)>| -> Result<()> {
				let value = cx
					.decode_use(m.ty, &t.scope(), content)
					.with_context(|| format!("member {:?}", m.name))?;
				if let Presence::Default(d) = m.presence
					&& der && const_eq(&value, &default_value(cx.elab, m, d)?)
				{
					return Err(cx.elab.throw_runtime("DefaultEncoded").context(format!(
						"DER leaves out {:?} when it holds its default",
						m.name
					)));
				}
				read.push((m.name.clone(), value));
				Ok(())
			};
		if self.set {
			let mut last = None;
			while content.remaining() > 0 {
				let at = content.position();
				let tag = tag_after(&content, at)?;
				if der && last.is_some_and(|l| l >= tag) {
					return Err(cx
						.elab
						.throw_runtime("UnsortedSet")
						.context(format!("byte {at}: DER orders set members by tag")));
				}
				last = Some(tag);
				let m = members
					.iter()
					.find(|m| matches!(&m.tags, Tags::Of(of) if of.contains(&tag)))
					.ok_or_else(|| {
						anyhow!(
							"byte {at}: {name} has no member tagged {}",
							crate::tags::show(tag)
						)
					})?;
				ensure!(
					!read.iter().any(|(n, _)| n == m.name),
					"byte {at}: member {:?} is repeated",
					m.name
				);
				decode(m, &mut content, &mut read)?;
			}
		} else {
			for m in &members {
				match m.presence {
					Presence::Required => decode(m, &mut content, &mut read)?,
					_ if starts(&content, &m.tags)? => decode(m, &mut content, &mut read)?,
					_ => {}
				}
			}
			done(&content, &name)?;
		}
		let mut out = Vec::new();
		for m in &members {
			match (read.iter().position(|(n, _)| n == m.name), m.presence) {
				(Some(i), _) => out.push(read.swap_remove(i)),
				(None, Presence::Required) => bail!("{name} lacks member {:?}", m.name),
				(None, Presence::Optional) => {}
				(None, Presence::Default(d)) => {
					out.push((m.name.clone(), default_value(cx.elab, m, d)?))
				}
			}
		}
		Ok(Construction::Record(out))
	}
}

#[derive(Clone, Copy)]
pub struct SequenceOf {
	pub set: bool,
}

impl AstHir for SequenceOf {}

impl NativeLayout for SequenceOf {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Indirect, v);
	}
}

impl ValueModel for SequenceOf {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		list_value(cx, id, native, value)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for SequenceOf {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		vec_of_value(native, names)
	}

	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		construct_vec(cx, c)
	}

	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for SequenceOf {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl SequenceOf {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		check(ctx)?;
		own(ctx.core.types, ctx.core.id)?.context("a sequence of has a tag")?;
		let item = value(ctx.core.native)?;
		tags(ctx.core.types, item.target).context("item")?;
		let ty = vec_of_value(ctx.core.native, ctx.core.names).context("sequence of type")?;
		Ok(quote!(pub type Ty = $ty;))
	}
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let own = own(ctx.core.types, ctx.core.id)?.context("a sequence of has a tag")?;
		let item = value(ctx.core.native)?;
		tags(ctx.core.types, item.target).context("item")?;
		let names = ctx.core.names;
		let a = &asn1();
		let r = &rules(rules_of);
		let (pinput, _, presult) = ctx.io();
		let ser = names.serialize(item.target);
		let size = names.size_of(item.target);
		let read = ctx.deserialize_from(item, quote!(item));
		let body = match self.set {
			false => Body {
				ser: quote! {
					for v in _0.iter() {
						$ser(v, output)?;
					}
					Ok(())
				},
				de: quote! {
					$a::constructed(constructed)?;
					let mut out = Vec::new();
					while input.remaining() > 0 {
						out.push($(ctx.deserialize_call(item))?);
					}
					Ok(out)
				},
				size: quote!(_0.iter().map(|v| $size(v)).sum()),
			},
			true => Body {
				ser: quote! {
					let parts = _0
						.iter()
						.map(|v| $a::encoded(|o| $ser(v, o)))
						.collect::<$presult<Vec<_>>>()?;
					$r::write_set_of(output, parts);
					Ok(())
				},
				de: quote! {
					$a::constructed(constructed)?;
					let mut out = Vec::new();
					let mut prev = None;
					while input.remaining() > 0 {
						let item = &mut $pinput::new($r::set_of_item(input, &mut prev)?);
						out.push($read?);
						$a::done(item)?;
					}
					Ok(out)
				},
				size: quote!(_0.iter().map(|v| $size(v)).sum()),
			},
		};
		Ok(tlv_functions(ctx, rules_of, own, body))
	}
}

impl<C: Asn1Codec> Encoder<C> for SequenceOf {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let own = own(cx.types(), v.id)?.context("a sequence of has a tag")?;
		let item = value(v.native)?;
		let scope = v.scope();
		let parts = list_of(v.c)?
			.iter()
			.enumerate()
			.map(|(i, e)| {
				let mut part = Vec::new();
				cx.encode_use(item, e, &scope, &mut part)
					.with_context(|| format!("item {i}"))?;
				Ok(part)
			})
			.collect::<Result<Vec<_>>>()?;
		let content = match self.set {
			true => written(|o| {
				asn1::write_set_of_with(o, parts, C::RULES.der());
				Ok(())
			})?,
			false => parts.concat(),
		};
		put(out, own, &content);
		Ok(())
	}

	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction> {
		let der = C::RULES.der();
		let name = cx.name(t.id);
		let own = own(cx.types(), t.id)?.context("a sequence of has a tag")?;
		let item = value(t.native)?;
		let el = expect(input, own, der, &name)?;
		ensure!(
			el.constructed,
			"{name} is constructed, but is encoded primitive"
		);
		let mut content = el.content();
		let mut items = Vec::new();
		let mut prev: Option<&[u8]> = None;
		while content.remaining() > 0 {
			let at = content.position();
			let before = content.peek();
			let value = cx
				.decode_use(item, &t.scope(), &mut content)
				.with_context(|| format!("item {}", items.len()))?;
			let raw = &before[..content.position() - at];
			if self.set && der && prev.is_some_and(|p| p > raw) {
				return Err(cx
					.elab
					.throw_runtime("UnsortedSet")
					.context(format!("byte {at}: DER orders set of items by their encoding")));
			}
			prev = Some(raw);
			items.push(value);
		}
		Ok(Construction::List(items))
	}
}
