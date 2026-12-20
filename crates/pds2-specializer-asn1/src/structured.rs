use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::generator::common::local;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, VALUE,
};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, deref_slot, error, rules, tag_list, tag_pattern, tlv_functions};
use crate::tags::{Tags, distinct, own, show_tags, tags, value};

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

fn sequence_defaults(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let mut out = Vec::new();
	for (item, (name, ty)) in ctx.core.native.body.iter().zip(ctx.core.native.fields.iter()) {
		if item.kind.as_str() == "default"
			&& let Some(def) = item.arg("value")
		{
			let fname = ctx.core.field(name.as_str());
			let coerced = ctx.core.elab.coerce(def.clone(), ty.target)?;
			let value = (ctx.core.lower)(&coerced, false)?;
			out.push(quote! {
				fn $(format!("default_{fname}"))() -> $(ctx.core.names.ty(ty.target)) {
					$value
				}
			});
		}
	}
	Ok(out)
}

impl StructLowering for Sequence {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if let Some(types) = env.types {
			own(types, env.id)?.context("a sequence has a tag")?;
			let members = self.members(types, env.native)?;
			let fields = members
				.into_iter()
				.map(|m| {
					let inner = Type::ref_boxable(m.ty.target, m.name.clone(), BoxCost::High);
					let ty = match m.presence {
						Presence::Optional => Type::option(inner),
						Presence::Required | Presence::Default(_) => inner,
					};
					Field::named(m.name.clone(), ty)
				})
				.collect();
			return Ok(StructIr::nominal(Type::product(fields)).with_supports_view(false));
		}
		let fields = env
			.native
			.fields
			.iter()
			.map(|(n, ty)| Field::named(n.clone(), Type::ref_boxable(ty.target, n.clone(), BoxCost::High)))
			.collect();
		Ok(StructIr::nominal(Type::product(fields)).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Sequence);
pds2_core::delegate_lean_struct_ir!(Sequence);
pds2_core::delegate_rust_struct_ir!(Sequence, extra: sequence_defaults);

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

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Sequence {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Sequence {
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

#[derive(Clone, Copy)]
pub struct SequenceOf {
	pub set: bool,
}

impl AstHir for SequenceOf {}

impl StructLowering for SequenceOf {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let item = value(env.native)?;
		if let Some(types) = env.types {
			own(types, env.id)?.context("a sequence of has a tag")?;
			tags(types, item.target).context("item")?;
		}
		Ok(
			StructIr::alias(Type::seq(Type::ref_indirect(
				item.target,
				Some(Ident::new(VALUE)),
			)))
			.with_supports_view(false),
		)
	}
}

pds2_core::delegate_layout_ir!(SequenceOf);
pds2_core::delegate_value_model_ir!(SequenceOf);
pds2_core::delegate_lean_struct_ir!(SequenceOf);
pds2_core::delegate_rust_struct_ir!(SequenceOf);

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for SequenceOf {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl SequenceOf {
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

impl pds2_core::codec::CodecLowering for Sequence {
	fn lower(&self, cx: &pds2_core::codec::LoweringCx) -> Result<pds2_core::codec::CodecIr> {
		use pds2_core::codec::builder::{eq, int, int_cmp, not, unit};
		use pds2_core::codec::{
			Block, CodecError, CmpOp, ConstructKind, IrConst, IrExpr, IrPattern, IrType, MirScope,
			Op,
		};
		use crate::wire::{Asn1Op, extern_op};

		let der = cx.codec == "der";
		let name = cx.name(cx.id);
		let members = self.members(cx.types, cx.native)?;
		let own = own(cx.types, cx.id)?.context("a sequence has a tag")?;

		// Encode
		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let parts = enc.let_mut(
			"parts",
			IrType::List(Box::new(IrType::Bytes)),
			IrExpr::Const(IrConst::EmptyList(IrType::Bytes)),
		);
		let mut flat_cap = enc.sub();
		for m in &members {
			let opt = IrExpr::OptRecordField {
				base: Box::new(IrExpr::SelfVal),
				field: m.name.clone(),
			};
			let val_var = cx.fresh_var();
			let mut present_blk = if self.set { enc.sub() } else { flat_cap.sub() };
			let mut emit_blk = present_blk.sub();
			if self.set {
				let mut part_blk = emit_blk.sub();
				cx.encode_use(&mut part_blk, m.ty, IrExpr::Var(val_var), &enc_scope)?;
				let part = emit_blk.let_(
					"part",
					IrType::Bytes,
					Op::CaptureEncode {
						wire: pds2_core::specializer::Wire::Bytes,
						body: part_blk.finish_unit(),
					},
				);
				emit_blk.assign(
					parts,
					IrExpr::ListPush {
						list: Box::new(IrExpr::Var(parts)),
						item: Box::new(part),
					},
				);
			} else {
				cx.encode_use(&mut emit_blk, m.ty, IrExpr::Var(val_var), &enc_scope)?;
			}
			if let Presence::Default(d) = m.presence {
				let def = mir::ConstVal::from_expr(&default_value(cx.elab, m, d)?)?;
				present_blk.do_(Op::If {
					cond: not(eq(IrExpr::Var(val_var), IrExpr::Const(IrConst::Pds(def)))),
					then_blk: emit_blk.finish_unit(),
					else_blk: Block::empty(),
				});
			} else {
				present_blk.do_(Op::If {
					cond: IrExpr::Const(IrConst::Bool(true)),
					then_blk: emit_blk.finish_unit(),
					else_blk: Block::empty(),
				});
			}
			let mut absent_blk = if self.set { enc.sub() } else { flat_cap.sub() };
			if matches!(m.presence, Presence::Required) {
				absent_blk.fail(CodecError::message(format!(
					"{name} needs member {:?}",
					m.name
				)));
			}
			let op = Op::Match {
				scrutinee: opt,
				arms: vec![
					(
						IrPattern::Some(Box::new(IrPattern::Bind(
							val_var,
							IrType::Pds(m.ty.target),
						))),
						present_blk.finish_unit(),
					),
					(IrPattern::None, absent_blk.finish_unit()),
				],
			};
			if self.set {
				enc.do_(op);
			} else {
				flat_cap.do_(op);
			}
		}
		let content = if self.set {
			enc.let_(
				"content",
				IrType::Bytes,
				extern_op(
					Asn1Op::WriteSet {
						der,
						set_of: false,
					},
					vec![IrExpr::Var(parts)],
				),
			)
		} else {
			enc.let_(
				"content",
				IrType::Bytes,
				Op::CaptureEncode {
					wire: pds2_core::specializer::Wire::Bytes,
					body: flat_cap.finish_unit(),
				},
			)
		};
		enc.do_(extern_op(Asn1Op::PutTlv { own }, vec![content]));

		// Decode
		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let el = dec.let_(
			"el",
			IrType::Tuple(vec![IrType::Bytes, IrType::Bytes, IrType::Bool]),
			extern_op(
				Asn1Op::ExpectTlv {
					own,
					der,
					constructed: Some(true),
					name: name.clone(),
				},
				vec![],
			),
		);
		let content_bytes = IrExpr::TupleGet {
			tuple: Box::new(el),
			index: 0,
		};
		let mut sub = dec.sub();
		let mut slots = Vec::with_capacity(members.len());
		for m in &members {
			let s = sub.let_mut(
				format!("m_{}", m.name.as_str()),
				IrType::Option(Box::new(IrType::Pds(m.ty.target))),
				IrExpr::Const(IrConst::None(IrType::Pds(m.ty.target))),
			);
			slots.push(s);
		}
		if self.set {
			let last_tag = sub.let_mut(
				"last_tag",
				IrType::Option(Box::new(IrType::INT)),
				IrExpr::Const(IrConst::None(IrType::INT)),
			);
			let mut loop_blk = sub.sub();
			let rem = loop_blk.let_("rem", IrType::INT, Op::Remaining);
			loop_blk.if_then(int_cmp(CmpOp::Eq, rem, int(0)), |b| {
				b.break_(unit());
				Ok(())
			})?;
			let arm_tags = members.iter().map(|m| m.tags.clone()).collect();
			let peeked = loop_blk.let_(
				"peeked",
				IrType::Tuple(vec![IrType::INT, IrType::INT]),
				extern_op(
					Asn1Op::PeekArm {
						arms: arm_tags,
						name: name.clone(),
					},
					vec![],
				),
			);
			let idx = IrExpr::TupleGet {
				tuple: Box::new(peeked.clone()),
				index: 0,
			};
			let tag = IrExpr::TupleGet {
				tuple: Box::new(peeked),
				index: 1,
			};
			if der {
				let prev_v = cx.fresh_var();
				let mut check_blk = loop_blk.sub();
				check_blk.guard(
					int_cmp(CmpOp::Lt, IrExpr::Var(prev_v), tag.clone()),
					CodecError::runtime_ctx("UnsortedSet", "DER orders set members by tag"),
				);
				loop_blk.do_(Op::Match {
					scrutinee: IrExpr::Var(last_tag),
					arms: vec![
						(
							IrPattern::Some(Box::new(IrPattern::Bind(prev_v, IrType::INT))),
							check_blk.finish_unit(),
						),
						(IrPattern::None, Block::empty()),
					],
				});
			}
			loop_blk.assign(last_tag, IrExpr::Some(Box::new(tag)));
			let mut arms = Vec::with_capacity(members.len() + 1);
			for (i, m) in members.iter().enumerate() {
				let mut arm = loop_blk.sub();
				arm.guard(
					not(IrExpr::IsSome(Box::new(IrExpr::Var(slots[i])))),
					CodecError::message(format!("member {:?} is repeated", m.name)),
				);
				let val = cx.decode_use(&mut arm, m.name.as_str(), m.ty, &dec_scope)?;
				if let Presence::Default(d) = m.presence
					&& der
				{
					let def = mir::ConstVal::from_expr(&default_value(cx.elab, m, d)?)?;
					arm.guard(
						not(eq(val.clone(), IrExpr::Const(IrConst::Pds(def)))),
						CodecError::runtime_ctx(
							"DefaultEncoded",
							format!("DER leaves out {:?} when it holds its default", m.name),
						),
					);
				}
				arm.assign(slots[i], IrExpr::Some(Box::new(val)));
				arms.push((IrPattern::Const(IrConst::Int(i as i128)), arm.finish_unit()));
			}
			let mut err_blk = loop_blk.sub();
			err_blk.fail(CodecError::runtime("NoArmMatched"));
			arms.push((IrPattern::Wildcard, err_blk.finish_unit()));
			loop_blk.do_(Op::Match {
				scrutinee: idx,
				arms,
			});
			sub.do_(Op::Loop {
				body: loop_blk.finish_unit(),
			});
		} else {
			for (i, m) in members.iter().enumerate() {
				let mut decode_blk = sub.sub();
				let val = cx.decode_use(&mut decode_blk, m.name.as_str(), m.ty, &dec_scope)?;
				if let Presence::Default(d) = m.presence
					&& der
				{
					let def = mir::ConstVal::from_expr(&default_value(cx.elab, m, d)?)?;
					decode_blk.guard(
						not(eq(val.clone(), IrExpr::Const(IrConst::Pds(def)))),
						CodecError::runtime_ctx(
							"DefaultEncoded",
							format!("DER leaves out {:?} when it holds its default", m.name),
						),
					);
				}
				decode_blk.assign(slots[i], IrExpr::Some(Box::new(val)));
				match m.presence {
					Presence::Required => {
						sub.do_(Op::If {
							cond: IrExpr::Const(IrConst::Bool(true)),
							then_blk: decode_blk.finish_unit(),
							else_blk: Block::empty(),
						});
					}
					Presence::Optional | Presence::Default(_) => {
						let starts = sub.let_(
							"starts",
							IrType::Bool,
							extern_op(
								Asn1Op::StartsWith {
									tags: m.tags.clone(),
								},
								vec![],
							),
						);
						sub.do_(Op::If {
							cond: starts,
							then_blk: decode_blk.finish_unit(),
							else_blk: Block::empty(),
						});
					}
				}
			}
			sub.do_(extern_op(Asn1Op::CheckDone { name: name.clone() }, vec![]));
		}

		let mut sparse = Vec::with_capacity(members.len());
		for (i, m) in members.iter().enumerate() {
			match m.presence {
				Presence::Required => {
					sub.guard(
						IrExpr::IsSome(Box::new(IrExpr::Var(slots[i]))),
						CodecError::message(format!("{name} lacks member {:?}", m.name)),
					);
					sparse.push((m.name.clone(), IrExpr::Var(slots[i])));
				}
				Presence::Optional => {
					sparse.push((m.name.clone(), IrExpr::Var(slots[i])));
				}
				Presence::Default(d) => {
					let def = mir::ConstVal::from_expr(&default_value(cx.elab, m, d)?)?;
					sparse.push((
						m.name.clone(),
						IrExpr::Some(Box::new(IrExpr::UnwrapOr {
							opt: Box::new(IrExpr::Var(slots[i])),
							default: Box::new(IrExpr::Const(IrConst::Pds(def))),
						})),
					));
				}
			}
		}
		let built = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::SparseRecord(sparse),
		};
		let decoded = dec.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(cx.id), IrType::INT]),
			Op::DecodeFrom {
				wire: pds2_core::specializer::Wire::Bytes,
				buf: content_bytes,
				body: sub.finish(built),
			},
		);
		let ret = IrExpr::TupleGet {
			tuple: Box::new(decoded),
			index: 0,
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl pds2_core::codec::CodecLowering for SequenceOf {
	fn lower(&self, cx: &pds2_core::codec::LoweringCx) -> Result<pds2_core::codec::CodecIr> {
		use pds2_core::codec::builder::{int, int_cmp, unit};
		use pds2_core::codec::{
			Block, CodecError, CmpOp, ConstructKind, IrConst, IrExpr, IrPattern, IrType, MirScope,
			Op,
		};
		use crate::wire::{Asn1Op, extern_op};

		let der = cx.codec == "der";
		let name = cx.name(cx.id);
		let own = own(cx.types, cx.id)?.context("a sequence of has a tag")?;
		let item = value(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let content = if self.set {
			let parts = enc.let_mut(
				"parts",
				IrType::List(Box::new(IrType::Bytes)),
				IrExpr::Const(IrConst::EmptyList(IrType::Bytes)),
			);
			enc.for_each(
				IrExpr::AsList(Box::new(IrExpr::SelfVal)),
				"item",
				IrType::Pds(item.target),
				|b, elem, _| {
					let mut cap = b.sub();
					cx.encode_use(&mut cap, item, elem, &enc_scope)?;
					let part = b.let_(
						"part",
						IrType::Bytes,
						Op::CaptureEncode {
							wire: pds2_core::specializer::Wire::Bytes,
							body: cap.finish_unit(),
						},
					);
					b.assign(
						parts,
						IrExpr::ListPush {
							list: Box::new(IrExpr::Var(parts)),
							item: Box::new(part),
						},
					);
					Ok(())
				},
			)?;
			enc.let_(
				"content",
				IrType::Bytes,
				extern_op(
					Asn1Op::WriteSet { der, set_of: true },
					vec![IrExpr::Var(parts)],
				),
			)
		} else {
			let mut cap = enc.sub();
			cap.for_each(
				IrExpr::AsList(Box::new(IrExpr::SelfVal)),
				"item",
				IrType::Pds(item.target),
				|b, elem, _| cx.encode_use(b, item, elem, &enc_scope),
			)?;
			enc.let_(
				"content",
				IrType::Bytes,
				Op::CaptureEncode {
					wire: pds2_core::specializer::Wire::Bytes,
					body: cap.finish_unit(),
				},
			)
		};
		enc.do_(extern_op(Asn1Op::PutTlv { own }, vec![content]));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let el = dec.let_(
			"el",
			IrType::Tuple(vec![IrType::Bytes, IrType::Bytes, IrType::Bool]),
			extern_op(
				Asn1Op::ExpectTlv {
					own,
					der,
					constructed: Some(true),
					name,
				},
				vec![],
			),
		);
		let content_bytes = IrExpr::TupleGet {
			tuple: Box::new(el),
			index: 0,
		};
		let mut sub = dec.sub();
		let items = sub.let_mut(
			"items",
			IrType::List(Box::new(IrType::Pds(item.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(item.target))),
		);
		let prev = sub.let_mut(
			"prev",
			IrType::Option(Box::new(IrType::Bytes)),
			IrExpr::Const(IrConst::None(IrType::Bytes)),
		);
		let mut loop_blk = sub.sub();
		let rem = loop_blk.let_("rem", IrType::INT, Op::Remaining);
		loop_blk.if_then(int_cmp(CmpOp::Eq, rem, int(0)), |b| {
			b.break_(unit());
			Ok(())
		})?;
		let mut m = loop_blk.sub();
		let v = cx.decode_use(&mut m, "item", item, &dec_scope)?;
		let measured = loop_blk.let_(
			"measured",
			IrType::Tuple(vec![IrType::Pds(item.target), IrType::Bytes]),
			Op::MeasureRead { body: m.finish(v) },
		);
		let val = IrExpr::TupleGet {
			tuple: Box::new(measured.clone()),
			index: 0,
		};
		let raw = IrExpr::TupleGet {
			tuple: Box::new(measured),
			index: 1,
		};
		if self.set && der {
			let pv = cx.fresh_var();
			let mut check_blk = loop_blk.sub();
			check_blk.guard(
				IrExpr::BytesCmp {
					op: CmpOp::Le,
					lhs: Box::new(IrExpr::Var(pv)),
					rhs: Box::new(raw.clone()),
				},
				CodecError::runtime_ctx(
					"UnsortedSet",
					"DER orders set of items by their encoding",
				),
			);
			loop_blk.do_(Op::Match {
				scrutinee: IrExpr::Var(prev),
				arms: vec![
					(
						IrPattern::Some(Box::new(IrPattern::Bind(pv, IrType::Bytes))),
						check_blk.finish_unit(),
					),
					(IrPattern::None, Block::empty()),
				],
			});
		}
		loop_blk.assign(prev, IrExpr::Some(Box::new(raw)));
		loop_blk.assign(
			items,
			IrExpr::ListPush {
				list: Box::new(IrExpr::Var(items)),
				item: Box::new(val),
			},
		);
		sub.do_(Op::Loop {
			body: loop_blk.finish_unit(),
		});
		let built = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(items))),
		};
		let decoded = dec.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(cx.id), IrType::INT]),
			Op::DecodeFrom {
				wire: pds2_core::specializer::Wire::Bytes,
				buf: content_bytes,
				body: sub.finish(built),
			},
		);
		let ret = IrExpr::TupleGet {
			tuple: Box::new(decoded),
			index: 0,
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
