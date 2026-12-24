use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use pds2_core::ast::Ident;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrConst, IrExpr, LoweringCx,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{
	AstHir, BoxCost, FunctionCodegen, RustCx, RustRepr, RustWireCodec, VALUE, Wire,
};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

use crate::Asn1Codec;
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

pds2_core::delegate_rust_struct_ir!(Sequence);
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
		crate::content::functions(&ctx.of_codec::<C, R>(), C::RULES)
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

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for SequenceOf {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		crate::content::functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

fn missing(cx: &LoweringCx, m: &Member) -> Result<CodecError> {
	let ty = cx.thrown_id("MissingRequiredField")?;
	let mir::TypeKind::Native(error) = &cx.types[ty].kind else {
		bail!("MissingRequiredField is not declared by its fields");
	};
	let (field, field_ty) = (error.fields.iter())
		.find(|(n, _)| n.as_str() == "field")
		.context("MissingRequiredField names its field")?;
	let value = IrExpr::StringVal {
		ty: field_ty.target,
		val: Box::new(IrExpr::Const(IrConst::String(m.name.as_str().to_owned()))),
	};
	Ok(CodecError::Thrown {
		ty,
		value: Some(Box::new(IrExpr::Construct {
			ty,
			kind: ConstructKind::Record(vec![(field.clone(), value)]),
		})),
		context: Some(format!("{} lacks member {:?}", cx.name(cx.id), m.name)),
	})
}

impl CodecLowering for Sequence {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		use pds2_core::codec::builder::{eq, int, int_cmp, not, unit};
		use pds2_core::codec::{
			Block, CmpOp, IrPattern, IrType, MirScope, Op,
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
						wire: Wire::Bytes,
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
					wire: Wire::Bytes,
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
		if self.set {
			for m in &members {
				let s = sub.let_mut(
					format!("m_{}", m.name.as_str()),
					IrType::Option(Box::new(IrType::Pds(m.ty.target))),
					IrExpr::Const(IrConst::None(IrType::Pds(m.ty.target))),
				);
				slots.push(s);
			}
		}
		let mut sparse = Vec::with_capacity(members.len());
		if self.set {
			let last_tag = der.then(|| {
				sub.let_mut(
					"last_tag",
					IrType::Option(Box::new(IrType::INT)),
					IrExpr::Const(IrConst::None(IrType::INT)),
				)
			});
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
			if let Some(last_tag) = last_tag {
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
				loop_blk.assign(last_tag, IrExpr::Some(Box::new(tag)));
			}
			let mut arms = Vec::with_capacity(members.len() + 1);
			for (i, m) in members.iter().enumerate() {
				let mut arm = loop_blk.sub();
				arm.guard(
					not(IrExpr::IsSome(Box::new(IrExpr::Var(slots[i])))),
					CodecError::runtime_ctx("UnexpectedTag", format!("member {:?} is repeated", m.name)),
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
			err_blk.fail(CodecError::runtime("UnexpectedTag"));
			arms.push((IrPattern::Wildcard, err_blk.finish_unit()));
			loop_blk.do_(Op::Match {
				scrutinee: idx,
				arms,
			});
			sub.do_(Op::Loop {
				body: loop_blk.finish_unit(),
			});
			for (m, slot) in members.iter().zip(&slots) {
				let absent = match m.presence {
					Presence::Optional => {
						sparse.push((m.name.clone(), IrExpr::Var(*slot)));
						continue;
					}
					Presence::Default(d) => {
						let def = mir::ConstVal::from_expr(&default_value(cx.elab, m, d)?)?;
						let value = IrExpr::UnwrapOr {
							opt: Box::new(IrExpr::Var(*slot)),
							default: Box::new(IrExpr::Const(IrConst::Pds(def))),
						};
						sparse.push((m.name.clone(), IrExpr::Some(Box::new(value))));
						continue;
					}
					Presence::Required => {
						let mut absent = sub.sub();
						absent.fail(missing(cx, m)?);
						absent.finish_unit()
					}
				};
				let v = cx.fresh_var();
				let ty = IrType::Pds(m.ty.target);
				let value = sub.let_(
					m.name.as_str(),
					ty.clone(),
					Op::Match {
						scrutinee: IrExpr::Var(*slot),
						arms: vec![
							(
								IrPattern::Some(Box::new(IrPattern::Bind(v, ty))),
								Block::ret(IrExpr::Var(v)),
							),
							(IrPattern::None, absent),
						],
					},
				);
				sparse.push((m.name.clone(), IrExpr::Some(Box::new(value))));
			}
		} else {
			for m in &members {
				let ty = IrType::Pds(m.ty.target);
				if let Presence::Required = m.presence {
					let val = cx.decode_use(&mut sub, m.name.as_str(), m.ty, &dec_scope)?;
					sparse.push((m.name.clone(), IrExpr::Some(Box::new(val))));
					continue;
				}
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
				let mut present = sub.sub();
				let val = cx.decode_use(&mut present, m.name.as_str(), m.ty, &dec_scope)?;
				let (ty, then_blk, absent) = match m.presence {
					Presence::Default(d) => {
						let def = IrExpr::Const(IrConst::Pds(mir::ConstVal::from_expr(
							&default_value(cx.elab, m, d)?,
						)?));
						if der {
							present.guard(
								not(eq(val.clone(), def.clone())),
								CodecError::runtime_ctx(
									"DefaultEncoded",
									format!("DER leaves out {:?} when it holds its default", m.name),
								),
							);
						}
						(ty, present.finish(val), def)
					}
					_ => (
						IrType::Option(Box::new(ty.clone())),
						present.finish(IrExpr::Some(Box::new(val))),
						IrExpr::Const(IrConst::None(ty)),
					),
				};
				let value = sub.let_(
					m.name.as_str(),
					ty,
					Op::If {
						cond: starts,
						then_blk,
						else_blk: Block::ret(absent),
					},
				);
				let value = match m.presence {
					Presence::Default(_) => IrExpr::Some(Box::new(value)),
					_ => value,
				};
				sparse.push((m.name.clone(), value));
			}
			sub.do_(extern_op(Asn1Op::CheckDone { name: name.clone() }, vec![]));
		}

		let built = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::SparseRecord(sparse),
		};
		let decoded = dec.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(cx.id), IrType::INT]),
			Op::DecodeFrom {
				wire: Wire::Bytes,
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

impl CodecLowering for SequenceOf {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		use pds2_core::codec::builder::{int, int_cmp, unit};
		use pds2_core::codec::{
			Block, CmpOp, IrPattern, IrType, MirScope, Op,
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
							wire: Wire::Bytes,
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
					wire: Wire::Bytes,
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
		let prev = (self.set && der).then(|| {
			sub.let_mut(
				"prev",
				IrType::Option(Box::new(IrType::Bytes)),
				IrExpr::Const(IrConst::None(IrType::Bytes)),
			)
		});
		let mut loop_blk = sub.sub();
		let rem = loop_blk.let_("rem", IrType::INT, Op::Remaining);
		loop_blk.if_then(int_cmp(CmpOp::Eq, rem, int(0)), |b| {
			b.break_(unit());
			Ok(())
		})?;
		let val = if let Some(prev) = prev {
			let mut m = loop_blk.sub();
			let v = cx.decode_use(&mut m, "item", item, &dec_scope)?;
			let measured = loop_blk.let_(
				"measured",
				IrType::Tuple(vec![IrType::Pds(item.target), IrType::Bytes]),
				Op::MeasureRead { body: m.finish(v) },
			);
			let part = |index| IrExpr::TupleGet {
				tuple: Box::new(measured.clone()),
				index,
			};
			let pv = cx.fresh_var();
			let mut check_blk = loop_blk.sub();
			check_blk.guard(
				IrExpr::BytesCmp {
					op: CmpOp::Le,
					lhs: Box::new(IrExpr::Var(pv)),
					rhs: Box::new(part(1)),
				},
				CodecError::runtime_ctx("UnsortedSet", "DER orders set of items by their encoding"),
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
			loop_blk.assign(prev, IrExpr::Some(Box::new(part(1))));
			part(0)
		} else {
			cx.decode_use(&mut loop_blk, "item", item, &dec_scope)?
		};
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
				wire: Wire::Bytes,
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
