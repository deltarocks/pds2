use anyhow::{Context as _, Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::Tokens;
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp, not};
use pds2_core::codec::{
	Block, CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrConst, IrExpr,
	IrPattern, IrType, LoweringCx, MirScope, Op,
};
use pds2_core::generator::common::scalar_of;
use pds2_core::generator::layout::{self, Layout};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{RustCodecCx, TsCodecCx};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, DataShape, FunctionCodegen, LowerCx, Registry, RustCx, RustRepr,
	RustWireCodec, Scalar, SparseFieldKind, SparseFieldShape, StructCodegen, TsCx, TsDefault,
	TsWireCodec,
};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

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

fn embedded_message(types: &TypeMap, u: &mir::Type) -> Option<(TypeId, Vec<TypeId>)> {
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

fn message_data_shape(
	types: &mir::TypeMap,
	_reg: &Registry,
	_id: TypeId,
	native: &mir::NativeType,
) -> DataShape {
	let Some(fields) = view(native) else {
		return DataShape::Auto;
	};
	let shapes = fields
		.into_iter()
		.map(|f| {
			let kind = match f.label {
				Label::Required => SparseFieldKind::Required,
				Label::Implicit => {
					let default_variant = match zero_of(types, f.ty.target).ok() {
						Some(Zero::Enum(eid)) => match &types[eid].kind {
							TypeKind::Native(en) => crate::enumeration::view(en).and_then(|ev| {
								ev.values
									.iter()
									.find(|(_, n)| *n == 0)
									.map(|(name, _)| (*name).clone())
							}),
							_ => None,
						},
						_ => None,
					};
					SparseFieldKind::Implicit { default_variant }
				}
				Label::Optional => SparseFieldKind::Optional,
				Label::Repeated => SparseFieldKind::Repeated,
				Label::Oneof(g) => SparseFieldKind::Oneof {
					group: Ident::new(g),
				},
			};
			SparseFieldShape {
				name: f.name.clone(),
				ty: f.ty.target,
				kind,
			}
		})
		.collect();
	DataShape::SparseRecord { fields: shapes }
}

fn construct_rust(
	cx: &LowerCx<Rust>,
	id: TypeId,
	native: &mir::NativeType,
	c: &Construction,
) -> Result<rust::Tokens> {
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
				Label::Required | Label::Implicit => {
					out.push(Field::named(
						f.name.clone(),
						Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::Low),
					));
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

pds2_core::delegate_layout_ir!(Message, data_shape: message_data_shape);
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

fn ir_is_zero(wire: Wire, payload: IrExpr) -> IrExpr {
	match wire {
		Wire::Varint => not(IrExpr::AnyMaskedNonZero {
			bytes: Box::new(payload),
			mask: 0x7f,
		}),
		Wire::I32 | Wire::I64 => not(IrExpr::AnyNonZero(Box::new(payload))),
		Wire::Len => int_cmp(CmpOp::Eq, IrExpr::Len(Box::new(payload)), int(0)),
	}
}

fn ir_key(number: u32, wire: u8) -> IrExpr {
	int(((u64::from(number) << 3) | u64::from(wire)) as i128)
}

fn encode_key<'a, 'b>(
	cx: &'b LoweringCx<'a>,
	b: &mut pds2_core::codec::BlockBuilder<'b, 'a>,
	key_use: &mir::Type,
	number: u32,
	wire: u8,
	scope: &MirScope,
) -> Result<()> {
	cx.encode_use(
		b,
		key_use,
		IrExpr::Number {
			ty: key_use.target,
			val: Box::new(ir_key(number, wire)),
		},
		scope,
	)
}

fn encode_len<'a, 'b>(
	cx: &'b LoweringCx<'a>,
	b: &mut pds2_core::codec::BlockBuilder<'b, 'a>,
	len_use: &mir::Type,
	len: IrExpr,
	scope: &MirScope,
) -> Result<()> {
	cx.encode_use(
		b,
		len_use,
		IrExpr::Number {
			ty: len_use.target,
			val: Box::new(len),
		},
		scope,
	)
}

impl CodecLowering for Message {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let Plan {
			fields,
			wires,
			groups,
			by_number,
			..
		} = plan(cx.types, cx.native)?;
		let key_use = cx.specialization_use("Key")?;
		let len_use = cx.specialization_use("Len")?;
		let varint_use = cx.specialization_use("Varint")?;

		// Encode
		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		for &i in &by_number {
			let f = &fields[i];
			let wire = wires[i];
			let opt = IrExpr::OptRecordField {
				base: Box::new(IrExpr::SelfVal),
				field: f.name.clone(),
			};
			let val_var = cx.fresh_var();
			let mut present_blk = enc.sub();
			match f.label {
				Label::Repeated => {
					let items = present_blk.let_val(
						"items",
						IrType::List(Box::new(IrType::Pds(f.ty.target))),
						IrExpr::AsList(Box::new(IrExpr::Var(val_var))),
					);
					if wire == Wire::Len {
						present_blk.for_each(
							items,
							"item",
							IrType::Pds(f.ty.target),
							|b, item, _| {
								encode_key(cx, b, key_use, f.number, Wire::Len as u8, &enc_scope)?;
								let mut cap = b.sub();
								cx.encode_use(&mut cap, f.ty, item, &enc_scope)?;
								let buf = b.let_(
									"buf",
									IrType::Bytes,
									Op::CaptureEncode {
										wire: pds2_core::specializer::Wire::Bytes,
										body: cap.finish_unit(),
									},
								);
								encode_len(cx, b, len_use, IrExpr::Len(Box::new(buf.clone())), &enc_scope)?;
								b.do_(Op::WriteBytes(buf));
								Ok(())
							},
						)?;
					} else {
						present_blk.if_then(
							int_cmp(CmpOp::Gt, IrExpr::Len(Box::new(items.clone())), int(0)),
							|b| {
								let mut cap = b.sub();
								cap.for_each(
									items,
									"item",
									IrType::Pds(f.ty.target),
									|ib, item, _| cx.encode_use(ib, f.ty, item, &enc_scope),
								)?;
								let buf = b.let_(
									"buf",
									IrType::Bytes,
									Op::CaptureEncode {
										wire: pds2_core::specializer::Wire::Bytes,
										body: cap.finish_unit(),
									},
								);
								encode_key(cx, b, key_use, f.number, Wire::Len as u8, &enc_scope)?;
								encode_len(cx, b, len_use, IrExpr::Len(Box::new(buf.clone())), &enc_scope)?;
								b.do_(Op::WriteBytes(buf));
								Ok(())
							},
						)?;
					}
				}
				Label::Implicit => {
					let mut cap = present_blk.sub();
					cx.encode_use(&mut cap, f.ty, IrExpr::Var(val_var), &enc_scope)?;
					let buf = present_blk.let_(
						"buf",
						IrType::Bytes,
						Op::CaptureEncode {
							wire: pds2_core::specializer::Wire::Bytes,
							body: cap.finish_unit(),
						},
					);
					present_blk.if_then(not(ir_is_zero(wire, buf.clone())), |b| {
						encode_key(cx, b, key_use, f.number, wire as u8, &enc_scope)?;
						if wire == Wire::Len {
							encode_len(cx, b, len_use, IrExpr::Len(Box::new(buf.clone())), &enc_scope)?;
						}
						b.do_(Op::WriteBytes(buf));
						Ok(())
					})?;
				}
				Label::Required | Label::Optional | Label::Oneof(_) => {
					encode_key(cx, &mut present_blk, key_use, f.number, wire as u8, &enc_scope)?;
					if wire == Wire::Len {
						let mut cap = present_blk.sub();
						cx.encode_use(&mut cap, f.ty, IrExpr::Var(val_var), &enc_scope)?;
						let buf = present_blk.let_(
							"buf",
							IrType::Bytes,
							Op::CaptureEncode {
								wire: pds2_core::specializer::Wire::Bytes,
								body: cap.finish_unit(),
							},
						);
						encode_len(cx, &mut present_blk, len_use, IrExpr::Len(Box::new(buf.clone())), &enc_scope)?;
						present_blk.do_(Op::WriteBytes(buf));
					} else {
						cx.encode_use(&mut present_blk, f.ty, IrExpr::Var(val_var), &enc_scope)?;
					}
				}
			}
			let mut absent_blk = enc.sub();
			if matches!(f.label, Label::Required) {
				absent_blk.fail(CodecError::message(format!(
					"required field {:?} is not set",
					f.name
				)));
			}
			let bind_ty = match f.label {
				Label::Repeated => IrType::List(Box::new(IrType::Pds(f.ty.target))),
				_ => IrType::Pds(f.ty.target),
			};
			enc.do_(Op::Match {
				scrutinee: opt,
				arms: vec![
					(
						IrPattern::Some(Box::new(IrPattern::Bind(val_var, bind_ty))),
						present_blk.finish_unit(),
					),
					(IrPattern::None, absent_blk.finish_unit()),
				],
			});
		}

		// Decode
		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let mergeable: Vec<bool> = fields
			.iter()
			.map(|f| {
				!matches!(f.label, Label::Repeated) && embedded_message(cx.types, f.ty).is_some()
			})
			.collect();
		let mut single_vars = Vec::with_capacity(fields.len());
		let mut rep_vars = Vec::with_capacity(fields.len());
		let mut merged_vars = Vec::with_capacity(fields.len());
		for f in &fields {
			let sv = dec.let_mut(
				format!("f_{}", f.name.as_str()),
				IrType::Option(Box::new(IrType::Pds(f.ty.target))),
				IrExpr::Const(IrConst::None(IrType::Pds(f.ty.target))),
			);
			let rv = dec.let_mut(
				format!("r_{}", f.name.as_str()),
				IrType::List(Box::new(IrType::Pds(f.ty.target))),
				IrExpr::Const(IrConst::EmptyList(IrType::Pds(f.ty.target))),
			);
			let mv = dec.let_mut(
				format!("m_{}", f.name.as_str()),
				IrType::Option(Box::new(IrType::Bytes)),
				IrExpr::Const(IrConst::None(IrType::Bytes)),
			);
			single_vars.push(sv);
			rep_vars.push(rv);
			merged_vars.push(mv);
		}

		let mut loop_blk = dec.sub();
		let key_raw = cx.decode_use(&mut loop_blk, "key_raw", key_use, &dec_scope)?;
		let key = loop_blk.let_val("key", IrType::INT, IrExpr::AsInt(Box::new(key_raw)));
		let number = loop_blk.let_val(
			"number",
			IrType::INT,
			int_bin(IntBinOp::Shr, key.clone(), int(3)),
		);
		let wire_var = loop_blk.let_val(
			"wire",
			IrType::INT,
			int_bin(IntBinOp::BitAnd, key, int(7)),
		);

		let mut field_arms = Vec::with_capacity(fields.len() + 1);
		for (i, f) in fields.iter().enumerate() {
			let mut arm = loop_blk.sub();
			if matches!(f.label, Label::Repeated) && wires[i] != Wire::Len {
				let mut packed_blk = arm.sub();
				let plen_raw = cx.decode_use(&mut packed_blk, "plen_raw", len_use, &dec_scope)?;
				let plen = packed_blk.let_val("plen", IrType::INT, IrExpr::AsInt(Box::new(plen_raw)));
				let mut sub = packed_blk.sub();
				let mut p_loop = sub.sub();
				let rem = p_loop.let_("rem", IrType::INT, Op::Remaining);
				p_loop.if_then(int_cmp(CmpOp::Eq, rem, int(0)), |b| {
					b.break_(IrExpr::Const(IrConst::Unit));
					Ok(())
				})?;
				let item = cx.decode_use(&mut p_loop, "item", f.ty, &dec_scope)?;
				p_loop.assign(
					rep_vars[i],
					IrExpr::ListPush {
						list: Box::new(IrExpr::Var(rep_vars[i])),
						item: Box::new(item),
					},
				);
				sub.do_(Op::Loop {
					body: p_loop.finish_unit(),
				});
				packed_blk.do_(Op::SubInput {
					len: plen,
					body: sub.finish_unit(),
				});
				packed_blk.continue_();
				arm.do_(Op::If {
					cond: int_cmp(CmpOp::Eq, wire_var.clone(), int(i128::from(Wire::Len as u8))),
					then_blk: packed_blk.finish_unit(),
					else_blk: Block::empty(),
				});
			}
			arm.guard(
				int_cmp(CmpOp::Eq, wire_var.clone(), int(i128::from(wires[i] as u8))),
				CodecError::runtime_ctx(
					"WireTypeMismatch",
					format!(
						"field {:?} has wrong wire type, expected {}",
						f.name, wires[i] as u8
					),
				),
			);
			if let Label::Oneof(g) = f.label {
				for (_, members) in groups.iter().filter(|(n, _)| *n == g) {
					for &j in members.iter().filter(|j| **j != i || !mergeable[i]) {
						arm.assign(
							single_vars[j],
							IrExpr::Const(IrConst::None(IrType::Pds(fields[j].ty.target))),
						);
						arm.assign(merged_vars[j], IrExpr::Const(IrConst::None(IrType::Bytes)));
					}
				}
			}
			if mergeable[i] {
				let flen_raw = cx.decode_use(&mut arm, "flen_raw", len_use, &dec_scope)?;
				let flen = arm.let_val("flen", IrType::INT, IrExpr::AsInt(Box::new(flen_raw)));
				let chunk = arm.let_("chunk", IrType::Bytes, Op::ReadBytes(flen));
				let prev = IrExpr::UnwrapOr {
					opt: Box::new(IrExpr::Var(merged_vars[i])),
					default: Box::new(IrExpr::Const(IrConst::Bytes(vec![]))),
				};
				arm.assign(
					merged_vars[i],
					IrExpr::Some(Box::new(IrExpr::Concat(Box::new(prev), Box::new(chunk)))),
				);
			} else {
				let (value, zero) = if wires[i] == Wire::Len {
					let flen_raw = cx.decode_use(&mut arm, "flen_raw", len_use, &dec_scope)?;
					let flen = arm.let_val("flen", IrType::INT, IrExpr::AsInt(Box::new(flen_raw)));
					let mut sub = arm.sub();
					let z = sub.let_val(
						"zero",
						IrType::Bool,
						int_cmp(CmpOp::Eq, flen.clone(), int(0)),
					);
					let v = cx.decode_use(&mut sub, f.name.as_str(), f.ty, &dec_scope)?;
					let rem = sub.let_("rem", IrType::INT, Op::Remaining);
					sub.guard(
						int_cmp(CmpOp::Eq, rem, int(0)),
						CodecError::runtime_ctx(
							"InvalidLength",
							format!("field {:?}: trailing bytes are left in its frame", f.name),
						),
					);
					let pair = arm.let_(
						"framed",
						IrType::Tuple(vec![IrType::Pds(f.ty.target), IrType::Bool]),
						Op::SubInput {
							len: flen,
							body: sub.finish(IrExpr::Tuple(vec![v, z])),
						},
					);
					(
						IrExpr::TupleGet {
							tuple: Box::new(pair.clone()),
							index: 0,
						},
						IrExpr::TupleGet {
							tuple: Box::new(pair),
							index: 1,
						},
					)
				} else {
					let mut m = arm.sub();
					let v = cx.decode_use(&mut m, f.name.as_str(), f.ty, &dec_scope)?;
					let measured = arm.let_(
						"measured",
						IrType::Tuple(vec![IrType::Pds(f.ty.target), IrType::Bytes]),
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
					(val, ir_is_zero(wires[i], raw))
				};
				match f.label {
					Label::Repeated => {
						arm.assign(
							rep_vars[i],
							IrExpr::ListPush {
								list: Box::new(IrExpr::Var(rep_vars[i])),
								item: Box::new(value),
							},
						);
					}
					Label::Implicit => {
						arm.if_unit(
							zero,
							|b| {
								b.assign(
									single_vars[i],
									IrExpr::Const(IrConst::None(IrType::Pds(f.ty.target))),
								);
								Ok(())
							},
							|b| {
								b.assign(single_vars[i], IrExpr::Some(Box::new(value)));
								Ok(())
							},
						)?;
					}
					Label::Required | Label::Optional | Label::Oneof(_) => {
						arm.assign(single_vars[i], IrExpr::Some(Box::new(value)));
					}
				}
			}
			field_arms.push((IrPattern::Const(IrConst::Int(i128::from(f.number))), arm.finish_unit()));
		}

		// Unknown field skip arm
		let mut skip_blk = loop_blk.sub();
		let mut skip_w0 = skip_blk.sub();
		let _ = cx.decode_use(&mut skip_w0, "skip", varint_use, &dec_scope)?;
		let mut skip_w1 = skip_blk.sub();
		skip_w1.do_(Op::ReadBytes(int(8)));
		let mut skip_w2 = skip_blk.sub();
		let slen_raw = cx.decode_use(&mut skip_w2, "slen_raw", len_use, &dec_scope)?;
		let slen = skip_w2.let_val("slen", IrType::INT, IrExpr::AsInt(Box::new(slen_raw)));
		skip_w2.do_(Op::ReadBytes(slen));
		let mut skip_w5 = skip_blk.sub();
		skip_w5.do_(Op::ReadBytes(int(4)));
		let mut skip_bad = skip_blk.sub();
		skip_bad.fail(CodecError::runtime_ctx(
			"InvalidWireType",
			"wire type can't be skipped",
		));
		skip_blk.do_(Op::Match {
			scrutinee: wire_var,
			arms: vec![
				(IrPattern::Const(IrConst::Int(0)), skip_w0.finish_unit()),
				(IrPattern::Const(IrConst::Int(1)), skip_w1.finish_unit()),
				(IrPattern::Const(IrConst::Int(2)), skip_w2.finish_unit()),
				(IrPattern::Const(IrConst::Int(5)), skip_w5.finish_unit()),
				(IrPattern::Wildcard, skip_bad.finish_unit()),
			],
		});
		skip_blk.do_(Op::NoteSkip(format!("unknown field of {}", cx.name(cx.id))));
		field_arms.push((IrPattern::Wildcard, skip_blk.finish_unit()));

		loop_blk.do_(Op::Match {
			scrutinee: number,
			arms: field_arms,
		});

		let mut outer_loop = dec.sub();
		let rem = outer_loop.let_("rem", IrType::INT, Op::Remaining);
		outer_loop.if_then(int_cmp(CmpOp::Eq, rem, int(0)), |b| {
			b.break_(IrExpr::Const(IrConst::Unit));
			Ok(())
		})?;
		outer_loop.do_(Op::If {
			cond: IrExpr::Const(IrConst::Bool(true)),
			then_blk: loop_blk.finish_unit(),
			else_blk: Block::empty(),
		});
		dec.do_(Op::Loop {
			body: outer_loop.finish_unit(),
		});

		// Decode merged sub-messages
		for (i, f) in fields.iter().enumerate() {
			if !mergeable[i] {
				continue;
			}
			let buf_var = cx.fresh_var();
			let mut some_blk = dec.sub();
			let mut sub = some_blk.sub();
			let v = cx.decode_use(&mut sub, f.name.as_str(), f.ty, &dec_scope)?;
			let decoded = some_blk.let_(
				"merged_dec",
				IrType::Tuple(vec![IrType::Pds(f.ty.target), IrType::INT]),
				Op::DecodeFrom {
					wire: pds2_core::specializer::Wire::Bytes,
					buf: IrExpr::Var(buf_var),
					body: sub.finish(v),
				},
			);
			let val = IrExpr::TupleGet {
				tuple: Box::new(decoded.clone()),
				index: 0,
			};
			let consumed = IrExpr::TupleGet {
				tuple: Box::new(decoded),
				index: 1,
			};
			some_blk.guard(
				int_cmp(CmpOp::Eq, consumed, IrExpr::Len(Box::new(IrExpr::Var(buf_var)))),
				CodecError::runtime_ctx(
					"InvalidLength",
					format!("field {:?}: trailing bytes are left in its frame", f.name),
				),
			);
			some_blk.assign(single_vars[i], IrExpr::Some(Box::new(val)));
			dec.do_(Op::Match {
				scrutinee: IrExpr::Var(merged_vars[i]),
				arms: vec![
					(
						IrPattern::Some(Box::new(IrPattern::Bind(buf_var, IrType::Bytes))),
						some_blk.finish_unit(),
					),
					(IrPattern::None, Block::empty()),
				],
			});
		}

		// Required field checks & sparse record build
		let mut sparse = Vec::with_capacity(fields.len());
		for (i, f) in fields.iter().enumerate() {
			if matches!(f.label, Label::Required) {
				let missing_ty = cx.thrown_id("MissingRequiredField")?;
				let field_ty = match &cx.types[missing_ty].kind {
					TypeKind::Native(n) => n
						.fields
						.iter()
						.find(|(k, _)| k.as_str() == "field")
						.map(|(_, t)| t.target)
						.unwrap_or_default(),
					_ => TypeId::default(),
				};
				dec.guard(
					IrExpr::IsSome(Box::new(IrExpr::Var(single_vars[i]))),
					CodecError::Thrown {
						ty: missing_ty,
						value: Some(Box::new(IrExpr::Construct {
							ty: missing_ty,
							kind: ConstructKind::Record(vec![(
								Ident::new("field"),
								IrExpr::StringVal {
									ty: field_ty,
									val: Box::new(IrExpr::Const(IrConst::String(
										f.name.as_str().to_owned(),
									))),
								},
							)]),
						})),
						context: Some(format!(
							"required field {:?} of {} is missing",
							f.name,
							cx.name(cx.id)
						)),
					},
				);
			}
			let opt_entry = match f.label {
				Label::Repeated => IrExpr::Cond {
					cond: Box::new(int_cmp(
						CmpOp::Gt,
						IrExpr::Len(Box::new(IrExpr::Var(rep_vars[i]))),
						int(0),
					)),
					then_val: Box::new(IrExpr::Some(Box::new(IrExpr::PdsList(Box::new(
						IrExpr::Var(rep_vars[i]),
					))))),
					else_val: Box::new(IrExpr::Const(IrConst::None(IrType::List(Box::new(
						IrType::Pds(f.ty.target),
					))))),
				},
				_ => IrExpr::Var(single_vars[i]),
			};
			sparse.push((f.name.clone(), opt_entry));
		}
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::SparseRecord(sparse),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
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

struct Plan<'a> {
	fields: Vec<MessageField<'a>>,
	wires: Vec<Wire>,
	groups: Vec<(&'a str, Vec<usize>)>,
	by_number: Vec<usize>,
	#[allow(dead_code)]
	zeros: Vec<Option<Zero>>,
}

fn plan<'a>(types: &TypeMap, native: &'a mir::NativeType) -> Result<Plan<'a>> {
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

#[cfg(not(prefer_ir))]
fn whole(types: &TypeMap, fields: &[MessageField]) -> Vec<bool> {
	fields
		.iter()
		.map(|f| match f.label {
			Label::Required | Label::Optional | Label::Oneof(_) => embedded_message(types, f.ty)
				.is_some_and(|(m, _)| reaches_required(types, m, &mut vec![])),
			Label::Implicit | Label::Repeated => false,
		})
		.collect()
}

#[cfg(not(prefer_ir))]
fn params<L: Layout>(first: Tokens<L>, args: Tokens<L>, rest: Vec<Tokens<L>>) -> Tokens<L> {
	let list: Vec<Tokens<L>> = std::iter::once(first)
		.chain((!args.is_empty()).then_some(args))
		.chain(rest)
		.collect();
	quote!(($(for p in list join(, ) => $p)))
}

fn with_base(head: rust::Tokens, fields: Vec<rust::Tokens>) -> rust::Tokens {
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

#[cfg(not(prefer_ir))]
impl Message {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let Plan {
			fields,
			wires,
			groups,
			by_number,
			zeros,
		} = plan(ctx.core.types, ctx.core.native)?;
		let whole = whole(ctx.core.types, &fields);
		let names = ctx.core.names;
		let pb = |f: &str| rust::import("crate::pds::protobuf", f);
		let pinput = &rust::import("crate::pds", "Input");
		let poutput = &rust::import("crate::pds", "Output");
		let presult = &ctx.core.names.result();
		let group_ty = |g: &str| ctx.core.member_type(g);
		let group_field = |g: &str| ctx.core.field(g);
		let has_args = !ctx.core.params.is_empty();
		let required: Vec<usize> = (0..fields.len())
			.filter(|i| matches!(fields[*i].label, Label::Required))
			.collect();
		let seen = |i: usize| -> rust::Tokens {
			let k = required
				.iter()
				.position(|r| *r == i)
				.expect("a required field");
			quote!(seen[$(k.to_string())] = true;)
		};
		let pending = |i: usize| format!("pending_{i}");
		let clear = |i: usize| -> Vec<rust::Tokens> {
			let Label::Oneof(g) = fields[i].label else {
				return vec![];
			};
			groups
				.iter()
				.filter(|(n, _)| *n == g)
				.flat_map(|(_, m)| m.iter().copied())
				.filter(|j| *j != i && whole[*j])
				.map(|j| quote!($(pending(j)) = None;))
				.collect()
		};

		let decode = |i: usize, from: rust::Tokens| -> rust::Tokens {
			quote!($(ctx.deserialize_from(fields[i].ty, from))?)
		};
		let framed = || quote!(&mut $(pb("len"))(input)?);
		let read = |i: usize| -> rust::Tokens {
			if wires[i] == Wire::Len {
				decode(i, framed())
			} else {
				decode(i, quote!(input))
			}
		};
		type Extend = (Option<rust::Tokens>, rust::Tokens, Vec<rust::Tokens>);
		let extend =
			|f: &MessageField, from: rust::Tokens, into: rust::Tokens| -> Result<Option<Extend>> {
				let Some((msg, chain)) = embedded_message(ctx.core.types, f.ty) else {
					return Ok(None);
				};
				let pass = if msg == f.ty.target {
					(ctx.code.pass_args)(f.ty)
				} else {
					ensure!(
						ctx.core.types[msg].params.is_empty(),
						"{:?} reaches a message with arguments through an alias",
						f.name
					);
					quote!()
				};
				let check = chain.iter().any(|t| names.guarded(*t)).then(|| {
					let check = rust::import("crate::pds::stack", "check").qualified();
					quote!($check()?;)
				});
				let args = std::iter::once(from)
					.chain((!pass.is_empty()).then_some(pass))
					.chain([into])
					.collect();
				Ok(Some((check, names.codec_fn(msg, "deserialize_extend", None), args)))
			};
		let fit = |callee: rust::Tokens, args: Vec<rust::Tokens>, used: usize| -> rust::Tokens {
			let flat = layout::width(&callee)
				.zip(layout::flat_width(&args, 2))
				.map(|(c, a)| c + a + 3);
			let call = if flat.is_some_and(|w| used + w <= 100) {
				layout::call(callee, args)
			} else {
				let mut out = callee;
				out.append(layout::delimited("(", args, ")", 0));
				out
			};
			quote!($call?)
		};
		let into_binding = |f: &MessageField| {
			if ctx.core.boxed(f.name) {
				quote!(&mut **v)
			} else {
				quote!(v)
			}
		};
		let into_place = |f: &MessageField, name: &str| {
			if ctx.core.boxed(f.name) {
				quote!(&mut *out.$name)
			} else {
				quote!(&mut out.$name)
			}
		};
		let merge_match = |scrutinee: rust::Tokens,
		                   found: rust::Tokens,
		                   (check, callee, args): Extend,
		                   missing: rust::Tokens,
		                   assign: rust::Tokens,
		                   indent: usize| {
			let call = fit(callee, args, (indent + 1) * layout::TAB);
			let arms = vec![
				layout::arm(found, check.into_iter().collect(), call, indent),
				layout::arm(missing, vec![], assign, indent),
			];
			quote!(match &mut $scrutinee $(layout::block(arms)))
		};
		let arms: Vec<rust::Tokens> = fields
			.iter()
			.enumerate()
			.map(|(i, f)| -> Result<rust::Tokens> {
				let name = ctx.core.field(f.name.as_str());
				let w = wires[i] as u8;
				let expect = quote!($(pb("expect"))(wire, $(w.to_string()))?;);
				let number = f.number.to_string();
				let mut body = vec![expect.clone()];
				if whole[i] {
					body.extend(clear(i));
					if let Label::Oneof(g) = f.label {
						let (field, ty) = (group_field(g), group_ty(g));
						let v = ctx.core.variant(f.name.as_str());
						body.push(quote! {
							if !matches!(out.$(&field), Some($(&ty)::$(&v)(_))) {
								out.$(&field) = None;
							}
						});
					}
					body.push(layout::chain(
						quote!($(pending(i))),
						vec![
							quote!(.get_or_insert_with(Vec::new)),
							quote!(.extend_from_slice($(pb("len"))(input)?.rest())),
						],
						quote!(;),
					));
					if matches!(f.label, Label::Required) {
						body.push(seen(i));
					}
					return Ok(quote!($number => $(layout::block(body))));
				}
				let value = || ctx.core.slot_new(f.name, read(i));
				match f.label {
					Label::Implicit => body.push(quote!(out.$(&name) = $(value());)),
					Label::Required => match extend(f, framed(), into_place(f, &name))? {
						None => body.push(quote!(out.$(&name) = $(value());)),
						Some((check, callee, args)) => {
							body.extend(check);
							body.push(quote!($(fit(callee, args, 4 * layout::TAB + 1));));
						}
					},
					Label::Optional => match extend(f, framed(), into_binding(f))? {
						None => body.push(quote!(out.$(&name) = Some($(value()));)),
						Some(merge) => body.push(merge_match(
							quote!(out.$(&name)),
							quote!(Some(v)),
							merge,
							quote!(None),
							quote!(out.$(&name) = Some($(value()))),
							5,
						)),
					},
					Label::Oneof(g) => {
						body.extend(clear(i));
						let v = ctx.core.variant(f.name.as_str());
						let (field, ty) = (group_field(g), group_ty(g));
						let set = quote!(out.$(&field) = Some($(&ty)::$(&v)($(value()))));
						match extend(f, framed(), into_binding(f))? {
							None => body.push(quote!($set;)),
							Some(merge) => body.push(merge_match(
								quote!(out.$(&field)),
								quote!(Some($(&ty)::$(&v)(v))),
								merge,
								quote!(_),
								set,
								5,
							)),
						}
					}
					Label::Repeated if wires[i] == Wire::Len => {
						body.push(quote!(out.$(&name).push($(read(i)));));
					}
					Label::Repeated => {
						body = vec![quote! {
							if wire == 2 {
								let mut sub = $(pb("len"))(input)?;
								while sub.remaining() > 0 {
									out.$(&name).push($(decode(i, quote!(&mut sub))));
								}
							} else {
								$expect
								out.$(&name).push($(read(i)));
							}
						}];
					}
				}
				if matches!(f.label, Label::Required) {
					body.push(seen(i));
				}
				Ok(quote!($number => $(layout::block(body))))
			})
			.collect::<Result<_>>()?;
		let finish: Vec<rust::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| -> Result<rust::Tokens> {
				let f = &fields[i];
				let name = ctx.core.field(f.name.as_str());
				let missing = || anyhow!("{:?} is merged but holds no message", f.name);
				let value = ctx.core.slot_new(f.name, decode(i, quote!(input)));
				let apply = match f.label {
					Label::Required => {
						let (check, callee, args) =
							extend(f, quote!(input), into_place(f, &name))?.ok_or_else(missing)?;
						let call = fit(callee, args, 3 * layout::TAB + 1);
						quote! {
							if check {
								out.$(&name) = $value;
							} else {
								$check
								$call;
							}
						}
					}
					Label::Optional => merge_match(
						quote!(out.$(&name)),
						quote!(Some(v)),
						extend(f, quote!(input), into_binding(f))?.ok_or_else(missing)?,
						quote!(None),
						quote!(out.$(&name) = Some($value)),
						3,
					),
					Label::Oneof(g) => {
						let v = ctx.core.variant(f.name.as_str());
						let (field, ty) = (group_field(g), group_ty(g));
						merge_match(
							quote!(out.$(&field)),
							quote!(Some($(&ty)::$(&v)(v))),
							extend(f, quote!(input), into_binding(f))?.ok_or_else(missing)?,
							quote!(_),
							quote!(out.$(&field) = Some($(&ty)::$(&v)($value))),
							3,
						)
					}
					Label::Implicit | Label::Repeated => bail!("{:?} can't be merged", f.name),
				};
				Ok(quote! {
					if let Some(bytes) = $(pending(i)) {
						let input = &mut $pinput::new(&bytes);
						$apply
					}
				})
			})
			.collect::<Result<_>>()?;
		let pendings: Vec<rust::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| quote!(let mut $(pending(i)): Option<Vec<u8>> = None;))
			.collect();
		let body = quote! {
			$(for p in pendings join($['\r']) => $p)
			while input.remaining() > 0 {
				let (number, wire) = $(pb("read_key"))(input)?;
				match number {
					$(for a in arms join($['\r']) => $a)
					_ => $(pb("skip"))(input, wire)?,
				}
			}
			$(for f in finish join($['\r']) => $f)
		};
		let input_param = || quote!(input: &mut $pinput);
		let sig = |head: rust::Tokens, rest: Vec<rust::Tokens>, ret: rust::Tokens| {
			let list = std::iter::once(input_param())
				.chain(Some((ctx.code.args_param)()).filter(|a| !a.is_empty()))
				.chain(rest)
				.collect();
			layout::signature(head, list, quote!($[' ']-> $presult<$ret>), 0)
		};
		let call = |f: &str, rest: Vec<rust::Tokens>| {
			let f = ctx.func(f);
			let list = std::iter::once(quote!(input))
				.chain(has_args.then(|| quote!(args)))
				.chain(rest)
				.collect();
			layout::call(quote!($(&f)), list)
		};
		let out_arg = if fields.is_empty() {
			quote!(_out: &mut Ty)
		} else {
			quote!(out: &mut Ty)
		};
		let deserialize = if required.is_empty() {
			quote! {
				$(sig(quote!(pub fn $(ctx.func("deserialize_extend"))), vec![out_arg], quote!(()))) {
					$body
					Ok(())
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize"))), vec![], quote!(Ty))) {
					let mut out = Ty::default();
					$(call("deserialize_extend", vec![quote!(&mut out)]))?;
					Ok(out)
				}
			}
		} else {
			quote! {
				$(sig(quote!(fn $(ctx.func("deserialize_into"))), vec![quote!(out: &mut Ty), quote!(check: bool)], quote!(()))) {
					let mut seen = [false; $(required.len().to_string())];
					$body
					if check && let Some(missing) = seen.iter().position(|seen| !seen) {
						const REQUIRED: [&str; $(required.len().to_string())] = [$(for i in &required join (, ) => $(quoted(fields[*i].name.as_str())))];
						return Err($(ctx.core.thrown("MissingRequiredField")?) {
							field: REQUIRED[missing].to_owned(),
						}
						.into());
					}
					Ok(())
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize_extend"))), vec![quote!(out: &mut Ty)], quote!(()))) {
					$(call("deserialize_into", vec![quote!(out), quote!(false)]))
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize"))), vec![], quote!(Ty))) {
					let mut out = Ty::default();
					$(call("deserialize_into", vec![quote!(&mut out), quote!(true)]))?;
					Ok(out)
				}
			}
		};

		let size = |i: usize, v: rust::Tokens, context: rust::Tokens| -> rust::Tokens {
			let size = names.sized_from(fields[i].ty.target, v, context);
			if wires[i] == Wire::Len {
				quote!($(pb("len_size"))($size))
			} else {
				size
			}
		};
		let write = |i: usize, v: rust::Tokens| -> Vec<rust::Tokens> {
			let f = &fields[i];
			let ser = names.serialize(f.ty.target);
			let mut out = Vec::new();
			if wires[i] == Wire::Len && names.sized_in_context(f.ty.target) {
				out.push(quote!(let size = $(names.sized_from(f.ty.target, v.clone(), ctx.sink()));));
				out.push(quote!($(pb("write_len"))(output, size);));
			} else if wires[i] == Wire::Len {
				let len = layout::call(
					quote!($(pb("write_len"))),
					vec![quote!(output), quote!($(names.size_of(f.ty.target))($(&v)))],
				);
				out.push(quote!($len;));
			}
			out.push(quote!($ser($v, output)?;));
			out
		};
		let add = |i: usize, key_size: &rust::Tokens, v: rust::Tokens, indent: usize| {
			let sum = layout::binary(
				vec![key_size.clone(), size(i, v, quote!(context))],
				"+",
				100 - indent * layout::TAB - 5,
				quote!(;),
			);
			quote!(n += $sum)
		};
		let nonzero = |i: usize, place: &rust::Tokens| -> rust::Tokens {
			match zeros[i] {
				Some(Zero::Scalar(Scalar::F32 | Scalar::F64)) => quote!($place.to_bits() != 0),
				_ => {
					let ty = names.ty(fields[i].ty.target);
					if Rust::text(&ty).contains('<') {
						quote!($place != <$ty>::default())
					} else {
						quote!($place != $ty::default())
					}
				}
			}
		};
		let mut ser = Vec::new();
		let mut sizes = Vec::new();
		for &i in &by_number {
			let f = &fields[i];
			let name = ctx.core.field(f.name.as_str());
			let n = f.number.to_string();
			let w = (wires[i] as u8).to_string();
			let key = quote!($(pb("write_key"))(output, $(&n), $(&w)););
			let key_size = quote!($(pb("key_size"))($(&n)));
			let place = quote!(_0.$(&name));
			let within = |head: rust::Tokens, stmts: Vec<rust::Tokens>| quote!($head $(layout::block(stmts)));
			match f.label {
				Label::Required => {
					ser.push(key.clone());
					ser.extend(write(i, quote!(&$(&place))));
					sizes.push(add(i, &key_size, quote!(&$(&place)), 1));
				}
				Label::Implicit => {
					let set = nonzero(i, &place);
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(&$(&place))));
					ser.push(within(quote!(if $(&set)), stmts));
					sizes.push(within(
						quote!(if $(&set)),
						vec![add(i, &key_size, quote!(&$(&place)), 2)],
					));
				}
				Label::Optional | Label::Oneof(_) => {
					let pattern = match f.label {
						Label::Oneof(g) => {
							quote!(Some($(group_ty(g))::$(ctx.core.variant(f.name.as_str()))(v)) = &_0.$(group_field(g)))
						}
						_ => quote!(Some(v) = &$(&place)),
					};
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(quote!(if let $(&pattern)), stmts));
					sizes.push(within(
						quote!(if let $(&pattern)),
						vec![add(i, &key_size, quote!(v), 2)],
					));
				}
				Label::Repeated if wires[i] == Wire::Len => {
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(quote!(for v in &$(&place)), stmts));
					sizes.push(within(
						quote!(for v in &$(&place)),
						vec![add(i, &key_size, quote!(v), 2)],
					));
				}
				Label::Repeated => {
					let total = |context: rust::Tokens| {
						let sum = layout::chain(
							place.clone(),
							vec![
								quote!(.iter()),
								quote!(.map(|v| $(size(i, quote!(v), context)))),
								quote!(.sum::<usize>()),
							],
							quote!(;),
						);
						quote!(let size = $sum)
					};
					let packed = quote!(for v in &$(&place) $(layout::block(write(i, quote!(v)))));
					ser.push(within(
						quote!(if !$(&place).is_empty()),
						vec![
							quote!($(pb("write_key"))(output, $(&n), 2);),
							total(ctx.sink()),
							quote!($(pb("write_len"))(output, size);),
							packed,
						],
					));
					sizes.push(within(
						quote!(if !$(&place).is_empty()),
						vec![
							total(quote!(context)),
							quote!(n += $(&key_size) + $(pb("len_size"))(size);),
						],
					));
				}
			}
		}
		let ser_out = if ser.is_empty() { "_output" } else { "output" };
		let serialize_body = layout::lines(ser.into_iter().chain([quote!(Ok(()))]));
		let size_body = if sizes.is_empty() {
			quote!(0)
		} else {
			layout::lines(
				std::iter::once(quote!(let mut n = 0;))
					.chain(sizes)
					.chain([quote!(n)]),
			)
		};

		Ok(quote! {
			$deserialize

			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, $ser_out: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$serialize_body
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size_body
			}
		})
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Message {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(prefer_ir)]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Message {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let codec_ctx = ctx.of_codec::<C, R>();
		let mut out = pds2_core::generator::rust_codec::emit_functions(&codec_ctx)?;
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

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Message {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(prefer_ir)]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Message {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let codec_ctx = ctx.of_codec::<C>();
		codec_ctx.own_io(pds2_core::specializer::Direction::Input)?;
		let mut out = pds2_core::generator::ts_codec::emit_functions(&codec_ctx)?;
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

impl Message {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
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
	#[cfg(not(prefer_ir))]
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		ctx.own_io(pds2_core::specializer::Direction::Input)?;
		let Plan {
			fields,
			wires,
			groups,
			by_number,
			zeros,
		} = plan(ctx.core.types, ctx.core.native)?;
		let whole = whole(ctx.core.types, &fields);
		let names = ctx.core.names;
		let pb = &ctx.core.runtime("protobuf");
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let zero_lit = |i: usize| -> Result<js::Tokens> {
			(ctx.core.lower)(&zero(ctx.core.elab, fields[i].ty.target)?, false)
		};
		let pending = |i: usize| format!("pending_{i}");
		let clear = |i: usize| -> Vec<js::Tokens> {
			let Label::Oneof(g) = fields[i].label else {
				return vec![];
			};
			groups
				.iter()
				.filter(|(n, _)| *n == g)
				.flat_map(|(_, m)| m.iter().copied())
				.filter(|j| *j != i && whole[*j])
				.map(|j| quote!($(pending(j)) = undefined;))
				.collect()
		};

		let decode =
			|i: usize, from: js::Tokens| -> js::Tokens { ctx.deserialize_from(fields[i].ty, from) };
		let read = |i: usize, from: js::Tokens| -> js::Tokens {
			if wires[i] == Wire::Len {
				decode(i, quote!($pb.len($from)))
			} else {
				decode(i, from)
			}
		};
		let extend =
			|f: &MessageField, from: js::Tokens, into: js::Tokens| -> Result<Option<js::Tokens>> {
				let Some((msg, _)) = embedded_message(ctx.core.types, f.ty) else {
					return Ok(None);
				};
				let pass = if msg == f.ty.target {
					(ctx.code.pass_args)(f.ty)
				} else {
					ensure!(
						ctx.core.types[msg].params.is_empty(),
						"{:?} reaches a message with arguments through an alias",
						f.name
					);
					quote!()
				};
				let args = std::iter::once(from)
					.chain((!pass.is_empty()).then_some(pass))
					.chain([into])
					.collect();
				let call = layout::call(names.codec_fn(msg, "deserialize_extend", None), args);
				Ok(Some(quote!($call;)))
			};
		let object = |fields: Vec<js::Tokens>, used: usize| {
			layout::record_within(quote!(), fields, layout::TS_WIDTH.saturating_sub(used + 4))
		};
		let if_else = |cond: js::Tokens, then: js::Tokens, otherwise: js::Tokens| quote!(if ($cond) $(layout::block(vec![then])) else $(layout::block(vec![otherwise])));
		let arms: Vec<js::Tokens> = fields
			.iter()
			.enumerate()
			.map(|(i, f)| -> Result<js::Tokens> {
				let name = ctx.core.field(f.name.as_str());
				let vname = ctx.core.variant(f.name.as_str());
				let w = (wires[i] as u8).to_string();
				let expect = quote!($pb.expect(wire, $(&w)););
				let framed = quote!($pb.len(input));
				let mut body = vec![expect.clone()];
				if whole[i] {
					body.extend(clear(i));
					if let Label::Oneof(g) = f.label {
						let gf = ctx.core.field(g);
						body.push(quote! {
							if (out.$(&gf)?.kind !== $(quoted(&vname))) {
								out.$gf = undefined;
							}
						});
					}
					body.push(
						quote!(($(pending(i)) ??= new $(ctx.core.runtime("Output"))()).write($pb.len(input).read_rest());),
					);
				} else {
					match f.label {
						Label::Implicit => {
							body.push(quote!(out.$name = $(read(i, quote!(input)));))
						}
						Label::Required | Label::Optional => {
							let set = quote!(out.$(&name) = $(read(i, quote!(input))););
							match extend(f, framed, quote!(out.$(&name)))? {
								None => body.push(set),
								Some(merge) => {
									body.push(if_else(quote!(out.$name === undefined), set, merge))
								}
							}
						}
						Label::Oneof(g) => {
							body.extend(clear(i));
							let gf = ctx.core.field(g);
							let merged = extend(f, framed, quote!(out.$(&gf).value))?;
							let depth = if merged.is_some() { 5 } else { 4 };
							let value = object(
								vec![
									quote!(kind: $(quoted(&vname))),
									quote!(value: $(read(i, quote!(input)))),
								],
								depth * layout::TS_TAB + gf.len() + 8,
							);
							let set = quote!(out.$(&gf) = $value;);
							match merged {
								None => body.push(set),
								Some(merge) => body.push(if_else(
									quote!(out.$gf?.kind === $(quoted(&vname))),
									merge,
									set,
								)),
							}
						}
						Label::Repeated if wires[i] == Wire::Len => {
							body.push(quote!((out.$name ??= []).push($(read(i, quote!(input))));))
						}
						Label::Repeated => {
							body = vec![quote! {
								if (wire === 2) {
									const sub = $pb.len(input);
									const items = (out.$(&name) ??= []);
									while (sub.remaining() > 0) {
										items.push($(read(i, quote!(sub))));
									}
								} else {
									$expect
									(out.$name ??= []).push($(read(i, quote!(input))));
								}
							}];
						}
					}
				}
				body.push(quote!(break;));
				Ok(quote!(case $(f.number.to_string()): $(layout::block(body))))
			})
			.collect::<Result<_>>()?;
		let finish: Vec<js::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| -> Result<js::Tokens> {
				let f = &fields[i];
				let raw_name = f.name.as_str();
				let name = ctx.core.field(raw_name);
				let vname = ctx.core.variant(raw_name);
				let value = decode(i, quote!(sub));
				let apply = match f.label {
					Label::Required | Label::Optional => {
						let merge = extend(f, quote!(sub), quote!(out.$(&name)))?
							.ok_or_else(|| anyhow!("{raw_name:?} is merged but holds no message"))?;
						if_else(
							quote!(out.$(&name) === undefined),
							quote!(out.$name = $value;),
							merge,
						)
					}
					Label::Oneof(g) => {
						let gf = ctx.core.field(g);
						let merge = extend(f, quote!(sub), quote!(out.$(&gf).value))?
							.ok_or_else(|| anyhow!("{raw_name:?} is merged but holds no message"))?;
						let built = object(
							vec![quote!(kind: $(quoted(&vname))), quote!(value: $value)],
							3 * layout::TS_TAB + gf.len() + 8,
						);
						if_else(
							quote!(out.$(&gf)?.kind === $(quoted(&vname))),
							merge,
							quote!(out.$gf = $built;),
						)
					}
					Label::Implicit | Label::Repeated => bail!("{raw_name:?} can't be merged"),
				};
				Ok(quote! {
					if ($(pending(i)) !== undefined) {
						const sub = new $(ctx.core.runtime("Input"))($(pending(i)).into_inner());
						$apply
					}
				})
			})
			.collect::<Result<_>>()?;
		let pendings: Vec<js::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| quote!(let $(pending(i)): $poutput | undefined = undefined;))
			.collect();
		let defaults = (0..fields.len())
			.filter(|i| matches!(fields[*i].label, Label::Implicit))
			.map(|i| Ok(layout::field(&ctx.core.field(fields[i].name.as_str()), zero_lit(i)?)))
			.collect::<Result<Vec<js::Tokens>>>()?;
		let required: Vec<(&str, String)> = fields
			.iter()
			.filter(|f| matches!(f.label, Label::Required))
			.map(|f| (f.name.as_str(), ctx.core.field(f.name.as_str())))
			.collect();

		let size = |i: usize, v: js::Tokens, context: js::Tokens| -> js::Tokens {
			let size = names.sized_from(fields[i].ty.target, v, context);
			if wires[i] == Wire::Len {
				quote!($pb.lenSize($size))
			} else {
				size
			}
		};
		let write = |i: usize, v: js::Tokens| -> Vec<js::Tokens> {
			let f = &fields[i];
			let ser = names.serialize(f.ty.target);
			let mut out = Vec::new();
			if wires[i] == Wire::Len {
				out.push(quote!($pb.writeLen(output, $(names.sized_from(f.ty.target, v.clone(), ctx.sink())));));
			}
			out.push(quote!($ser($v, output);));
			out
		};
		let nonzero = |i: usize, v: &js::Tokens| -> Result<js::Tokens> {
			Ok(match zeros[i] {
				Some(Zero::Scalar(Scalar::F32 | Scalar::F64)) => quote!(!Object.is($v, 0)),
				Some(Zero::Scalar(Scalar::Bytes)) => quote!($v.length !== 0),
				Some(Zero::Enum(e)) => {
					let tag = match &ctx.core.types[e].kind {
						TypeKind::Native(n) => crate::enumeration::view(n).map(|v| v.tag.target),
						TypeKind::Alias(_) => None,
					}
					.ok_or_else(|| anyhow!("malformed enum"))?;
					let lit =
						(ctx.core.lower)(&ctx.core.elab.build(tag, &Expr::Const(Value::Signed(0)))?, false)?;
					quote!($(names.item(e, "number"))($v) !== $lit)
				}
				Some(Zero::Scalar(_)) => quote!($v !== $(zero_lit(i)?)),
				None => bail!("{:?} is not implicit", fields[i].name),
			})
		};
		let within =
			|head: js::Tokens, stmts: Vec<js::Tokens>| quote!($head $(layout::block(stmts)));
		let mut ser = Vec::new();
		let mut sizes = Vec::new();
		for &i in &by_number {
			let f = &fields[i];
			let name = ctx.core.field(f.name.as_str());
			let vname = ctx.core.variant(f.name.as_str());
			let n = f.number.to_string();
			let w = (wires[i] as u8).to_string();
			let key = quote!($pb.writeKey(output, $(&n), $(&w)););
			let key_size = quote!($pb.keySize($(&n)));
			let place = quote!(_0.$name);
			let add = |v: js::Tokens, depth: usize| {
				let sum = layout::fill(
					vec![key_size.clone(), size(i, v, quote!(context))],
					"+",
					depth * layout::TS_TAB + 5,
					depth,
					quote!(;),
				);
				quote!(n += $sum)
			};
			match f.label {
				Label::Required => {
					ser.push(key.clone());
					ser.extend(write(i, place.clone()));
					sizes.push(add(place.clone(), 1));
				}
				Label::Implicit => {
					let set = nonzero(i, &place)?;
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, place.clone()));
					ser.push(within(quote!(if ($(&set))), stmts));
					sizes.push(within(quote!(if ($(&set))), vec![add(place.clone(), 2)]));
				}
				Label::Optional => {
					let test = quote!(if ($(&place) !== undefined));
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, place.clone()));
					ser.push(within(test.clone(), stmts));
					sizes.push(within(test, vec![add(place.clone(), 2)]));
				}
				Label::Oneof(g) => {
					let gf = ctx.core.field(g);
					let test = quote!(if (_0.$(&gf)?.kind === $(quoted(&vname))));
					let value = quote!(_0.$gf.value);
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, value.clone()));
					ser.push(within(test.clone(), stmts));
					sizes.push(within(test, vec![add(value, 2)]));
				}
				Label::Repeated if wires[i] == Wire::Len => {
					let each = quote!(for (const v of $(&place) ?? []));
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(each.clone(), stmts));
					sizes.push(within(each, vec![add(quote!(v), 2)]));
				}
				Label::Repeated => {
					let total = |context: js::Tokens| {
						quote!($(&place).reduce((t: number, v) => t + $(size(i, quote!(v), context)), 0))
					};
					let test = quote!(if ($(&place) !== undefined && $(&place).length > 0));
					ser.push(within(
						test.clone(),
						vec![
							quote!($pb.writeKey(output, $(&n), 2);),
							quote!($pb.writeLen(output, $(total(ctx.sink())));),
							within(quote!(for (const v of $(&place))), write(i, quote!(v))),
						],
					));
					sizes.push(within(
						test,
						vec![quote!(n += $(&key_size) + $pb.lenSize($(total(quote!(context))));)],
					));
				}
			}
		}

		let defaults = if required.is_empty() {
			object(defaults, layout::TS_TAB + 17)
		} else {
			object(defaults, layout::TS_TAB + 19)
		};
		let out_decl = if required.is_empty() {
			quote!(const out: Ty = $defaults;)
		} else {
			quote!(const out = $defaults as Ty;)
		};
		let extend_params = params(
			quote!(input: $pinput),
			(ctx.code.args_param)(),
			vec![quote!(out: Ty)],
		);
		let extend_args = std::iter::once(quote!(input))
			.chain(
				ctx.core.params
					.iter()
					.map(|(n, _)| quote!($(ctx.core.arg(n.as_str())))),
			)
			.chain([quote!(out)])
			.collect();
		let missing = ctx.core.names.item(ctx.core.thrown_id("MissingRequiredField")?, "Error");
		let checks = required.iter().map(|(raw, fname)| {
			let error = quote!(new $(&missing)({ field: $(quoted(*raw)) }));
			quote! {
				if (out.$fname === undefined) {
					throw $error;
				}
			}
		});
		let size_body = if sizes.is_empty() {
			quote!(return 0;)
		} else {
			layout::lines(
				std::iter::once(quote!(let n = 0;))
					.chain(sizes)
					.chain([quote!(return n;)]),
			)
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(for s in ser join($['\r']) => $s)
			}

			export function $(ctx.func("deserialize_extend"))$extend_params: void {
				$(for p in pendings join($['\r']) => $p)
				while (input.remaining() > 0) {
					const [number, wire] = $pb.readKey(input);
					switch (number) {
						$(for a in arms join($['\r']) => $a)
						default:
							$pb.skip(input, wire);
					}
				}
				$(for f in finish join($['\r']) => $f)
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$out_decl
				$(layout::call(quote!($(ctx.func("deserialize_extend"))), extend_args));
				$(for c in checks join($['\r']) => $c)
				return out;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				$size_body
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Message {
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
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
	fn declare(&self, ctx: &pds2_core::specializer::NativeCx<pds2_core::lang::Lean>) -> Result<pds2_core::specializer::model::Tokens> {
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
