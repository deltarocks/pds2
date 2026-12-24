use anyhow::Result;

use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp, not};
use pds2_core::codec::{
	Block, BlockBuilder, CmpOp, CodecError, CodecIr, CodecLowering, ConstructKind, IntBinOp,
	IrConst, IrExpr, IrPattern, IrType, LoweringCx, MirScope, Op,
};
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, TypeKind};
use pds2_core::specializer::Wire as CodecWire;

use super::{Label, Message, Plan, Wire, embedded_message, plan, reaches_required};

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
	b: &mut BlockBuilder<'b, 'a>,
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
	b: &mut BlockBuilder<'b, 'a>,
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
										wire: CodecWire::Bytes,
										body: cap.finish_unit(),
									},
								);
								encode_len(
									cx,
									b,
									len_use,
									IrExpr::Len(Box::new(buf.clone())),
									&enc_scope,
								)?;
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
										wire: CodecWire::Bytes,
										body: cap.finish_unit(),
									},
								);
								encode_key(cx, b, key_use, f.number, Wire::Len as u8, &enc_scope)?;
								encode_len(
									cx,
									b,
									len_use,
									IrExpr::Len(Box::new(buf.clone())),
									&enc_scope,
								)?;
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
							wire: CodecWire::Bytes,
							body: cap.finish_unit(),
						},
					);
					present_blk.if_then(not(ir_is_zero(wire, buf.clone())), |b| {
						encode_key(cx, b, key_use, f.number, wire as u8, &enc_scope)?;
						if wire == Wire::Len {
							encode_len(
								cx,
								b,
								len_use,
								IrExpr::Len(Box::new(buf.clone())),
								&enc_scope,
							)?;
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
								wire: CodecWire::Bytes,
								body: cap.finish_unit(),
							},
						);
						encode_len(
							cx,
							&mut present_blk,
							len_use,
							IrExpr::Len(Box::new(buf.clone())),
							&enc_scope,
						)?;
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
				format!("pending_{}", f.name.as_str()),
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
				let plen =
					packed_blk.let_val("plen", IrType::INT, IrExpr::AsInt(Box::new(plen_raw)));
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
					cond: int_cmp(
						CmpOp::Eq,
						wire_var.clone(),
						int(i128::from(Wire::Len as u8)),
					),
					then_blk: packed_blk.finish_unit(),
					else_blk: Block::empty(),
				});
			}
			arm.guard(
				int_cmp(
					CmpOp::Eq,
					wire_var.clone(),
					int(i128::from(wires[i] as u8)),
				),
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
				let (msg, _, args) = cx.resolve_use(f.ty, &dec_scope)?;
				arm.do_(Op::CheckPart {
					ty: msg,
					codec: cx.codec,
					args,
					part: chunk.clone(),
					missing: match reaches_required(cx.types, msg, &mut vec![]) {
						true => Some(cx.thrown_id("MissingRequiredField")?),
						false => None,
					},
				});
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
			field_arms.push((
				IrPattern::Const(IrConst::Int(i128::from(f.number))),
				arm.finish_unit(),
			));
		}

		let mut zero = loop_blk.sub();
		zero.fail(CodecError::runtime("InvalidFieldNumber"));
		field_arms.push((IrPattern::Const(IrConst::Int(0)), zero.finish_unit()));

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
					wire: CodecWire::Bytes,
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
				int_cmp(
					CmpOp::Eq,
					consumed,
					IrExpr::Len(Box::new(IrExpr::Var(buf_var))),
				),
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
