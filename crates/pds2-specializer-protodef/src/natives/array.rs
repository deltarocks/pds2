use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::rust;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IrConst, IrExpr,
	IrType, LoweringCx, MirScope,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::eval::int_of;
use pds2_core::specializer::reflect;
use pds2_core::specializer::{
	AstHir, Embed, EncodeCheck, RustCx, TsCx, VALUE, ViewPolicy, specialization_use,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

use super::{check_count_rust, check_count_ts, lower_count_arg, lower_virtual_size, virtual_size, virtual_size_ts};

pub const MAX_STACK_ARRAY: usize = 128;

pub fn const_count(native: &mir::NativeType) -> Option<usize> {
	let (_, e) = native.ref_args.iter().find(|(n, _)| n.as_str() == "count")?;
	usize::try_from(int_of(e)?).ok()
}

#[derive(Clone, Copy)]
pub struct Array;

fn array_rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let mut items = Vec::new();
	if const_count(ctx.core.native).is_none() && ctx.core.variant.as_str() == "sized" {
		items.push(check_count_rust(ctx)?);
	}
	let vsize = virtual_size(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

fn array_ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let mut items = Vec::new();
	if const_count(ctx.core.native).is_none() && ctx.core.variant.as_str() == "sized" {
		items.push(check_count_ts(ctx)?);
	}
	let vsize = virtual_size_ts(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

impl StructLowering for Array {
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn view_borrows_bytes(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let elem = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("array element type"))?
			.target;
		let variant = reflect::native_variant(env.native);
		if env.types.is_some() {
			match variant {
				"inline" => {
					specialization_use(env.native, "Count")
						.ok_or_else(|| anyhow!("array count type"))?;
				}
				"sized" => {}
				v => bail!("unknown array overload: {v:?}"),
			}
		}
		if let Some(len) = const_count(env.native) {
			let embed = if (1..=MAX_STACK_ARRAY).contains(&len) {
				Embed::Fixed
			} else {
				Embed::Indirect
			};
			return Ok(StructIr::alias(Type::array(
				Type::Ref {
					id: elem,
					slot: Some(Ident::new(VALUE)),
					embed,
				},
				len,
			)));
		}
		let check = (variant == "sized").then(|| EncodeCheck::CheckCount {
			arg: Ident::new("count"),
		});
		Ok(
			StructIr::alias(Type::seq(Type::ref_indirect(elem, Some(Ident::new(VALUE)))))
				.with_encode_check(check),
		)
	}
	fn lower_virtual_field(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		_scope: &MirScope,
	) -> Result<IrExpr> {
		lower_virtual_size(cx, base, id, native, name)
	}
}

pds2_core::delegate_rust_struct_ir!(Array, extra: array_rust_extra);
pds2_core::delegate_ts_struct_ir!(Array, extra: array_ts_extra);

pds2_core::delegate_rust_codec_ir!(Array);

impl AstHir for Array {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"array does not accept a body, got {:?}",
			ctx.body
		);
		match ctx.variant.as_str() {
			"inline" => ensure!(
				ctx.types.contains_key(&Ident::new("Count")),
				"array::inline needs a `Count:` type binding"
			),
			"sized" => ensure!(
				ctx.args.iter().any(|(n, _)| n.as_str() == "count"),
				"array::sized needs a `count:` argument"
			),
			v => bail!("unknown array overload: {v:?}"),
		}
		Ok(vec![])
	}
}

impl Upgrade for Array {
	fn name(&self) -> String {
		"array".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			library: None,
			specializer: Some("protodef::array".to_owned()),
			is_void: false,
			scalar: None,
			encoding: None,
			view: None,
			default: NativeSigVariant {
				value_generic: true,
				..Default::default()
			},
			variants: BTreeMap::from_iter([
				(
					"inline".to_owned(),
					NativeSigVariant {
						generics: BTreeSet::from_iter(["Count".to_owned()]),
						..Default::default()
					},
				),
				(
					"sized".to_owned(),
					NativeSigVariant {
						args: BTreeSet::from_iter(["count".to_owned()]),
						..Default::default()
					},
				),
			]),
		}
	}
}

impl CodecLowering for Array {
	fn reserves(&self) -> bool {
		true
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let inline = cx.variant() == "inline";

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let items = enc.let_val(
			"items",
			IrType::List(Box::new(IrType::Pds(value.target))),
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(items.clone())));
		if inline {
			let count = cx.specialization_use("Count")?;
			cx.encode_use(
				&mut enc,
				count,
				IrExpr::Number {
					ty: count.target,
					val: Box::new(len),
				},
				&enc_scope,
			)
			.context("count")?;
		} else {
			let expected = lower_count_arg(cx, &enc_scope)?;
			let err = match cx.thrown_id("LengthMismatch") {
				Ok(ty) => CodecError::Thrown {
					ty,
					value: None,
					context: Some(format!(
						"{} item count disagrees with its count argument",
						cx.name(cx.id)
					)),
				},
				Err(_) => CodecError::runtime_ctx(
					"InvalidLength",
					format!(
						"{} item count disagrees with its count argument",
						cx.name(cx.id)
					),
				),
			};
			enc.guard(int_cmp(CmpOp::Eq, len, expected), err);
		}
		enc.for_each(items, "item", IrType::Pds(value.target), |b, item, _| {
			cx.encode_use(b, value, item, &enc_scope)
		})?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let count_val = if inline {
			let count = cx.specialization_use("Count")?;
			let c = cx.decode_use(&mut dec, "count", count, &dec_scope)?;
			dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(c)))
		} else {
			let c = lower_count_arg(cx, &dec_scope)?;
			dec.let_val("n", IrType::INT, c)
		};
		dec.guard(
			int_cmp(CmpOp::Ge, count_val.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "count is negative"),
		);
		let out_items = dec.let_mut(
			"items",
			IrType::List(Box::new(IrType::Pds(value.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(value.target))),
		);
		dec.repeat(count_val, |b, _| {
			let item = cx.decode_use(b, "item", value, &dec_scope)?;
			b.assign(
				out_items,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(out_items)),
					item: Box::new(item),
				},
			);
			Ok(())
		})?;
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(out_items))),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_ts_codec_ir!(Array);

