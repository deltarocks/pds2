use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, IrExpr, IrType, LoweringCx, MirScope, Op,
};
use pds2_core::hir::TypeId;
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::reflect;
use pds2_core::specializer::{
	EncodeCheck, RustCx, Scalar, TsCx, specialization_use,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

use super::{check_count_rust, check_count_ts, lower_count_arg, lower_virtual_size, virtual_size, virtual_size_ts};

fn buffer_rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let mut items = Vec::new();
	if ctx.core.variant.as_str() == "sized" {
		items.push(check_count_rust(ctx)?);
	}
	let vsize = virtual_size(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

fn buffer_ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let mut items = Vec::new();
	if ctx.core.variant.as_str() == "sized" {
		items.push(check_count_ts(ctx)?);
	}
	let vsize = virtual_size_ts(ctx);
	if !vsize.is_empty() {
		items.push(vsize);
	}
	Ok(items)
}

#[derive(Clone, Copy)]
pub struct Buffer;

impl StructLowering for Buffer {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let variant = reflect::native_variant(env.native);
		if env.types.is_some() {
			env.check_helper("Byte", Scalar::U8)?;
			match variant {
				"inline" => {
					specialization_use(env.native, "Count")
						.ok_or_else(|| anyhow!("buffer count type"))?;
				}
				"sized" => {}
				v => bail!("unknown buffer overload: {v:?}"),
			}
		}
		let check = (variant == "sized").then(|| EncodeCheck::CheckCount {
			arg: Ident::new("count"),
		});
		Ok(StructIr::alias(Type::bytes()).with_encode_check(check))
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

pds2_core::delegate_rust_struct_ir!(Buffer, extra: buffer_rust_extra);
pds2_core::delegate_ts_struct_ir!(Buffer, extra: buffer_ts_extra);

pds2_core::delegate_rust_codec_ir!(Buffer);

impl Upgrade for Buffer {
	fn name(&self) -> String {
		"buffer".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::buffer".to_owned()),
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
			..Default::default()
		}
	}
}

impl CodecLowering for Buffer {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let inline = cx.variant() == "inline";

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let bytes = enc.let_val(
			"bytes",
			IrType::Bytes,
			IrExpr::AsBytes(Box::new(IrExpr::SelfVal)),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(bytes.clone())));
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
			)?;
		} else {
			let expected = lower_count_arg(cx, &enc_scope)?;
			let err = match cx.thrown_id("LengthMismatch") {
				Ok(ty) => CodecError::Thrown {
					ty,
					value: None,
					context: Some(format!(
						"{} byte length disagrees with its count argument",
						cx.name(cx.id)
					)),
				},
				Err(_) => CodecError::runtime_ctx(
					"InvalidLength",
					format!(
						"{} byte length disagrees with its count argument",
						cx.name(cx.id)
					),
				),
			};
			enc.guard(int_cmp(CmpOp::Eq, len, expected), err);
		}
		enc.do_(Op::WriteBytes(bytes));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n = if inline {
			let count = cx.specialization_use("Count")?;
			let c = cx.decode_use(&mut dec, "count", count, &dec_scope)?;
			dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(c)))
		} else {
			let c = lower_count_arg(cx, &dec_scope)?;
			dec.let_val("n", IrType::INT, c)
		};
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "count is negative"),
		);
		let data = dec.let_("data", IrType::Bytes, Op::ReadBytes(n));
		let ret = IrExpr::BytesVal {
			ty: cx.id,
			val: Box::new(data),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_ts_codec_ir!(Buffer);

