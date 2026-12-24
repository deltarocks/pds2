use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_bin, int_cmp, not};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IrExpr, IrType, LoweringCx,
	MirScope, Op,
};
use pds2_core::hir;
use pds2_core::mir;
use pds2_core::specializer::reflect::use_of;
use pds2_core::specializer::{AstHir, VALUE, Wire};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct Padded;

#[derive(Clone, Copy)]
enum Padding {
	To(usize),
	Multiple(usize),
}

fn padding(native: &mir::NativeType) -> Result<Padding> {
	let arg = |name: &str| -> Result<Option<usize>> {
		match native.const_args.iter().find(|(n, _)| n.as_str() == name) {
			None => Ok(None),
			Some((_, hir::Value::Number(n))) => usize::try_from(*n)
				.map(Some)
				.map_err(|_| anyhow!("`{name}` should not be negative, got {n}")),
			Some((_, v)) => bail!("`{name}` should be a number, got {v:?}"),
		}
	};
	match (arg("octets")?, arg("multiple")?) {
		(Some(octets), None) => Ok(Padding::To(octets)),
		(None, Some(of)) => {
			ensure!(of > 0, "`multiple` should not be 0");
			Ok(Padding::Multiple(of))
		}
		_ => bail!("padding takes a constant `octets` or `multiple`"),
	}
}

impl AstHir for Padded {}

impl StructLowering for Padded {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		padding(env.native)?;
		let inner = use_of(env.native, VALUE)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

impl CodecLowering for Padded {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let pad_kind = padding(cx.native)?;
		let value_use = cx.specialization_use(VALUE)?;
		let invalid_padding = cx.thrown_id("InvalidPadding")?;

		let mut enc = cx.block();
		let mut cap = enc.sub();
		cx.encode_use(
			&mut cap,
			value_use,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&MirScope::for_self(cx.id),
		)?;
		let buf = enc.let_(
			"buf",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: Wire::Bytes,
				body: cap.finish_unit(),
			},
		);
		let written = enc.let_val("written", IrType::INT, IrExpr::Len(Box::new(buf.clone())));
		let pad_len = match pad_kind {
			Padding::To(octets) => {
				enc.guard(
					int_cmp(CmpOp::Le, written.clone(), int(octets as i128)),
					CodecError::runtime_ctx(
						"ExceedsFixedSize",
						format!(
							"{} takes more bytes than it is padded to ({octets})",
							cx.name(cx.id)
						),
					),
				);
				int_bin(IntBinOp::Sub, int(octets as i128), written)
			}
			Padding::Multiple(of) => int_bin(
				IntBinOp::Sub,
				int_bin(IntBinOp::NextMultipleOf, written.clone(), int(of as i128)),
				written,
			),
		};
		enc.do_(Op::WriteBytes(buf));
		enc.do_(Op::WriteBytes(IrExpr::ZeroBytes(Box::new(pad_len))));

		let mut dec = cx.block();
		let (inner, pad) = match pad_kind {
			Padding::To(octets) => {
				let mut sub = dec.sub();
				let mut inner_blk = sub.sub();
				let val = cx.decode_use(&mut inner_blk, "v", value_use, &MirScope::empty())?;
				let inner = sub.let_(
					"inner",
					IrType::Pds(value_use.target),
					Op::MapErr {
						body: inner_blk.finish(val),
						match_runtime: "NotEnoughData",
						new_err: CodecError::runtime("ExceedsFixedSize"),
					},
				);
				let pad = sub.let_("pad", IrType::Bytes, Op::ReadRestBytes);
				let pair = dec.let_(
					"pair",
					IrType::Tuple(vec![IrType::Pds(value_use.target), IrType::Bytes]),
					Op::SubInput {
						len: int(octets as i128),
						body: sub.finish(IrExpr::Tuple(vec![inner, pad])),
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
			}
			Padding::Multiple(of) => {
				let mut m = dec.sub();
				let val = cx.decode_use(&mut m, "v", value_use, &MirScope::empty())?;
				let measured = dec.let_(
					"measured",
					IrType::Tuple(vec![IrType::Pds(value_use.target), IrType::Bytes]),
					Op::MeasureRead {
						body: m.finish(val),
					},
				);
				let inner = IrExpr::TupleGet {
					tuple: Box::new(measured.clone()),
					index: 0,
				};
				let raw = IrExpr::TupleGet {
					tuple: Box::new(measured),
					index: 1,
				};
				let read = dec.let_val("read", IrType::INT, IrExpr::Len(Box::new(raw)));
				let pad_len = int_bin(
					IntBinOp::Sub,
					int_bin(IntBinOp::NextMultipleOf, read.clone(), int(of as i128)),
					read,
				);
				let pad = dec.let_("pad", IrType::Bytes, Op::ReadBytes(pad_len));
				(inner, pad)
			}
		};
		dec.guard(
			not(IrExpr::AnyNonZero(Box::new(pad))),
			CodecError::thrown_unit(invalid_padding),
		);
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Padded);
pds2_core::delegate_ts_codec_ir!(Padded);

