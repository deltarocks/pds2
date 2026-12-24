use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::ast::{self, Ident, Statement};
use pds2_core::codec::builder::{in_range, int, int_range};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrExpr, IrType, LoweringCx, Op,
};
use pds2_core::hir::{self, HirSpecializerCtx};
use pds2_core::mir;
use pds2_core::specializer::{AstHir, Projection, Scalar, Wire};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade, UpgradeCtx, declare};

/// Packed named integers, MSB-first. Each field projects to the smallest native int
/// that fits its bit width.
#[derive(Clone, Copy)]
pub struct Bitfield;

pub struct BitfieldEntry {
	pub name: Ident,
	pub size: u32,
	pub signed: bool,
	/// width of the smallest native int fitting `size`
	pub bits: u32,
}

impl BitfieldEntry {
	/// the primitive the entry projects to (`i32`, `u8`, ...)
	fn prim(&self) -> String {
		format!("{}{}", if self.signed { "i" } else { "u" }, self.bits)
	}
}

fn bitfield_entry(name: &Ident, size: Option<i128>, signed: Option<bool>) -> Result<BitfieldEntry> {
	let size = match size {
		Some(n) if n > 0 => n,
		_ => bail!("bitfield field {name:?} needs a positive integer `size`"),
	};
	let Some(signed) = signed else {
		bail!("bitfield field {name:?}: `signed` should be a boolean");
	};
	let bits = match size {
		0..=8 => 8,
		9..=16 => 16,
		17..=32 => 32,
		33..=64 => 64,
		_ => bail!("bitfield field {name:?} larger than 64 bits"),
	};
	Ok(BitfieldEntry {
		name: name.clone(),
		size: size as u32,
		signed,
		bits,
	})
}

pub fn bitfield_entries(body: &[mir::BodyItem]) -> Result<Vec<BitfieldEntry>> {
	body.iter()
		.map(|f| {
			let size = match f.constant("size") {
				Some(mir::Value::Signed(n)) => Some(*n),
				Some(mir::Value::Unsigned(n)) => i128::try_from(*n).ok(),
				_ => None,
			};
			let signed = match f.constant("signed") {
				Some(mir::Value::Bool(b)) => Some(*b),
				_ => None,
			};
			bitfield_entry(f.expect_name()?, size, signed)
		})
		.collect()
}

impl AstHir for Bitfield {
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		let entries = ctx
			.body
			.iter()
			.map(|f| {
				let size = match f.constant("size") {
					Some(hir::Value::Number(n)) => Some(*n),
					_ => None,
				};
				let signed = match f.constant("signed") {
					Some(hir::Value::Bool(b)) => Some(*b),
					_ => None,
				};
				bitfield_entry(f.expect_name()?, size, signed)
			})
			.collect::<Result<Vec<_>>>()?;
		let widths: Vec<String> = entries.iter().map(|e| e.prim().to_uppercase()).collect();
		let fields = entries
			.iter()
			.zip(&widths)
			.map(|(e, w)| Ok((e.name.clone(), ctx.helper(w)?)))
			.collect::<Result<_>>()?;
		let unused = ["U16", "U32", "U64", "I8", "I16", "I32", "I64"]
			.into_iter()
			.filter(|w| !widths.iter().any(|used| used == w))
			.map(Ident::new)
			.collect();
		Ok(Projection {
			fields,
			unused,
			..Default::default()
		})
	}
}

impl StructLowering for Bitfield {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			let entries = bitfield_entries(&env.native.body)?;
			let total: u32 = entries.iter().map(|e| e.size).sum();
			ensure!(
				total.is_multiple_of(8),
				"bitfield does not pack into whole bytes: {total} bits"
			);
			env.check_helper("U8", Scalar::U8)?;
		}
		let fields = env
			.native
			.fields
			.iter()
			.map(|(n, ty)| Field::named(n.clone(), Type::ref_fixed(ty.target, Some(n.clone()))))
			.collect();
		Ok(StructIr::nominal(Type::product(fields)))
	}
}

impl Upgrade for Bitfield {
	fn name(&self) -> String {
		"bitfield".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::bitfield".to_owned()),
			default: NativeSigVariant {
				accepts_body: Some(vec![Statement::simple(
					declare("item", "field")
						.block(ast::Block {
							statements: vec![
								Statement::simple(declare("argument", "size").build_values()),
								Statement::simple(
									declare("argument", "signed")
										.then(vec![ast::Value::new_simple_item("false")]),
								),
							],
							..Default::default()
						})
						.build_values(),
				)]),
				..Default::default()
			},
			..Default::default()
		}
	}

	fn upgrade(&self, data: &[serde_json::Value], ctx: &mut UpgradeCtx) -> Result<Vec<ast::Value>> {
		ensure!(data.len() == 1, "bitfield should have exactly one argument");
		let data = data[0]
			.as_array()
			.ok_or_else(|| anyhow!("bitfield argument should be array"))?;
		let mut statements = Vec::new();
		for item in data {
			let item = item
				.as_object()
				.ok_or_else(|| anyhow!("bitfield entry should be object"))?;
			let name = item
				.get("name")
				.and_then(serde_json::Value::as_str)
				.ok_or_else(|| anyhow!("bitfield entry missing name"))?;
			let size = item
				.get("size")
				.ok_or_else(|| anyhow!("bitfield entry missing size"))?;
			let signed = item
				.get("signed")
				.and_then(serde_json::Value::as_bool)
				.unwrap_or(false);
			statements.push(Statement::simple(
				ast::Item::simple_builder("field")
					.argsb(
						ast::ItemArgs::builder()
							.arg(ast::Value::new_simple_item(name))
							.named("size", ctx.upgrade_value(size)?)
							.named(
								"signed",
								ast::Value::new_simple_item(if signed { "true" } else { "false" }),
							),
					)
					.build_values(),
			));
		}
		Ok(ast::Item::simple_builder("bitfield")
			.block(ast::Block {
				attributes: Default::default(),
				statements,
				root: false,
			})
			.build_values())
	}
}

impl CodecLowering for Bitfield {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let entries = bitfield_entries(&cx.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		ensure!(
			total.is_multiple_of(8),
			"bitfield does not pack into whole bytes: {total} bits"
		);

		let mut enc = cx.block();
		let mut bits_blk = enc.sub();
		for e in &entries {
			let val = bits_blk.let_val(
				e.name.as_str(),
				IrType::INT,
				IrExpr::AsInt(Box::new(IrExpr::RecordField {
					base: Box::new(IrExpr::SelfVal),
					field: e.name.clone(),
				})),
			);
			let (lo, hi) = int_range(e.size, e.signed);
			bits_blk.guard(
				in_range(val.clone(), lo, hi),
				CodecError::runtime_ctx(
					"IntegerOverflow",
					format!("{:?} does not fit {} bits", e.name, e.size),
				),
			);
			bits_blk.do_(Op::WriteBits {
				val,
				count: int(i128::from(e.size)),
			});
		}
		let packed = enc.let_(
			"packed",
			IrType::Bits,
			Op::CaptureEncode {
				wire: Wire::Bits,
				body: bits_blk.finish_unit(),
			},
		);
		enc.do_(Op::WriteBytes(IrExpr::BitsToBytes(Box::new(packed))));

		let mut dec = cx.block();
		let raw = dec.let_(
			"raw",
			IrType::Bytes,
			Op::ReadBytes(int(i128::from(total / 8))),
		);
		let mut read_blk = dec.sub();
		let mut fields = Vec::with_capacity(entries.len());
		for e in &entries {
			let (_, ty) = cx
				.native
				.fields
				.iter()
				.find(|(f, _)| *f == e.name)
				.ok_or_else(|| anyhow!("bitfield lacks field {:?}", e.name))?;
			let raw_bits = read_blk.let_(
				e.name.as_str(),
				IrType::INT,
				Op::ReadBits(int(i128::from(e.size))),
			);
			let n = if e.signed {
				IrExpr::SignExtend {
					val: Box::new(raw_bits),
					bits: e.size,
				}
			} else {
				raw_bits
			};
			fields.push((
				e.name.clone(),
				IrExpr::Number {
					ty: ty.target,
					val: Box::new(n),
				},
			));
		}
		let built = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(fields),
		};
		let decoded = dec.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(cx.id), IrType::INT]),
			Op::DecodeFrom {
				wire: Wire::Bits,
				buf: IrExpr::BytesToBits(Box::new(raw)),
				body: read_blk.finish(built),
			},
		);
		let ret = IrExpr::TupleGet {
			tuple: Box::new(decoded),
			index: 0,
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Bitfield);
pds2_core::delegate_ts_codec_ir!(Bitfield);

