use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use pds2_core::ast::{self, Ident, Statement};
use pds2_core::codec::builder::{
	bool_, in_range, int, int_bin, int_cmp, int_range, not,
};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CodecRuntime, CmpOp, ConstructKind, IntBinOp, IrConst,
	IrExpr, IrPattern, IrType, LoweringCx, MirScope, Op, SizeCx,
};
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::int_of;
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::reflect::{self, record_of, use_of};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, Embed, EncodeCheck, FunctionCodegen, Projection, Registry,
	RustCodecCx, RustCx, RustWireCodec, Scalar, TsCx, VALUE, ViewPolicy, byte_scalar, param_ty,
	specialization_use,
};
#[cfg(prefer_ir)]
use pds2_core::specializer::{RustDefault, RustShared, RustView};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::RustRepr;
use pds2_core::specializer::ts::int_as;
use pds2_core::lang::js;
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};
use pds2_specializer_bytes::{Endian, fixed_numeric};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade, UpgradeCtx};

fn invalid(error: &str) -> rust::Tokens {
	quote!(.map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {})))
}

fn overflow(ctx: &RustCx) -> Result<rust::Tokens> {
	Ok(quote!(.map_err(|_| $(ctx.core.thrown("LengthOverflow")?) {})))
}

fn write_count(ctx: &RustCx, count: TypeId) -> Result<rust::Tokens> {
	let len = quote!(&_0.len().try_into()$(overflow(ctx)?)?);
	Ok(quote!($(layout::call(ctx.core.names.serialize(count), vec![len, quote!(output)]))?;))
}

fn read_count(ctx: &RustCx, count: TypeId) -> rust::Tokens {
	let chain = layout::chain_at(
		quote!($(ctx.core.names.deserialize(count))(input)?),
		vec![quote!(.try_into()), quote!($(invalid("InvalidLength"))?)],
		quote!(;),
		layout::TAB + "let count: usize = ".len(),
	);
	quote!(let count: usize = $chain)
}

fn arg_count() -> rust::Tokens {
	quote!(let count: usize = (*args.count).try_into()$(invalid("InvalidLength"))?;)
}

fn count_size(ctx: &RustCx, count: TypeId) -> rust::Tokens {
	let mut args = vec![quote!(&_0.len().try_into().unwrap_or_default())];
	if ctx.core.names.sized_in_context(count) {
		args.push(quote!(context));
	}
	layout::call(ctx.core.names.size_of(count), args)
}

fn check_size(ctx: &RustCx) -> Result<rust::Tokens> {
	Ok(match ctx.core.virtual_field("size") {
		Some(virt) if (ctx.code.virtual_used)("size") => {
			quote!(let _: $(ctx.core.names.ty(virt)) = _0.len().try_into()$(overflow(ctx)?)?;)
		}
		_ => quote!(),
	})
}

fn virtual_size(ctx: &RustCx) -> rust::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			pub fn virtual_size$(ctx.lt())(_0: &$(ctx.this())) -> $(ctx.core.names.ty(virt)) {
				_0.len().try_into().unwrap_or_default()
			}
		},
		None => quote!(),
	}
}

fn check_count_ts(ctx: &TsCx) -> Result<js::Tokens> {
	let mismatch = &ctx.core.names.item(ctx.core.thrown_id("LengthMismatch")?, "Error");
	Ok(quote! {
		export function check_count(_0: Ty, count: number | bigint): void {
			if (Number(count) !== _0.length) {
				throw new $mismatch();
			}
		}
	})
}

fn virtual_size_ts(ctx: &TsCx) -> js::Tokens {
	match ctx.core.virtual_field("size") {
		Some(virt) => quote! {
			export function virtual_size(_0: Ty): $(ctx.core.names.ty(virt)) {
				return $(int_as(ctx.core.names, virt, quote!(_0.length)));
			}
		},
		None => quote!(),
	}
}

fn lower_virtual_size(
	cx: &LoweringCx,
	base: IrExpr,
	id: TypeId,
	native: &mir::NativeType,
	name: &Ident,
) -> Result<IrExpr> {
	ensure!(
		name.as_str() == "size",
		"{} has no virtual field {name:?}",
		cx.name(id)
	);
	let len = IrExpr::Len(Box::new(base));
	if let Some((_, ty)) = native.virtual_fields.iter().find(|(n, _)| n == name) {
		return Ok(IrExpr::Coerce {
			val: Box::new(len),
			ty: ty.target,
		});
	}
	Ok(len)
}

/// Packed named integers, MSB-first. Each field projects to the smallest native int
/// that fits its bit width.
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

pds2_core::delegate_layout_ir!(Bitfield);
pds2_core::delegate_value_model_ir!(Bitfield);
pds2_core::delegate_lean_struct_ir!(Bitfield);
pds2_core::delegate_rust_struct_ir!(Bitfield);
pds2_core::delegate_ts_struct_ir!(Bitfield);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Bitfield);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bitfield {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Bitfield {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let entries = bitfield_entries(&ctx.core.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		ensure!(
			total.is_multiple_of(8),
			"bitfield does not pack into whole bytes: {total} bits"
		);
		let bytes = total / 8;
		let u8id = ctx.core.helper("U8", pds2_core::specializer::Scalar::U8)?;
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);

		let acc_ty = match bytes {
			1 => "u8",
			2 => "u16",
			3..=4 => "u32",
			5..=8 => "u64",
			_ => "u128",
		};
		let fname = |e: &BitfieldEntry| ctx.core.field(e.name.as_str());
		let mut pack = Vec::new();
		let mut extract = Vec::new();
		let mut offset = 0;
		for e in &entries {
			let shift = total - offset - e.size;
			let mask = format!("{:#x}", (1u128 << e.size) - 1);
			let prim = e.prim();
			let field = fname(e);
			pack.push(if shift == 0 {
				quote!(acc |= (_0.$(&field) as $acc_ty) & $(&mask);)
			} else {
				quote!(acc |= ((_0.$(&field) as $acc_ty) & $(&mask)) << $(shift.to_string());)
			});
			let shifted = if shift == 0 {
				quote!(acc & $(&mask))
			} else {
				quote!((acc >> $(shift.to_string())) & $(&mask))
			};
			extract.push(if e.signed {
				// place the value at the top of the int and arithmetic-shift back down
				// to sign-extend
				let pad = e.bits - e.size;
				quote! {
					let $field = (((($shifted) as u$(e.bits.to_string())) << $(pad.to_string())) as $(&prim)) >> $(pad.to_string());
				}
			} else {
				quote! {
					let $field = ($shifted) as $(&prim);
				}
			});
			offset += e.size;
		}

		let built = layout::record(
			quote!(Ty),
			entries.iter().map(|e| quote!($(fname(e)))).collect(),
		);
		let write_bytes = if bytes == 1 {
			quote!($(ctx.core.names.serialize(u8id))(&acc, output)?;)
		} else {
			quote! {
				for i in (0..$(bytes.to_string())u32).rev() {
					$(ctx.core.names.serialize(u8id))(&(((acc >> (i * 8)) & 0xff) as u8), output)?;
				}
			}
		};
		let read_bytes = if bytes == 1 {
			quote!(let acc = $(ctx.core.names.deserialize(u8id))(input)?;)
		} else {
			quote! {
				let mut acc: $acc_ty = 0;
				for _ in 0..$(bytes.to_string())u32 {
					acc = (acc << 8) | ($(ctx.core.names.deserialize(u8id))(input)? as $acc_ty);
				}
			}
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				let mut acc: $acc_ty = 0;
				$(for p in &pack join($['\r']) => $p)
				$write_bytes
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				$read_bytes
				$(for t in extract join($['\r']) => $t)
				Ok($built)
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(bytes.to_string())
			}
		})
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
				accepts_body: Some("item(field) { argument(size); argument(signed) => false; };"),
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

/// A `Value`-typed integer projected to a set of named booleans, one per flag bit.
pub struct Bitflags;

impl AstHir for Bitflags {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		let bool_ty = ctx.helper("Flag")?;
		ctx.body
			.iter()
			.map(|f| Ok((f.expect_name()?.clone(), bool_ty.clone())))
			.collect()
	}
}

impl StructLowering for Bitflags {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			use_of(env.native, VALUE)?;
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

#[cfg(not(prefer_ir))]
fn bitflags_rust_extra(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let bit = |i: usize| format!("{:#x}", 1u64 << i);
	Ok(vec![quote! {
		fn pack(_0: &Ty) -> u64 {
			let mut acc: u64 = 0;
			$(for (i, (name, _)) in ctx.core.native.fields.iter().enumerate() join($['\r']) =>
				if _0.$(ctx.core.field(name.as_str())) {
					acc |= $(bit(i));
				}
			)
			acc
		}
	}])
}

#[cfg(not(prefer_ir))]
fn bitflags_ts_extra(ctx: &TsCx) -> Result<Vec<js::Tokens>> {
	let bit = |i: usize| format!("{:#x}n", 1u64 << i);
	Ok(vec![quote! {
		function pack(_0: Ty): bigint {
			let acc = 0n;
			$(for (i, (name, _)) in ctx.core.native.fields.iter().enumerate() join($['\r']) =>
				if (_0.$(name.as_str())) {
					acc |= $(bit(i));
				}
			)
			return acc;
		}
	}])
}

pds2_core::delegate_layout_ir!(Bitflags);
pds2_core::delegate_lean_struct_ir!(Bitflags);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_struct_ir!(Bitflags);
#[cfg(not(prefer_ir))]
pds2_core::delegate_rust_struct_ir!(Bitflags, extra: bitflags_rust_extra);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_struct_ir!(Bitflags);
#[cfg(not(prefer_ir))]
pds2_core::delegate_ts_struct_ir!(Bitflags, extra: bitflags_ts_extra);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Bitflags);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bitflags {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl Bitflags {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value = ctx.core.specialization("Value")?;
		let bit = |i: usize| format!("{:#x}", 1u64 << i);
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);

		let built = layout::record(
			quote!(Ty),
			ctx.core.native
				.fields
				.iter()
				.enumerate()
				.map(|(i, (name, _))| quote!($(ctx.core.field(name.as_str())): acc & $(bit(i)) != 0))
				.collect(),
		);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(layout::call(
					ctx.core.names.serialize(value),
					vec![quote!(&(pack(_0) as $(ctx.core.names.ty(value)))), quote!(output)],
				))
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				let acc = $(ctx.core.names.deserialize(value))(input)? as u64;
				Ok($built)
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(ctx.core.names.sized(value, quote!(&(pack(_0) as $(ctx.core.names.ty(value))))))
			}
		})
	}
}

impl Upgrade for Bitflags {
	fn name(&self) -> String {
		"bitflags".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::bitflags".to_owned()),
			default: NativeSigVariant {
				accepts_body: Some("item(flag);"),
				value_generic: true,
				..Default::default()
			},
			..Default::default()
		}
	}

	fn upgrade(&self, data: &[serde_json::Value], ctx: &mut UpgradeCtx) -> Result<Vec<ast::Value>> {
		ensure!(data.len() == 1, "bitflags should have exactly one argument");
		let obj = data[0]
			.as_object()
			.ok_or_else(|| anyhow!("bitflags needs object"))?;

		let ty = obj
			.get("type")
			.ok_or_else(|| anyhow!("bitflags missing type"))?;
		let flags = obj
			.get("flags")
			.and_then(serde_json::Value::as_array)
			.ok_or_else(|| anyhow!("bitflags missing flags"))?;
		let mut statements = Vec::new();
		for flag in flags {
			let flag = flag
				.as_str()
				.ok_or_else(|| anyhow!("flag should be string"))?;
			statements.push(Statement::simple(
				ast::Item::simple_builder("flag")
					.argsb(ast::ItemArgs::builder().arg(ast::Value::new_simple_item(flag)))
					.build_values(),
			));
		}
		Ok(ast::Item::simple_builder("bitflags")
			.block(ast::Block {
				attributes: Default::default(),
				statements,
				root: false,
			})
			.then(
				ctx.wrapped(|ctx| ctx.upgrade_type(ty.clone()))
					.context("bitflags value")?,
			))
	}
}

pub const MAX_STACK_ARRAY: usize = 128;

pub fn const_count(native: &mir::NativeType) -> Option<usize> {
	let (_, e) = native.ref_args.iter().find(|(n, _)| n.as_str() == "count")?;
	usize::try_from(int_of(e)?).ok()
}

pub struct Array;

fn array_check(
	_types: &mir::TypeMap,
	_reg: &Registry,
	_id: TypeId,
	native: &mir::NativeType,
) -> Option<EncodeCheck> {
	(const_count(native).is_none() && reflect::native_variant(native) == "sized").then(|| {
		EncodeCheck::CheckCount {
			arg: Ident::new("count"),
		}
	})
}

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
		Ok(StructIr::alias(Type::seq(Type::ref_indirect(
			elem,
			Some(Ident::new(VALUE)),
		))))
	}
}

pds2_core::delegate_layout_ir!(Array, check: array_check);
pds2_core::delegate_lean_struct_ir!(Array);
pds2_core::delegate_rust_struct_ir!(Array, extra: array_rust_extra);
pds2_core::delegate_ts_struct_ir!(Array, extra: array_ts_extra);

impl ValueModel for Array {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		pds2_core::struct_ir::value::construct_with(self, cx, id, native, value)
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Array, RustDefault, RustShared);

#[cfg(prefer_ir)]
impl<C: RustWireCodec<RustView>> FunctionCodegen<Rust, C, RustView> for Array {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, RustView>())
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Array {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Array {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("array element type")?;
		let value = value_use.target;
		let count_const = const_count(ctx.core.native);
		let bytes = byte_scalar(ctx.core.types, value).filter(|_| ctx.view);
		let lt = &ctx.lt();
		let this = &ctx.this();
		let bit_sized = ctx.wire.bit_sized();
		let fixed = match bit_sized {
			false => fixed_numeric(ctx.core.types, value),
			true => None,
		};
		let min = match bit_sized {
			false => CodecRuntime::new(ctx.core.elab).min_size("bytes", value),
			true => 0,
		};
		let raw_u8 = fixed.is_some_and(|f| f.scalar == Scalar::U8);
		let read_items = &match count_const {
			Some(n) => match (bytes, fixed) {
				(Some("i8"), _) => quote!(Ok(input.i8_array()?)),
				(Some(_), _) => quote!(Ok(input.u8_array()?)),
				(None, Some(f)) if n > MAX_STACK_ARRAY => match f.endian {
					Endian::Be => quote!(Ok(input.read_be_boxed_array()?)),
					Endian::Le => quote!(Ok(input.read_le_boxed_array()?)),
				},
				(None, Some(f)) => match f.endian {
					Endian::Be => quote!(Ok(input.read_be_array()?)),
					Endian::Le => quote!(Ok(input.read_le_array()?)),
				},
				(None, None) if n == 0 => quote!(Ok([])),
				(None, None) if n > MAX_STACK_ARRAY => {
					let expect = (min > 0).then(|| {
						quote!(input.expect($(n.saturating_mul(min).to_string()))?;)
					});
					quote! {
						$expect
						let mut out = Vec::with_capacity($(n.to_string()));
						for _ in 0..$(n.to_string()) {
							out.push($(ctx.deserialize_at(value_use, 2 * layout::TAB + "out.push(?);".len()))?);
						}
						Ok(out.into_boxed_slice().try_into().ok().expect("exact length"))
					}
				}
				(None, None) => {
					let expect = (min > 0).then(|| {
						quote!(input.expect($(n.saturating_mul(min).to_string()))?;)
					});
					let try_array = rust::import("crate::pds", "try_array");
					quote! {
						$expect
						$try_array(|| $(ctx.deserialize_call(value_use)))
					}
				}
			},
			None => {
				let expect = match min {
					0 => None,
					1 => Some(quote!(input.expect(count)?;)),
					m => Some(quote!(input.expect(count.saturating_mul($(m.to_string())))?;)),
				};
				match (bytes, fixed) {
					(Some("i8"), _) => quote!(Ok(input.i8_slice(count)?)),
					(Some(_), _) => quote!(Ok(input.u8_slice(count)?)),
					(None, Some(f)) => match f.endian {
						Endian::Be => quote!(Ok(input.read_be_vec(count)?)),
						Endian::Le => quote!(Ok(input.read_le_vec(count)?)),
					},
					(None, None) => quote! {
						$expect
						let mut out = Vec::with_capacity(count.min(input.remaining()));
						for _ in 0..count {
							out.push($(ctx.deserialize_at(value_use, 2 * layout::TAB + "out.push(?);".len()))?);
						}
						Ok(out)
					},
				}
			}
		};
		let write_items = &if raw_u8 {
			if bytes.is_some() {
				quote!(output.write(*_0);)
			} else if count_const.is_some_and(|n| n > MAX_STACK_ARRAY) {
				quote!(output.write(_0.as_slice());)
			} else {
				quote!(output.write(_0);)
			}
		} else {
			quote! {
				for e in _0.iter() {
					$(ctx.core.names.serialize(value))(e, output)?;
				}
			}
		};
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let check_size = &check_size(ctx)?;
		let de_params = &ctx.de_params(quote!(input: &mut $(ctx.input())));

		Ok(match ctx.core.variant.as_str() {
			"inline" => {
				let count = ctx.core.specialization("Count").context("array count type")?;
				let size_body = match fixed {
					Some(f) if f.bytes == 1 => quote!($(count_size(ctx, count)) + _0.len()),
					Some(f) => {
						quote!($(count_size(ctx, count)) + _0.len() * $(f.bytes.to_string()))
					}
					None => quote! {
						$(layout::assign(quote!(let mut n), count_size(ctx, count), 1, quote!(;)))
						for e in _0.iter() {
							n += $(ctx.core.names.sized(value, quote!(e)));
						}
						n
					},
				};
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$check_size
						$(write_count(ctx, count)?)
						$write_items
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(read_count(ctx, count))
						$read_items
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						$size_body
					}
				}
			}
			"sized" => {
				if count_const.is_none() {
					ensure!(
						!ctx.core.params.is_empty(),
						"array::sized needs a `count` argument"
					);
				}
				let size_body = match (fixed, count_const) {
					(Some(f), Some(n)) => quote!($(n.saturating_mul(f.bytes).to_string())),
					(Some(f), None) if f.bytes == 1 => quote!(_0.len()),
					(Some(f), None) => quote!(_0.len() * $(f.bytes.to_string())),
					(None, _) => quote! {
						let mut n = 0;
						for e in _0.iter() {
							n += $(ctx.core.names.sized(value, quote!(e)));
						}
						n
					},
				};
				let read_count = if count_const.is_some() {
					quote!()
				} else {
					arg_count()
				};
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$check_size
						$write_items
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$read_count
						$read_items
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						$size_body
					}
				}
			}
			v => bail!("unknown array overload: {v:?}"),
		})
	}
}

impl AstHir for Array {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"array does not accept a body, got {:?}",
			ctx.body
		);
		// Validate the overload's inputs; the array itself is opaque (no named
		// fields): its element/count bindings live in the specialization and the
		// wire-time `size` argument stays on the native instance.
		match ctx.variant.as_str() {
			// length prefix read inline, as the `Size` type
			"inline" => ensure!(
				ctx.types.contains_key(&Ident::new("Count")),
				"array::inline needs a `Count:` type binding"
			),
			// length supplied by the use-site (field reference or constant)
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

pub struct MapP;

pub const KEY: &str = "Key";

impl StructLowering for MapP {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let key = specialization_use(env.native, KEY)
			.ok_or_else(|| anyhow!("map key type"))?
			.target;
		let value = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("map value type"))?
			.target;
		if env.types.is_some() {
			specialization_use(env.native, "Count").ok_or_else(|| anyhow!("map count type"))?;
		}
		Ok(StructIr::alias(Type::map(
			Type::ref_indirect(key, Some(Ident::new(KEY))),
			Type::ref_indirect(value, Some(Ident::new(VALUE))),
		)))
	}
}

pds2_core::delegate_layout_ir!(MapP);
pds2_core::delegate_value_model_ir!(MapP);
pds2_core::delegate_lean_struct_ir!(MapP);
pds2_core::delegate_rust_struct_ir!(MapP);
pds2_core::delegate_ts_struct_ir!(MapP);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(MapP);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for MapP {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl MapP {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let key_use = ctx.core.specialization_use(KEY).context("map key type")?;
		let value_use = ctx.core.specialization_use(VALUE).context("map value type")?;
		let (key, value) = (key_use.target, value_use.target);
		let count = ctx.core.specialization("Count").context("map count type")?;
		let lt = &ctx.lt();
		let this = &ctx.this();
		let rt = CodecRuntime::new(ctx.core.elab);
		let expect = match rt.min_size("bytes", key) + rt.min_size("bytes", value) {
			0 => None,
			1 => Some(quote!(input.expect(count)?;)),
			n => Some(quote!(input.expect(count.saturating_mul($(n.to_string())))?;)),
		};
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(write_count(ctx, count)?)
				for (k, v) in _0.iter() {
					$(ctx.core.names.serialize(key))(k, output)?;
					$(ctx.core.names.serialize(value))(v, output)?;
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				$(read_count(ctx, count))
				$expect
				let mut out = $(rust::import("std::collections", "BTreeMap"))::new();
				for _ in 0..count {
					let k = $(ctx.deserialize_call(key_use))?;
					let v = $(ctx.deserialize_call(value_use))?;
					if out.insert(k, v).is_some() {
						return Err($(ctx.core.thrown("DuplicateMapKey")?) {}.into());
					}
				}
				Ok(out)
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(layout::assign(quote!(let mut n), count_size(ctx, count), 1, quote!(;)))
				for (k, v) in _0.iter() {
					n += $(ctx.core.names.sized(key, quote!(k)));
					n += $(ctx.core.names.sized(value, quote!(v)));
				}
				n
			}
		})
	}
}

impl AstHir for MapP {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"map does not accept a body, got {:?}",
			ctx.body
		);
		ensure!(
			ctx.types.contains_key(&Ident::new("Count")),
			"map needs a `Count:` type binding"
		);
		ensure!(
			ctx.types.contains_key(&Ident::new(KEY)),
			"map needs a `Key:` type binding"
		);
		Ok(vec![])
	}
}

#[cfg(not(prefer_ir))]
pub fn sized_count<'a>(types: &mir::TypeMap, ty: &'a mir::Type) -> Option<&'a Expr> {
	let mir::TypeKind::Native(n) = &types.0.get(&ty.target)?.kind else {
		return None;
	};
	match n
		.specializer
		.as_ref()
		.map(|(s, v)| (s.as_str(), v.as_str()))
	{
		Some(("buffer" | "array", "sized")) => {}
		_ => return None,
	}
	ty.args
		.iter()
		.find(|(n, _)| n.as_str() == "count")
		.map(|(_, e)| e)
}

#[cfg(not(prefer_ir))]
pub fn is_constant(e: &Expr) -> bool {
	let mut constant = true;
	e.walk(&mut |e| {
		if matches!(e, Expr::Field(_) | Expr::Var(..)) {
			constant = false;
		}
	});
	constant
}

fn check_count_rust(ctx: &RustCx) -> Result<rust::Tokens> {
	let mismatch = &ctx.core.thrown("LengthMismatch")?;
	let presult = ctx.core.names.result();
	let count = ctx
		.core
		.params
		.iter()
		.find(|(n, _)| n.as_str() == "count")
		.map_or_else(|| quote!(usize), |(_, id)| param_ty(ctx, *id));
	Ok(quote! {
		pub fn check_count$(ctx.lt())(_0: &$(ctx.this()), count: &$count) -> $presult<()> {
			if usize::try_from(*count).ok() != Some(_0.len()) {
				return Err($mismatch {}.into());
			}
			Ok(())
		}
	})
}

fn buffer_check(
	_types: &mir::TypeMap,
	_reg: &Registry,
	_id: TypeId,
	native: &mir::NativeType,
) -> Option<EncodeCheck> {
	(reflect::native_variant(native) == "sized").then(|| EncodeCheck::CheckCount {
		arg: Ident::new("count"),
	})
}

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
		Ok(StructIr::alias(Type::bytes()))
	}
}

pds2_core::delegate_layout_ir!(Buffer, check: buffer_check);
pds2_core::delegate_lean_struct_ir!(Buffer);
pds2_core::delegate_rust_struct_ir!(Buffer, extra: buffer_rust_extra);
pds2_core::delegate_ts_struct_ir!(Buffer, extra: buffer_ts_extra);

impl ValueModel for Buffer {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		pds2_core::struct_ir::value::construct_with(self, cx, id, native, value)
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Buffer, RustDefault, RustShared);

#[cfg(prefer_ir)]
impl<C: RustWireCodec<RustView>> FunctionCodegen<Rust, C, RustView> for Buffer {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, RustView>())
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Buffer {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Buffer {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let lt = &ctx.lt();
		let this = &ctx.this();
		let _ = ctx.core.helper("Byte", pds2_core::specializer::Scalar::U8)?;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let check_size = check_size(ctx)?;
		let de_params = &ctx.de_params(quote!(input: &mut $(ctx.input())));
		let read_bytes = if ctx.view {
			quote!(Ok(input.u8_slice(count)?))
		} else {
			quote!(Ok(input.u8_slice(count)?.to_vec()))
		};
		let write_bytes = quote! {
			$check_size
			output.write(_0);
		};
		Ok(match ctx.core.variant.as_str() {
			"inline" => {
				let count = ctx.core.specialization("Count").context("buffer count type")?;
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$(write_count(ctx, count)?)
						$write_bytes
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(read_count(ctx, count))
						$read_bytes
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						$(count_size(ctx, count)) + _0.len()
					}
				}
			}
			"sized" => {
				quote! {
					pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$write_bytes
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(arg_count())
						$read_bytes
					}

					pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
						_0.len()
					}
				}
			}
			v => bail!("unknown buffer overload: {v:?}"),
		})
	}
}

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

pub struct OptionP;

impl StructLowering for OptionP {
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let value = specialization_use(env.native, VALUE)
			.ok_or_else(|| anyhow!("option value type"))?
			.target;
		env.check_helper("Present", Scalar::Bool)?;
		Ok(StructIr::alias(Type::option(Type::ref_boxable(
			value,
			Ident::new(VALUE),
			BoxCost::Low,
		))))
	}
}

pds2_core::delegate_layout_ir!(OptionP);
pds2_core::delegate_value_model_ir!(OptionP);
pds2_core::delegate_lean_struct_ir!(OptionP);
pds2_core::delegate_rust_struct_ir!(OptionP);
pds2_core::delegate_ts_struct_ir!(OptionP);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(OptionP);

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for OptionP {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

#[cfg(not(prefer_ir))]
impl OptionP {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("option value type")?;
		let value = value_use.target;
		let value_slot = Ident::new(VALUE);
		let read_value = ctx.core.slot_new(&value_slot, quote!($(ctx.deserialize_call(value_use))?));
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let lt = &ctx.lt();
		let this = &ctx.this();
		if ctx.core.variant.as_str() == "external" {
			let present = &ctx.core.arg("present");
			return Ok(quote! {
				pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					if let Some(v) = _0 {
						$(ctx.core.names.serialize(value))(v, output)?;
					}
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
					Ok(if *args.$present {
						Some($read_value)
					} else {
						None
					})
				}

				pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					match _0 {
						Some(v) => $(ctx.core.names.sized(value, quote!(v))),
						None => 0,
					}
				}
			});
		}
		let boolean = ctx.core.helper("Present", pds2_core::specializer::Scalar::Bool)?;
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(ctx.core.names.serialize(boolean))(&_0.is_some(), output)?;
				if let Some(v) = _0 {
					$(ctx.core.names.serialize(value))(v, output)?;
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				Ok(if $(ctx.core.names.deserialize(boolean))(input)? {
					Some($read_value)
				} else {
					None
				})
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				let mut n = $(ctx.core.names.sized(boolean, quote!(&_0.is_some())));
				if let Some(v) = _0 {
					n += $(ctx.core.names.sized(value, quote!(v)));
				}
				n
			}
		})
	}
}

impl Upgrade for OptionP {
	fn name(&self) -> String {
		"option".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::option".to_owned()),
			default: NativeSigVariant {
				value_generic: true,
				..Default::default()
			},
			..Default::default()
		}
	}
}

pub struct PString;

impl StructLowering for PString {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if env.types.is_some() {
			specialization_use(env.native, "Count")
				.ok_or_else(|| anyhow!("pstring count type"))?;
			env.check_helper("Byte", Scalar::U8)?;
		}
		Ok(StructIr::alias(Type::string()))
	}
}

pds2_core::delegate_layout_ir!(PString);
pds2_core::delegate_value_model_ir!(PString);
pds2_core::delegate_lean_struct_ir!(PString);
pds2_core::delegate_rust_struct_ir!(PString);
pds2_core::delegate_ts_struct_ir!(PString);
#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(PString, RustDefault, RustShared);

#[cfg(prefer_ir)]
impl<C: RustWireCodec<RustView>> FunctionCodegen<Rust, C, RustView> for PString {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, RustView>())
	}
}

#[cfg(not(prefer_ir))]
impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for PString {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl PString {
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let count = ctx.core.specialization("Count").context("pstring count type")?;
		let _ = ctx.core.helper("Byte", pds2_core::specializer::Scalar::U8)?;
		let (pinput, poutput, presult) = ctx.io();
		let (pinput, poutput, presult) = (&pinput, &poutput, &presult);
		if ctx.view {
			let utf8 = layout::chain(
				quote!(std::str::from_utf8(input.u8_slice(count)?)),
				vec![quote!(.map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "InvalidUtf8")) {}).into()))],
				quote!(),
			);
			return Ok(quote! {
				pub fn $(ctx.func("serialize"))<'i>$(ctx.ser_generics())(_0: &Ty<'i>, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(write_count(ctx, count)?)
					output.write(_0.as_bytes());
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))<'i>$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty<'i>>$(ctx.de_where()) {
					$(read_count(ctx, count))
					$utf8
				}

				pub fn $(ctx.func("size_of"))<'i>(_0: &Ty<'i>) -> usize {
					$(count_size(ctx, count)) + _0.len()
				}
			});
		}
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(write_count(ctx, count)?)
				output.write(_0.as_bytes());
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $pinput))) -> $presult<Ty>$(ctx.de_where()) {
				$(read_count(ctx, count))
				String::from_utf8(input.u8_slice(count)?.to_vec()).map_err(|_| $(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "InvalidUtf8")) {}).into())
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$(count_size(ctx, count)) + _0.len()
			}
		})
	}
}

impl Upgrade for PString {
	fn name(&self) -> String {
		"pstring".to_owned()
	}
	fn sig(&self) -> NativeSig {
		NativeSig {
			specializer: Some("protodef::pstring".to_owned()),
			default: NativeSigVariant {
				generics: BTreeSet::from_iter(["Count".to_owned()]),
				..Default::default()
			},
			..Default::default()
		}
	}
}

impl ValueModel for Bitflags {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::List(items) = value else {
			bail!(
				"{} is written as a list of set flags `[flag, ...]`",
				cx.name(id)
			);
		};
		let mut set = BTreeSet::new();
		for item in items {
			let Expr::Const(Value::UnionDescriminator(flag)) = item else {
				bail!("{} is not a flag name", describe(item));
			};
			ensure!(
				native.fields.iter().any(|(n, _)| n == flag),
				"{} has no flag {flag:?}",
				cx.name(id)
			);
			ensure!(set.insert(flag.clone()), "flag {flag:?} is set twice");
		}
		let fields = native
			.fields
			.iter()
			.map(|(n, ty)| {
				let on = cx.build(ty.target, &Expr::Const(Value::Bool(set.contains(n))))?;
				Ok((n.clone(), on))
			})
			.collect::<Result<_>>()?;
		Ok(Construction::Record(fields))
	}
	fn literal(
		&self,
		_cx: &Elaborator,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Expr> {
		Ok(Expr::List(
			record_of(c)?
				.iter()
				.filter(|(_, on)| int_of(on) == Some(1))
				.map(|(n, _)| Expr::Const(Value::UnionDescriminator(n.clone())))
				.collect(),
		))
	}
}

fn lower_count_arg(cx: &LoweringCx, scope: &MirScope) -> Result<IrExpr> {
	if let Some((_, e)) = cx
		.native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "count")
	{
		return Ok(IrExpr::AsInt(Box::new(cx.lower_mir(e, scope)?)));
	}
	if cx.types[cx.id]
		.params
		.iter()
		.any(|(n, _)| n.as_str() == "count")
	{
		return Ok(IrExpr::AsInt(Box::new(IrExpr::Param(Ident::new("count")))));
	}
	bail!("{} has no count argument", cx.name(cx.id))
}

fn counted_min_size_ir(cx: &SizeCx, native: &mir::NativeType) -> usize {
	match native.specializer.as_ref().map(|(_, v)| v.as_str()) {
		Some("sized") => 0,
		_ => specialization_use(native, "Count").map_or(0, |c| cx.min_size(c.target)),
	}
}

impl CodecLowering for OptionP {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		if pds2_core::specializer::reflect::native_variant(native) == "external" {
			return 0;
		}
		specialization_use(native, "Present").map_or(0, |p| cx.min_size(p.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let external = cx.variant() == "external";

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut some_blk = enc.sub();
		let inner_v = cx.fresh_var();
		if !external {
			let present_ty = cx.specialization_use("Present")?.target;
			cx.encode_type(
				&mut some_blk,
				present_ty,
				IrExpr::BoolVal {
					ty: present_ty,
					val: Box::new(bool_(true)),
				},
			)?;
		}
		cx.encode_use(&mut some_blk, value, IrExpr::Var(inner_v), &enc_scope)?;
		let mut none_blk = enc.sub();
		if !external {
			let present_ty = cx.specialization_use("Present")?.target;
			cx.encode_type(
				&mut none_blk,
				present_ty,
				IrExpr::BoolVal {
					ty: present_ty,
					val: Box::new(bool_(false)),
				},
			)?;
		}
		enc.do_(Op::Match {
			scrutinee: IrExpr::SelfVal,
			arms: vec![
				(
					IrPattern::Wrap(Box::new(IrPattern::Bind(inner_v, IrType::Pds(value.target)))),
					some_blk.finish_unit(),
				),
				(IrPattern::Wildcard, none_blk.finish_unit()),
			],
		});

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let present = if external {
			let e = if let Some((_, expr)) = cx
				.native
				.ref_args
				.iter()
				.find(|(n, _)| n.as_str() == "present")
			{
				cx.lower_mir(expr, &dec_scope)?
			} else if cx.types[cx.id]
				.params
				.iter()
				.any(|(n, _)| n.as_str() == "present")
			{
				IrExpr::Param(Ident::new("present"))
			} else {
				bail!("{} has no present argument", cx.name(cx.id));
			};
			dec.let_val("present", IrType::Bool, IrExpr::AsBool(Box::new(e)))
		} else {
			let present_ty = cx.specialization_use("Present")?.target;
			let raw = cx.decode_type(&mut dec, "present_raw", present_ty)?;
			dec.let_val("present", IrType::Bool, IrExpr::AsBool(Box::new(raw)))
		};
		let mut then_blk = dec.sub();
		let inner = cx.decode_use(&mut then_blk, "inner", value, &dec_scope)?;
		let some_val = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(inner)),
		};
		let none_val = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Variant(Ident::new("none"), vec![]),
		};
		let ret = dec.let_(
			"opt",
			IrType::Pds(cx.id),
			Op::If {
				cond: present,
				then_blk: then_blk.finish(some_val),
				else_blk: pds2_core::codec::Block::ret(none_val),
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Array {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		if let Some(n) = const_count(native) {
			return specialization_use(native, VALUE)
				.map_or(0, |v| n.saturating_mul(cx.min_size(v.target)));
		}
		counted_min_size_ir(cx, native)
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

impl CodecLowering for MapP {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let count = cx.specialization_use("Count")?;
		let key = cx.specialization_use(KEY)?;
		let value = cx.specialization_use(VALUE)?;
		let dup_err = cx.thrown_id("DuplicateMapKey")?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let pairs = enc.let_val(
			"pairs",
			IrType::List(Box::new(IrType::Pds(TypeId::default()))),
			IrExpr::AsList(Box::new(IrExpr::SelfVal)),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(pairs.clone())));
		cx.encode_use(
			&mut enc,
			count,
			IrExpr::Number {
				ty: count.target,
				val: Box::new(len),
			},
			&enc_scope,
		)?;
		let seen = enc.let_mut(
			"seen",
			IrType::List(Box::new(IrType::Bytes)),
			IrExpr::Const(IrConst::EmptyList(IrType::Bytes)),
		);
		let pair_ty = IrType::Tuple(vec![IrType::Pds(key.target), IrType::Pds(value.target)]);
		enc.for_each(
			pairs,
			"pair",
			pair_ty.clone(),
			|b, pair, _| {
				let k = IrExpr::TupleGet {
					tuple: Box::new(pair.clone()),
					index: 0,
				};
				let v = IrExpr::TupleGet {
					tuple: Box::new(pair),
					index: 1,
				};
				let mut kb_blk = b.sub();
				cx.encode_use(&mut kb_blk, key, k, &enc_scope)?;
				let kb = b.let_(
					"kb",
					IrType::Bytes,
					Op::CaptureEncode {
						wire: pds2_core::specializer::Wire::Bytes,
						body: kb_blk.finish_unit(),
					},
				);
				b.guard(
					not(IrExpr::ListContains {
						list: Box::new(IrExpr::Var(seen)),
						item: Box::new(kb.clone()),
					}),
					CodecError::Thrown {
						ty: dup_err,
						value: None,
						context: Some("duplicate map key".into()),
					},
				);
				b.assign(
					seen,
					IrExpr::ListPush {
						list: Box::new(IrExpr::Var(seen)),
						item: Box::new(kb.clone()),
					},
				);
				b.do_(Op::WriteBytes(kb));
				cx.encode_use(b, value, v, &enc_scope)?;
				Ok(())
			},
		)?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n_raw = cx.decode_use(&mut dec, "count", count, &dec_scope)?;
		let n = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(n_raw)));
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "count is negative"),
		);
		let keys = dec.let_mut(
			"keys",
			IrType::List(Box::new(IrType::Pds(key.target))),
			IrExpr::Const(IrConst::EmptyList(IrType::Pds(key.target))),
		);
		let entries = dec.let_mut(
			"entries",
			IrType::List(Box::new(pair_ty.clone())),
			IrExpr::Const(IrConst::EmptyList(pair_ty)),
		);
		dec.repeat(n, |b, _| {
			let k = cx.decode_use(b, "k", key, &dec_scope)?;
			b.guard(
				not(IrExpr::ListContains {
					list: Box::new(IrExpr::Var(keys)),
					item: Box::new(k.clone()),
				}),
				CodecError::thrown_unit(dup_err),
			);
			b.assign(
				keys,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(keys)),
					item: Box::new(k.clone()),
				},
			);
			let v = cx.decode_use(b, "v", value, &dec_scope)?;
			let entry = IrExpr::Tuple(vec![k, v]);
			b.assign(
				entries,
				IrExpr::ListPush {
					list: Box::new(IrExpr::Var(entries)),
					item: Box::new(entry),
				},
			);
			Ok(())
		})?;
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::ListExpr(Box::new(IrExpr::Var(entries))),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Bitfield {
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		bitfield_entries(&native.body)
			.map_or(0, |e| (e.iter().map(|e| e.size).sum::<u32>() / 8) as usize)
	}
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
				wire: pds2_core::specializer::Wire::Bits,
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
				wire: pds2_core::specializer::Wire::Bits,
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

impl CodecLowering for Bitflags {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let flags = &cx.native.fields;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let acc_range = pds2_core::codec::value_range(cx.types, cx.reg, value.target)
			.unwrap_or(pds2_core::codec::IntRange::U64);
		let acc = enc.let_mut("acc", IrType::int(acc_range), int(0));
		for (i, (n, _)) in flags.iter().enumerate() {
			let on = IrExpr::AsBool(Box::new(IrExpr::RecordField {
				base: Box::new(IrExpr::SelfVal),
				field: n.clone(),
			}));
			enc.if_then(on, |b| {
				b.assign(acc, int_bin(IntBinOp::BitOr, IrExpr::Var(acc), int(1i128 << i)));
				Ok(())
			})?;
		}
		cx.encode_use(
			&mut enc,
			value,
			IrExpr::Number {
				ty: value.target,
				val: Box::new(IrExpr::Var(acc)),
			},
			&enc_scope,
		)?;

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let raw = cx.decode_use(&mut dec, "raw", value, &dec_scope)?;
		let n = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(raw)));
		dec.guard(
			int_cmp(
				CmpOp::Eq,
				int_bin(IntBinOp::Shr, n.clone(), int(flags.len() as i128)),
				int(0),
			),
			CodecError::runtime_ctx(
				"IntegerOverflow",
				format!("bitflags set bits beyond its {} flags", flags.len()),
			),
		);
		let fields = flags
			.iter()
			.enumerate()
			.map(|(i, (name, ty))| {
				let bit = int_cmp(
					CmpOp::Eq,
					int_bin(
						IntBinOp::BitAnd,
						int_bin(IntBinOp::Shr, n.clone(), int(i as i128)),
						int(1),
					),
					int(1),
				);
				(
					name.clone(),
					IrExpr::BoolVal {
						ty: ty.target,
						val: Box::new(bit),
					},
				)
			})
			.collect();
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(fields),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

impl CodecLowering for Buffer {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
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

impl CodecLowering for PString {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size_ir(cx, native)
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let count = cx.specialization_use("Count")?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let bytes = enc.let_val(
			"bytes",
			IrType::Bytes,
			IrExpr::Utf8Encode(Box::new(IrExpr::AsString(Box::new(IrExpr::SelfVal)))),
		);
		let len = enc.let_val("len", IrType::INT, IrExpr::Len(Box::new(bytes.clone())));
		cx.encode_use(
			&mut enc,
			count,
			IrExpr::Number {
				ty: count.target,
				val: Box::new(len),
			},
			&enc_scope,
		)?;
		enc.do_(Op::WriteBytes(bytes));

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let n_raw = cx.decode_use(&mut dec, "length", count, &dec_scope)?;
		let n = dec.let_val("n", IrType::INT, IrExpr::AsInt(Box::new(n_raw)));
		dec.guard(
			int_cmp(CmpOp::Ge, n.clone(), int(0)),
			CodecError::runtime_ctx("InvalidLength", "length is negative"),
		);
		let data = dec.let_("data", IrType::Bytes, Op::ReadBytes(n));
		let s = dec.let_("s", IrType::String, Op::Utf8Decode(data));
		let ret = IrExpr::StringVal {
			ty: cx.id,
			val: Box::new(s),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
