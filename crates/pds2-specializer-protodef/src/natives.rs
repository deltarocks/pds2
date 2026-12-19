use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use pds2_core::ast::{self, Ident, Statement};
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Args, Target, Val, const_eq, int_of};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::reflect::{
	self, bytes_of, count_arg, list_of, record_fields, record_of, use_of, variant_name,
};
use pds2_core::specializer::{
	CodecCx, AstHir, BoxCost, Embed, FunctionCodegen, LowerCx, Members, Names, StructCodegen, NativeLayout,
	Projection, Scalar, SlotVisitor, VALUE, ViewPolicy, byte_scalar, construct_vec,
	into_view_vec, list_items, list_value, param_ty, specialization_use, vec_of_value,
	view_vec, visit_fields, visit_specialization, RustRepr, RustCx, RustCodecCx, RustWireCodec,
};
use pds2_specializer_bytes::reflect::{
	decode_bytes, decode_count, decode_items, encode_bytes, encode_items,
};
use pds2_specializer_bytes::{Encoder, Encoding, Endian, Input, fixed_numeric};

fn field_members(native: &mir::NativeType) -> Members {
	Members {
		fields: native.fields.iter().map(|(n, _)| n.clone()).collect(),
		..Default::default()
	}
}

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

impl NativeLayout for Bitfield {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_fields(native, Embed::Fixed, v);
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		field_members(native)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Bitfield {
	fn nominal(&self) -> bool {
		true
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		reflect::construct_struct(cx, id, c)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bitfield {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Bitfield {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let entries = bitfield_entries(&ctx.core.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		ensure!(
			total.is_multiple_of(8),
			"bitfield does not pack into whole bytes: {total} bits"
		);
		ctx.core.helper("U8", pds2_core::specializer::Scalar::U8)?;
		let fname = |e: &BitfieldEntry| ctx.core.field(e.name.as_str());
		Ok(quote! {
			$((ctx.code.args_struct)())

			$(ctx.derive())
			pub struct $(ctx.nominal()) $(layout::block(
				entries
					.iter()
					.zip(ctx.core.native.fields.iter())
					.map(|(e, (_, ty))| quote!(pub $(fname(e)): $(ctx.core.names.ty(ty.target)),))
					.collect(),
			))
		})
	}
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

impl NativeLayout for Bitflags {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_fields(native, Embed::Fixed, v);
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		field_members(native)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Bitflags {
	fn nominal(&self) -> bool {
		true
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		reflect::construct_struct(cx, id, c)
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bitflags {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Bitflags {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		ctx.core.specialization("Value")?;
		// flag bit i = 1 << i, in declaration order
		let bit = |i: usize| format!("{:#x}", 1u64 << i);
		Ok(quote! {
			$((ctx.code.args_struct)())

			$(ctx.derive())
			pub struct $(ctx.nominal()) $(layout::block(
				ctx.core.native
					.fields
					.iter()
					.map(|(name, ty)| quote!(pub $(ctx.core.field(name.as_str())): $(ctx.core.names.ty(ty.target)),))
					.collect(),
			))

			fn pack(_0: &Ty) -> u64 {
				let mut acc: u64 = 0;
				$(for (i, (name, _)) in ctx.core.native.fields.iter().enumerate() join($['\r']) =>
					if _0.$(ctx.core.field(name.as_str())) {
						acc |= $(bit(i));
					}
				)
				acc
			}
		})
	}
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

impl NativeLayout for Array {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		let embed = match const_count(native) {
			Some(n) if (1..=MAX_STACK_ARRAY).contains(&n) => Embed::Fixed,
			_ => Embed::Indirect,
		};
		visit_specialization(native, VALUE, embed, v);
	}
}

impl ValueModel for Array {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &mir::Expr,
	) -> Result<mir::Construction> {
		let c = list_value(cx, id, native, value)?;
		if let Some(n) = const_count(native) {
			let len = list_of(&c)?.len();
			ensure!(
				len == n,
				"{} needs {n} items, got {len}",
				cx.name(id)
			);
		}
		Ok(c)
	}
	fn virtual_field(&self, cx: &Elaborator, v: &Val, name: &Ident) -> Result<Expr> {
		let (_, ty) = v
			.native
			.virtual_fields
			.iter()
			.find(|(n, _)| n == name)
			.ok_or_else(|| anyhow!("{} has no virtual field {name:?}", cx.name(v.id)))?;
		ensure!(
			name.as_str() == "size",
			"unknown array virtual field {name:?}"
		);
		cx.number(ty.target, list_of(v.c)?.len() as i128)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Array {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		let value = specialization_use(native, VALUE)?.target;
		let elem = names.ty(value);
		Some(match const_count(native) {
			Some(n) if n > MAX_STACK_ARRAY => quote!(Box<[$elem; $(n.to_string())]>),
			Some(n) => quote!([$elem; $(n.to_string())]),
			None => quote!(Vec<$elem>),
		})
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		match const_count(native) {
			Some(n) => {
				let arr = layout::array("[", list_items(cx, c)?);
				if n > MAX_STACK_ARRAY {
					Ok(quote!(Box::new($arr)))
				} else {
					Ok(arr)
				}
			}
			None => construct_vec(cx, c),
		}
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn view_borrows(&self, types: &mir::TypeMap, native: &mir::NativeType) -> bool {
		specialization_use(native, VALUE).is_some_and(|v| byte_scalar(types, v.target).is_some())
	}
	fn view_take(&self, native: &mir::NativeType) -> bool {
		const_count(native).is_none()
	}
	fn view_heap(&self, native: &mir::NativeType) -> bool {
		const_count(native).is_none()
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		let value = ctx.core.specialization("Value").context("array element type")?;
		let n = const_count(ctx.core.native);
		Ok(Some(match (byte_scalar(ctx.core.types, value), n) {
			(Some(_), Some(n)) if n > MAX_STACK_ARRAY => ctx.into_view_fn(quote!(_0.as_ref())),
			(Some(_), Some(_)) => ctx.into_view_fn(quote!(&*_0)),
			(Some(_), None) => ctx.into_view_fn(quote!(_0.as_slice())),
			(None, Some(0)) => ctx.into_view_fn(quote!([])),
			(None, Some(n)) if n > MAX_STACK_ARRAY => ctx.into_view_fn(quote! {
				let mut out = Vec::with_capacity($(n.to_string()));
				for e in _0.iter_mut() {
					out.push($(ctx.core.names.into_view_fn(value))(e));
				}
				out.into_boxed_slice().try_into().ok().expect("exact length")
			}),
			(None, Some(_)) => ctx.into_view_fn(quote! {
				_0.each_mut().map(|e| $(ctx.core.names.into_view_fn(value))(e))
			}),
			(None, None) => into_view_vec(ctx, value),
		}))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Array {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Array {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("array element type")?;
		let value = value_use.target;
		let count_const = const_count(ctx.core.native);
		let bytes = byte_scalar(ctx.core.types, value).filter(|_| ctx.view);
		let ty = match (bytes, count_const) {
			(Some(b), Some(n)) => quote!(&'i [$b; $(n.to_string())]),
			(Some(b), None) => quote!(&'i [$b]),
			(None, Some(n)) if n > MAX_STACK_ARRAY => {
				quote!(Box<[$(ctx.core.names.ty(value)); $(n.to_string())]>)
			}
			(None, Some(n)) => quote!([$(ctx.core.names.ty(value)); $(n.to_string())]),
			(None, None) => vec_of_value(ctx.core.native, ctx.core.names).context("array type")?,
		};
		let lt = &ctx.lt();
		let this = &ctx.this();
		let adapter = match (bytes, count_const) {
			(Some(_), Some(n)) if n > MAX_STACK_ARRAY => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0.as_ref()
				}
			},
			(Some(_), Some(_)) => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0
				}
			},
			(Some(_), None) => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0.as_slice()
				}
			},
			(None, Some(0)) => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					[]
				}
			},
			(None, Some(n)) if n > MAX_STACK_ARRAY => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					let mut out = Vec::with_capacity($(n.to_string()));
					for e in _0.iter() {
						out.push($(ctx.core.names.view_fn(value))(e));
					}
					out.into_boxed_slice().try_into().ok().expect("exact length")
				}
			},
			(None, Some(_)) => quote! {
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					::core::array::from_fn(|i| $(ctx.core.names.view_fn(value))(&_0[i]))
				}
			},
			(None, None) => view_vec(ctx, value),
		};
		let virt = ctx.core.virtual_field("size");

		let check_count = match ctx.core.variant.as_str() {
			"inline" => {
				ctx.core.specialization("Count").context("array count type")?;
				quote!()
			}
			"sized" => {
				if count_const.is_none() {
					ensure!(
						!ctx.core.params.is_empty(),
						"array::sized needs a `count` argument"
					);
				}
				if count_const.is_some() {
					quote!()
				} else {
					check_count_rust(ctx)?
				}
			}
			v => bail!("unknown array overload: {v:?}"),
		};

		// the runtime length, referencable as `@size` (e.g. by a virtual length field)
		let virtual_size = match virt {
			Some(virt) => quote! {
				pub fn virtual_size$lt(_0: &$this) -> $(ctx.core.names.ty(virt)) {
					_0.len().try_into().unwrap_or_default()
				}
			},
			None => rust::Tokens::new(),
		};

		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type $this = $ty;

			$check_count

			$virtual_size

			$(if ctx.converts => $adapter)
		})
	}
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
			false => <Encoding>::new(ctx.core.elab).min_size(value),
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

pub fn map_pairs(c: &Construction) -> Result<Vec<(&Expr, &Expr)>> {
	list_of(c)?
		.iter()
		.map(|e| match e {
			Expr::List(pair) if pair.len() == 2 => Ok((&pair[0], &pair[1])),
			e => bail!("map entry is a key-value pair, got {e:?}"),
		})
		.collect()
}

impl NativeLayout for MapP {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, KEY, Embed::Indirect, v);
		visit_specialization(native, VALUE, Embed::Indirect, v);
	}
}

impl ValueModel for MapP {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &mir::Expr,
	) -> Result<mir::Construction> {
		let mir::Expr::List(entries) = value else {
			bail!(
				"{} is written as a list `[(key: ..., value: ...), ...]`",
				cx.name(id)
			);
		};
		let key = use_of(native, KEY)?.target;
		let value = use_of(native, VALUE)?.target;
		let entries = entries
			.iter()
			.enumerate()
			.map(|(i, e)| {
				let mir::Expr::Record(fields) = e else {
					bail!("entry {i} is written as `(key: ..., value: ...)`");
				};
				let field = |name: &str| {
					fields
						.iter()
						.find(|(n, _)| n.as_str() == name)
						.map(|(_, e)| e.clone())
						.ok_or_else(|| anyhow!("entry {i} needs {name:?}"))
				};
				ensure!(fields.len() == 2, "entry {i} has only `key` and `value`");
				Ok(mir::Expr::List(vec![
					cx.coerce(field("key")?, key)
						.with_context(|| format!("entry {i} key"))?,
					cx.coerce(field("value")?, value)
						.with_context(|| format!("entry {i} value"))?,
				]))
			})
			.collect::<Result<_>>()?;
		Ok(mir::Construction::List(entries))
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for MapP {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		let key = specialization_use(native, KEY)?.target;
		let value = specialization_use(native, VALUE)?.target;
		Some(
			quote!($(rust::import("std::collections", "BTreeMap"))<$(names.ty(key)), $(names.ty(value))>),
		)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		let pairs = map_pairs(c)?
			.into_iter()
			.map(|(k, v)| {
				Ok(layout::delimited(
					"(",
					vec![(cx.lower)(k)?, (cx.lower)(v)?],
					")",
					60,
				))
			})
			.collect::<Result<Vec<_>>>()?;
		Ok(layout::call(
			quote!($(rust::import("std::collections", "BTreeMap"))::from),
			vec![layout::array("[", pairs)],
		))
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_heap(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for MapP {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl MapP {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		ctx.core.specialization_use(KEY).context("map key type")?;
		ctx.core.specialization_use(VALUE).context("map value type")?;
		ctx.core.specialization("Count").context("map count type")?;
		let ty = StructCodegen::<Rust, pds2_core::specializer::RustDefault>::inline_ty(self, ctx.core.id, ctx.core.native, ctx.core.names)
			.context("map type")?;
		let this = &ctx.this();
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type $this = $ty;
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let key_use = ctx.core.specialization_use(KEY).context("map key type")?;
		let value_use = ctx.core.specialization_use(VALUE).context("map value type")?;
		let (key, value) = (key_use.target, value_use.target);
		let count = ctx.core.specialization("Count").context("map count type")?;
		let lt = &ctx.lt();
		let this = &ctx.this();
		let enc = <Encoding>::new(ctx.core.elab);
		let expect = match enc.min_size(key) + enc.min_size(value) {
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

impl Encoder for MapP {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size(cx, native)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let pairs = map_pairs(v.c)?;
		let count = use_of(v.native, "Count")?;
		let n = cx.number(count.target, pairs.len() as i128)?;
		let scope = v.scope();
		cx.encode_use(count, &n, &scope, out).context("count")?;
		let (key, value) = (use_of(v.native, KEY)?, use_of(v.native, VALUE)?);
		let mut seen = Vec::new();
		for (i, (k, e)) in pairs.into_iter().enumerate() {
			let mut kb = Vec::new();
			cx.encode_use(key, k, &scope, &mut kb)
				.with_context(|| format!("entry {i} key"))?;
			ensure!(!seen.contains(&kb), "entry {i} repeats key {}", describe(k));
			out.extend_from_slice(&kb);
			seen.push(kb);
			cx.encode_use(value, e, &scope, out)
				.with_context(|| format!("entry {i} value"))?;
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let scope = t.scope();
		let n = cx
			.decode_use(use_of(t.native, "Count")?, &scope, input)
			.context("count")?;
		let n = cx.count(&n).context("count")?;
		let (key, value) = (use_of(t.native, KEY)?, use_of(t.native, VALUE)?);
		let mut keys: Vec<Expr> = Vec::new();
		let entries = (0..n)
			.map(|i| {
				let k = cx
					.decode_use(key, &scope, input)
					.with_context(|| format!("entry {i} key"))?;
				if keys.iter().any(|seen| const_eq(seen, &k)) {
					return Err(cx
						.elab
						.throw(t.native, "DuplicateMapKey", vec![])
						.context(format!("entry {i} repeats key {}", describe(&k))));
				}
				keys.push(k.clone());
				let v = cx
					.decode_use(value, &scope, input)
					.with_context(|| format!("entry {i} value"))?;
				Ok(Expr::List(vec![k, v]))
			})
			.collect::<Result<_>>()?;
		Ok(Construction::List(entries))
	}
}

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

pub struct Buffer;

impl NativeLayout for Buffer {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Buffer {
	fn construct(
		&self,
		_cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		reflect::construct_bytes_rust(c)
	}
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		Some(quote!(Vec<u8>))
	}
	fn view_borrows(&self, _types: &mir::TypeMap, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_heap(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		Ok(Some(ctx.into_view_fn(quote!(_0.as_slice()))))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Buffer {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Buffer {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let ty = if ctx.view {
			quote!(&'i [u8])
		} else {
			StructCodegen::<Rust, pds2_core::specializer::RustDefault>::inline_ty(self, ctx.core.id, ctx.core.native, ctx.core.names)
				.context("buffer type")?
		};
		let this = &ctx.this();
		let _ = ctx.core.helper("Byte", pds2_core::specializer::Scalar::U8)?;
		let check_count = match ctx.core.variant.as_str() {
			"inline" => {
				ctx.core.specialization("Count").context("buffer count type")?;
				quote!()
			}
			"sized" => check_count_rust(ctx)?,
			v => bail!("unknown buffer overload: {v:?}"),
		};
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type $this = $ty;

			$check_count

			$(virtual_size(ctx))

			$(if ctx.converts =>
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0.as_slice()
				}
			)
		})
	}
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

impl NativeLayout for OptionP {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Boxable(BoxCost::Low), v);
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for OptionP {
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		let value = specialization_use(native, VALUE)?.target;
		Some(quote!(Option<$(names.slot_ty(id, &Ident::new(VALUE), value))>))
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		let value = ctx.core.specialization("Value").context("option value type")?;
		let inner = ctx.core.slot_new(
			&Ident::new(VALUE),
			quote!($(ctx.core.names.into_view_fn(value))(v)),
		);
		Ok(Some(ctx.into_view_fn(quote!(_0.as_mut().map(|v| $inner)))))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		let mir::Construction::Wrap(inner) = c else {
			return Ok(quote!(None));
		};
		let value = cx
			.names
			.slot_new(id, &Ident::new(VALUE), (cx.lower)(inner)?);
		Ok(quote!(Some($value)))
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for OptionP {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl OptionP {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("option value type")?;
		let value = value_use.target;
		let value_slot = Ident::new(VALUE);
		let ty = quote!(Option<$(ctx.core.slot_ty(&value_slot, value))>);
		ctx.core.helper("Present", pds2_core::specializer::Scalar::Bool)?;
		let this = &ctx.this();
		let view_value = ctx.core.slot_new(&value_slot, quote!($(ctx.core.names.view_fn(value))(v)));
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type $this = $ty;

			$(if ctx.converts =>
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0.as_ref().map(|v| $view_value)
				}
			)
		})
	}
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

impl ValueModel for OptionP {
	fn construct(
		&self,
		cx: &Elaborator,
		_id: TypeId,
		native: &mir::NativeType,
		value: &mir::Expr,
	) -> Result<mir::Construction> {
		if matches!(value, mir::Expr::Const(mir::Value::UnionDescriminator(n)) if n.as_str() == "none")
		{
			return Ok(mir::Construction::Variant(Ident::new("none"), vec![]));
		}
		let inner = specialization_use(native, VALUE)
			.ok_or_else(|| anyhow!("option without a value type"))?
			.target;
		Ok(mir::Construction::Wrap(Box::new(
			cx.coerce(value.clone(), inner)?,
		)))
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

impl NativeLayout for PString {
	fn visit(&self, _native: &mir::NativeType, _v: &mut dyn SlotVisitor) {}
}

impl<R: RustRepr> StructCodegen<Rust, R> for PString {
	fn construct(
		&self,
		_cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		Ok(quote!(String::from($(quoted(reflect::string_of(c)?)))))
	}
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		Some(quote!(String))
	}
	fn view_borrows(&self, _types: &mir::TypeMap, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_heap(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		Ok(Some(ctx.into_view_fn(quote!(_0.as_str()))))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for PString {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl PString {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		ctx.core.specialization("Count").context("pstring count type")?;
		let ty = StructCodegen::<Rust, pds2_core::specializer::RustDefault>::inline_ty(self, ctx.core.id, ctx.core.native, ctx.core.names)
			.context("pstring type")?;
		let _ = ctx.core.helper("Byte", pds2_core::specializer::Scalar::U8)?;
		if ctx.view {
			return Ok(quote! {
				$((ctx.code.args_struct)())

				pub type Ty<'i> = &'i str;

				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					_0.as_str()
				}
			});
		}
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type Ty = $ty;
		})
	}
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

fn counted_min_size(cx: &Encoding, native: &mir::NativeType) -> usize {
	match native.specializer.as_ref().map(|(_, v)| v.as_str()) {
		Some("sized") => 0,
		_ => specialization_use(native, "Count").map_or(0, |c| cx.min_size(c.target)),
	}
}

impl Encoder for OptionP {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		if pds2_core::specializer::reflect::native_variant(native) == "external" {
			return 0;
		}
		specialization_use(native, "Present").map_or(0, |p| cx.min_size(p.target))
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let present = matches!(v.c, Construction::Wrap(_));
		if variant_name(v) != "external" {
			let boolean = use_of(v.native, "Present")?.target;
			cx.encode(
				&cx.elab.build(boolean, &Expr::Const(Value::Bool(present)))?,
				&Args::new(),
				out,
			)?;
		}
		if let Construction::Wrap(inner) = v.c {
			cx.encode_use(use_of(v.native, VALUE)?, inner, &v.scope(), out)?;
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let present = match pds2_core::specializer::reflect::native_variant(t.native) {
			"external" => {
				let given = t
					.args
					.get(&Ident::new("present"))
					.or_else(|| {
						t.native
							.ref_args
							.iter()
							.find(|(n, _)| n.as_str() == "present")
							.map(|(_, e)| e)
					})
					.ok_or_else(|| anyhow!("{} has no present argument", cx.name(t.id)))?;
				cx.eval(given, &t.scope()).context("present")?
			}
			_ => cx.decode(use_of(t.native, "Present")?.target, &Args::new(), input)?,
		};
		Ok(match int_of(&present) {
			Some(0) => Construction::Variant(Ident::new("none"), vec![]),
			Some(_) => Construction::Wrap(Box::new(cx.decode_use(
				use_of(t.native, VALUE)?,
				&t.scope(),
				input,
			)?)),
			None => bail!("option presence {} is not a bool", describe(&present)),
		})
	}
}

impl Encoder for Array {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		if let Some(n) = const_count(native) {
			return specialization_use(native, VALUE)
				.map_or(0, |v| n.saturating_mul(cx.min_size(v.target)));
		}
		counted_min_size(cx, native)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let items = list_of(v.c)?;
		if variant_name(v) == "inline" {
			let count = use_of(v.native, "Count")?;
			let n = cx.number(count.target, items.len() as i128)?;
			cx.encode_use(count, &n, &v.scope(), out).context("count")?;
		} else {
			count_arg(v, items.len())?;
		}
		encode_items(cx, v, items, out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let n = decode_count(cx, t, input)?;
		Ok(Construction::List(decode_items(cx, t, n, input)?))
	}
}

impl ValueModel for Bitfield {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		record_fields(cx, id, &native.fields, value)
	}
}

impl Encoder for Bitfield {
	fn min_size(&self, _cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		bitfield_entries(&native.body)
			.map_or(0, |e| (e.iter().map(|e| e.size).sum::<u32>() / 8) as usize)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let entries = bitfield_entries(&v.native.body)?;
		let given = record_of(v.c)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		ensure!(
			total.is_multiple_of(8),
			"bitfield does not pack into whole bytes: {total} bits"
		);
		let mut acc: u128 = 0;
		for e in &entries {
			let (_, value) = given
				.iter()
				.find(|(n, _)| *n == e.name)
				.ok_or_else(|| anyhow!("bitfield value lacks {:?}", e.name))?;
			let n = int_of(value).ok_or_else(|| anyhow!("{:?} is not a number", e.name))?;
			let range = if e.signed {
				-(1i128 << (e.size - 1))..=(1i128 << (e.size - 1)) - 1
			} else {
				0..=(1i128 << e.size) - 1
			};
			ensure!(
				range.contains(&n),
				"{:?} = {n} does not fit {} bits",
				e.name,
				e.size
			);
			acc = (acc << e.size) | ((n as u128) & ((1u128 << e.size) - 1));
		}
		let bytes: Vec<u8> = (0..total / 8)
			.rev()
			.map(|i| (acc >> (i * 8)) as u8)
			.collect();
		encode_bytes(cx, use_of(v.native, "U8")?.target, &bytes, out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let entries = bitfield_entries(&t.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		ensure!(
			total.is_multiple_of(8),
			"bitfield does not pack into whole bytes: {total} bits"
		);
		let acc = decode_bytes(
			cx,
			use_of(t.native, "U8")?.target,
			(total / 8) as usize,
			input,
		)?
		.into_iter()
		.fold(0u128, |acc, b| (acc << 8) | u128::from(b));
		let mut shift = total;
		let mut fields = Vec::new();
		for e in &entries {
			shift -= e.size;
			let raw = ((acc >> shift) & ((1u128 << e.size) - 1)) as i128;
			let n = if e.signed && raw >> (e.size - 1) == 1 {
				raw - (1i128 << e.size)
			} else {
				raw
			};
			let (_, ty) = t
				.native
				.fields
				.iter()
				.find(|(f, _)| *f == e.name)
				.ok_or_else(|| anyhow!("bitfield lacks field {:?}", e.name))?;
			fields.push((e.name.clone(), cx.number(ty.target, n)?));
		}
		Ok(Construction::Record(fields))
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

impl Encoder for Bitflags {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target))
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let mut acc: i128 = 0;
		for (i, (n, _)) in v.native.fields.iter().enumerate() {
			let (_, flag) = record_of(v.c)?
				.iter()
				.find(|(f, _)| f == n)
				.ok_or_else(|| anyhow!("bitflags value lacks {n:?}"))?;
			if int_of(flag) == Some(1) {
				acc |= 1 << i;
			}
		}
		let value = use_of(v.native, VALUE)?;
		cx.encode_use(value, &cx.number(value.target, acc)?, &v.scope(), out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let value = cx.decode_use(use_of(t.native, VALUE)?, &t.scope(), input)?;
		let n = int_of(&value).ok_or_else(|| anyhow!("{} is not a number", describe(&value)))?;
		let flags = &t.native.fields;
		ensure!(
			n >> flags.len() == 0,
			"bitflags {n:#x} set bits beyond its {} flags",
			flags.len()
		);
		let fields = flags
			.iter()
			.enumerate()
			.map(|(i, (name, ty))| {
				let on = cx
					.elab
					.build(ty.target, &Expr::Const(Value::Bool(n >> i & 1 == 1)))?;
				Ok((name.clone(), on))
			})
			.collect::<Result<_>>()?;
		Ok(Construction::Record(fields))
	}
}

impl ValueModel for Buffer {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		match value {
			Expr::Const(v) if let Some(b) = v.bytes() => Ok(Construction::Literal(Value::Bytes(b))),
			v => bail!(
				"{} is written as bytes `b\"...\"`, got {}",
				cx.name(id),
				describe(v)
			),
		}
	}
	fn virtual_field(&self, cx: &Elaborator, v: &Val, name: &Ident) -> Result<Expr> {
		let (_, ty) = v
			.native
			.virtual_fields
			.iter()
			.find(|(n, _)| n == name)
			.ok_or_else(|| anyhow!("{} has no virtual field {name:?}", cx.name(v.id)))?;
		ensure!(
			name.as_str() == "size",
			"unknown buffer virtual field {name:?}"
		);
		cx.number(ty.target, bytes_of(v.c)?.len() as i128)
	}
}

impl Encoder for Buffer {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size(cx, native)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let bytes = bytes_of(v.c)?;
		if variant_name(v) == "inline" {
			let count = use_of(v.native, "Count")?;
			let n = cx.number(count.target, bytes.len() as i128)?;
			cx.encode_use(count, &n, &v.scope(), out).context("count")?;
		} else {
			count_arg(v, bytes.len())?;
		}
		encode_bytes(cx, use_of(v.native, "Byte")?.target, bytes, out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let n = decode_count(cx, t, input)?;
		Ok(Construction::Literal(Value::Bytes(decode_bytes(
			cx,
			use_of(t.native, "Byte")?.target,
			n,
			input,
		)?)))
	}
}

impl ValueModel for PString {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		_native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		match value {
			Expr::Const(Value::String(s)) => Ok(Construction::Literal(Value::String(s.clone()))),
			Expr::Const(Value::UnionDescriminator(s)) => {
				Ok(Construction::Literal(Value::String(s.as_str().to_owned())))
			}
			v => bail!(
				"{} is written as a string, got {}",
				cx.name(id),
				describe(v)
			),
		}
	}
}

impl Encoder for PString {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		counted_min_size(cx, native)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let bytes = bytes_of(v.c)?;
		let count = use_of(v.native, "Count")?;
		let n = cx.number(count.target, bytes.len() as i128)?;
		cx.encode_use(count, &n, &v.scope(), out)
			.context("length")?;
		encode_bytes(cx, use_of(v.native, "Byte")?.target, bytes, out)
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let count = use_of(t.native, "Count")?;
		let n = cx.decode_use(count, &t.scope(), input).context("length")?;
		let bytes = decode_bytes(
			cx,
			use_of(t.native, "Byte")?.target,
			cx.count(&n).context("length")?,
			input,
		)?;
		let s =
			String::from_utf8(bytes).map_err(|e| anyhow!("{} is not UTF-8: {e}", cx.name(t.id)))?;
		Ok(Construction::Literal(Value::String(s)))
	}
}
