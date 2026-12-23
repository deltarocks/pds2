use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::codec::builder::{int, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CodecRuntime, CmpOp, ConstructKind, IrConst, IrExpr,
	IrType, LoweringCx, MirScope,
};
use pds2_core::generator::layout::{self, Layout as _};
use pds2_core::generator::rust::ahead;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::lang::js;
use pds2_core::mir;
use pds2_core::specializer::eval::int_of;
use pds2_core::specializer::reflect;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::RustRepr;
#[cfg(prefer_ir)]
use pds2_core::specializer::{RustDefault, RustShared, RustView};
use pds2_core::specializer::{
	AstHir, CodecCx, Embed, EncodeCheck, FunctionCodegen, RustCodecCx, RustCx, RustWireCodec,
	Scalar, TsCx, VALUE, ViewPolicy, byte_scalar, specialization_use,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};
use pds2_specializer_bytes::{Endian, fixed_numeric};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade};

use super::{
	arg_count, check_count_rust, check_count_ts, check_size, count_size, lower_count_arg,
	lower_virtual_size, read_count, virtual_size, virtual_size_ts, write_count,
};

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

fn item_reader(ctx: &RustCodecCx, value: &mir::Type) -> rust::Tokens {
	let reader = ctx.core.names.deserialize(value.target);
	let call = ctx.deserialize_at(value, layout::TAB + "input.list(count, 1, |input| )".len());
	match Rust::text(&call) == format!("{}(input)", Rust::text(&reader)) {
		true => reader,
		false => quote!(|input| $call),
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
				(None, None) if n > MAX_STACK_ARRAY && bit_sized => quote! {
					let mut out = Vec::with_capacity($(n.to_string()));
					for _ in 0..$(n.to_string()) {
						out.push($(ctx.deserialize_at(value_use, 2 * layout::TAB + "out.push(?);".len()))?);
					}
					Ok(out.into_boxed_slice().try_into().ok().expect("exact length"))
				},
				(None, None) if n > MAX_STACK_ARRAY => quote! {
					let out = input.list($(n.to_string()), $(min.to_string()), $(item_reader(ctx, value_use)))?;
					Ok(out.into_boxed_slice().try_into().ok().expect("exact length"))
				},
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
				match (bytes, fixed) {
					(Some("i8"), _) => quote!(Ok(input.i8_slice(count)?)),
					(Some(_), _) => quote!(Ok(input.u8_slice(count)?)),
					(None, Some(f)) => match f.endian {
						Endian::Be => quote!(Ok(input.read_be_vec(count)?)),
						Endian::Le => quote!(Ok(input.read_le_vec(count)?)),
					},
					(None, None) if bit_sized => quote! {
						let mut out = Vec::with_capacity(count.min(input.remaining()));
						for _ in 0..count {
							out.push($(ctx.deserialize_at(value_use, 2 * layout::TAB + "out.push(?);".len()))?);
						}
						Ok(out)
					},
					(None, None) => quote! {
						input.list(count, $(min.to_string()), $(item_reader(ctx, value_use)))
					},
				}
			}
		};
		let write_items = &if let Some(f) = fixed {
			let write = match (f.scalar, f.endian) {
				(Scalar::U8, _) => "write",
				(_, Endian::Be) => "write_be_slice",
				(_, Endian::Le) => "write_le_slice",
			};
			if bytes.is_some() {
				quote!(output.$write(*_0);)
			} else if count_const.is_some_and(|n| n > MAX_STACK_ARRAY) {
				quote!(output.$write(_0.as_slice());)
			} else {
				quote!(output.$write(_0);)
			}
		} else {
			quote! {
				for e in _0.iter() {
					$(ctx.core.names.serialize(value))(e, output)?;
				}
			}
		};
		let item = fixed.map_or(min, |f| f.bytes);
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
					pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$check_size
						$(ahead::reserve_items(ctx, Some(count), item))
						$(write_count(ctx, count)?)
						$write_items
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$(read_count(ctx, count))
						$read_items
					}

					pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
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
					pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
						$check_size
						$(if fixed.is_none() => $(ahead::reserve_items(ctx, None, item)))
						$write_items
						Ok(())
					}

					pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
						$read_count
						$read_items
					}

					pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Array);

#[cfg(not(prefer_ir))]
mod ts {
	use anyhow::{Context as _, Result, bail};
	use genco::prelude::*;
	use pds2_core::generator::layout;
	use pds2_core::lang::JavaScript;
	use pds2_core::specializer::ts::{
		Ctx, Tokens, collect, int_as, pds, read_count, typed_array,
	};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, Scalar, TsCodecCx, TsDefault, TsWireCodec, VALUE,
	};
	use pds2_specializer_bytes::{Endian, fixed_numeric};

	use super::{Array, const_count};

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Array {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Array {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
			let value_use = ctx
				.core
				.specialization_use(VALUE)
				.context("array element type")?;
			let value = value_use.target;
			let (pinput, poutput) = (&ctx.input(), &ctx.output());
			let count_const = const_count(ctx.core.native);
			let fixed = match ctx.wire.bit_sized() {
				false => fixed_numeric(ctx.core.types, value),
				true => None,
			};
			let count_expr = match count_const {
				Some(n) => quote!($(n.to_string())),
				None => quote!(count),
			};
			let read_items = match fixed {
				Some(f) if f.scalar == Scalar::U8 => quote!(return input.copy_bytes($(&count_expr));),
				Some(f) if f.scalar == Scalar::I8 => {
					quote!(return new Int8Array(input.copy_bytes($(&count_expr)).buffer);)
				}
				Some(f) => {
					let ta =
						typed_array(ctx.core.names, value).context("fixed numeric typed array")?;
					let byte_len = match count_const {
						Some(n) => quote!($(n.saturating_mul(f.bytes).to_string())),
						None => quote!(count * $(f.bytes.to_string())),
					};
					match f.endian {
						Endian::Le => quote!(return new $ta(input.copy_bytes($byte_len).buffer);),
						Endian::Be => {
							let swap = match f.bytes {
								2 => pds(ctx.core.names, "swap16"),
								4 => pds(ctx.core.names, "swap32"),
								8 => pds(ctx.core.names, "swap64"),
								n => bail!("unsupported fixed numeric width: {n}"),
							};
							quote! {
								const bytes = input.copy_bytes($byte_len);
								$swap(bytes.buffer);
								return new $ta(bytes.buffer);
							}
						}
					}
				}
				None => collect(ctx, value, count_expr.clone(), ctx.deserialize_call(value_use)),
			};
			let write_items = if fixed.is_some_and(|f| f.scalar == Scalar::U8) {
				quote!(output.write(_0);)
			} else {
				quote! {
					for (const e of _0) {
						$(ctx.core.names.serialize(value))(e, output);
					}
				}
			};
			Ok(match ctx.core.variant.as_str() {
				"inline" => {
					let count = ctx.core.specialization("Count").context("array count type")?;
					let size_body = match fixed {
						Some(f) if f.bytes == 1 => quote! {
							return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.length)))))) + _0.length;
						},
						Some(f) => quote! {
							return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.length)))))) + _0.length * $(f.bytes.to_string());
						},
						None => quote! {
							let n = $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.length))))));
							for (const e of _0) {
								n += $(ctx.core.names.sized(value, quote!(e)));
							}
							return n;
						},
					};
					quote! {
						export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
							$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(_0.length)), quote!(output)]));
							$write_items
						}

						export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
							$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
							$read_items
						}

						export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
							$size_body
						}
					}
				}
				"sized" => {
					if count_const.is_none() && ctx.core.params.is_empty() {
						bail!("array::sized needs a `count` argument");
					}
					let size_body = match (fixed, count_const) {
						(Some(f), Some(n)) => quote!(return $(n.saturating_mul(f.bytes).to_string());),
						(Some(f), None) if f.bytes == 1 => quote!(return _0.length;),
						(Some(f), None) => quote!(return _0.length * $(f.bytes.to_string());),
						(None, _) => quote! {
							let n = 0;
							for (const e of _0) {
								n += $(ctx.core.names.sized(value, quote!(e)));
							}
							return n;
						},
					};
					let ser_check = match count_const {
						Some(n) => {
							let mismatch =
								&ctx.core.names.item(ctx.core.thrown_id("LengthMismatch")?, "Error");
							quote! {
								if (_0.length !== $(n.to_string())) {
									throw new $mismatch();
								}
							}
						}
						None => quote!(),
					};
					let de_count = if count_const.is_some() {
						quote!()
					} else {
						read_count(ctx, quote!($(ctx.core.arg("count"))))
					};
					quote! {
						export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
							$ser_check
							$write_items
						}

						export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
							$de_count
							$read_items
						}

						export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
							$size_body
						}
					}
				}
				v => bail!("unknown array overload: {v:?}"),
			})
		}
	}
}
