use anyhow::{Context as _, Result, bail};
use genco::prelude::*;
use pds2_core::lang::JavaScript;

use pds2_core::ast::Ident;
use pds2_core::generator::layout;
use pds2_core::hir::TypeId;
use pds2_core::mir;
use pds2_core::specializer::ts::{
	Ctx, Tokens, array_ty, collect, construct_array, int_as, pds, pds_type, read_count,
	typed_array, value_of, wide,
};
use pds2_core::specializer::{
	LowerCx, Names, NativeCodegen, Scalar, VALUE, Wire, specialization_use,
};
use pds2_specializer_bytes::{Endian, fixed_numeric};

use crate::natives::{
	Array, Bitfield, Bitflags, Buffer, KEY, MapP, OptionP, PString, bitfield_entries, const_count,
	map_pairs,
};

fn check_count_js(ctx: &Ctx) -> Tokens {
	let perror = &pds(ctx.names, "PdsError");
	quote! {
		export function check_count(_0: Ty, count: number | bigint): void {
			if (Number(count) !== _0.length) {
				throw $(layout::call(quote!(new $perror), vec![quote!("InvalidValue"), quote!("length does not match count")]));
			}
		}
	}
}

impl NativeCodegen<JavaScript> for MapP {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<Tokens> {
		let key = specialization_use(native, KEY)?.target;
		let value = value_of(native)?;
		Some(quote!(Map<$(names.ty(key)), $(names.ty(value))>))
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		let pairs = map_pairs(c)?
			.into_iter()
			.map(|(k, v)| Ok(layout::array("[", vec![(cx.lower)(k)?, (cx.lower)(v)?])))
			.collect::<Result<Vec<_>>>()?;
		Ok(quote!(new Map($(layout::array("[", pairs)))))
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let key_use = ctx.specialization_use(KEY).context("map key type")?;
		let value_use = ctx.specialization_use(VALUE).context("map value type")?;
		let (key, value) = (key_use.target, value_use.target);
		let count = ctx.specialization("Count").context("map count type")?;
		let ty = self
			.inline_ty(ctx.id, ctx.native, ctx.names)
			.context("map type")?;
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let perror = &pds(ctx.names, "PdsError");
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = $ty;

			export function serialize(_0: Ty, output: $poutput): void {
				$(layout::call(ctx.names.serialize(count), vec![int_as(ctx.names, count, quote!(_0.size)), quote!(output)]));
				for (const [k, v] of _0) {
					$(ctx.names.serialize(key))(k, output);
					$(ctx.names.serialize(value))(v, output);
				}
			}

			export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
				$(read_count(ctx, quote!($(ctx.names.deserialize(count))(input))))
				const out: Ty = new Map();
				for (let i = 0; i < count; i++) {
					const k = $(ctx.deserialize_call(key_use));
					if (out.has(k)) {
						throw new $perror("InvalidValue", "duplicate map key");
					}
					out.set(k, $(ctx.deserialize_call(value_use)));
				}
				return out;
			}

			export function size_of(_0: Ty): number {
				let n = $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(_0.size))));
				for (const [k, v] of _0) {
					n += $(ctx.names.size_of(key))(k) + $(ctx.names.size_of(value))(v);
				}
				return n;
			}
		})
	}
}

impl NativeCodegen<JavaScript> for Array {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<Tokens> {
		Some(array_ty(names, value_of(native)?))
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		_id: TypeId,
		native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		construct_array(cx, native, c)
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let value_use = ctx
			.specialization_use(VALUE)
			.context("array element type")?;
		let value = value_use.target;
		let ty = self
			.inline_ty(ctx.id, ctx.native, ctx.names)
			.context("array type")?;
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let count_const = const_count(ctx.native);
		let fixed = match ctx.wire {
			Wire::Bytes => fixed_numeric(ctx.types, value),
			Wire::Bits => None,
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
				let ta = typed_array(ctx.names, value).context("fixed numeric typed array")?;
				let byte_len = match count_const {
					Some(n) => quote!($(n.saturating_mul(f.bytes).to_string())),
					None => quote!(count * $(f.bytes.to_string())),
				};
				match f.endian {
					Endian::Le => quote!(return new $ta(input.copy_bytes($byte_len).buffer);),
					Endian::Be => {
						let swap = match f.bytes {
							2 => pds(ctx.names, "swap16"),
							4 => pds(ctx.names, "swap32"),
							8 => pds(ctx.names, "swap64"),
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
					$(ctx.names.serialize(value))(e, output);
				}
			}
		};
		let main = match ctx.variant.as_str() {
			"inline" => {
				let count = ctx.specialization("Count").context("array count type")?;
				let size_body = match fixed {
					Some(f) if f.bytes == 1 => quote! {
						return $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(_0.length)))) + _0.length;
					},
					Some(f) => quote! {
						return $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(_0.length)))) + _0.length * $(f.bytes.to_string());
					},
					None => quote! {
						let n = $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(_0.length))));
						for (const e of _0) {
							n += $(ctx.names.size_of(value))(e);
						}
						return n;
					},
				};
				quote! {
					export function serialize(_0: Ty, output: $poutput): void {
						$(layout::call(ctx.names.serialize(count), vec![int_as(ctx.names, count, quote!(_0.length)), quote!(output)]));
						$write_items
					}

					export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
						$(read_count(ctx, quote!($(ctx.names.deserialize(count))(input))))
						$read_items
					}

					export function size_of(_0: Ty): number {
						$size_body
					}
				}
			}
			"sized" => {
				if count_const.is_none() && ctx.params.is_empty() {
					bail!("array::sized needs a `count` argument");
				}
				let size_body = match (fixed, count_const) {
					(Some(f), Some(n)) => quote!(return $(n.saturating_mul(f.bytes).to_string());),
					(Some(f), None) if f.bytes == 1 => quote!(return _0.length;),
					(Some(f), None) => quote!(return _0.length * $(f.bytes.to_string());),
					(None, _) => quote! {
						let n = 0;
						for (const e of _0) {
							n += $(ctx.names.size_of(value))(e);
						}
						return n;
					},
				};
				let check_count = if count_const.is_some() {
					quote!()
				} else {
					check_count_js(ctx)
				};
				let ser_check = match count_const {
					Some(n) => {
						let perror = &pds(ctx.names, "PdsError");
						quote! {
							if (_0.length !== $(n.to_string())) {
								throw $(layout::call(quote!(new $perror), vec![quote!("InvalidValue"), quote!("length does not match count")]));
							}
						}
					}
					None => quote!(),
				};
				let de_count = if count_const.is_some() {
					quote!()
				} else {
					read_count(ctx, quote!($(ctx.arg("count"))))
				};
				quote! {
					$check_count

					export function serialize(_0: Ty, output: $poutput): void {
						$ser_check
						$write_items
					}

					export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
						$de_count
						$read_items
					}

					export function size_of(_0: Ty): number {
						$size_body
					}
				}
			}
			v => bail!("unknown array overload: {v:?}"),
		};
		let virtual_size = match ctx.virtual_field("size") {
			Some(virt) => quote! {
				export function virtual_size(_0: Ty): $(ctx.names.ty(virt)) {
					return $(int_as(ctx.names, virt, quote!(_0.length)));
				}
			},
			None => quote!(),
		};
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = $ty;

			$main

			$virtual_size
		})
	}
}

impl NativeCodegen<JavaScript> for OptionP {
	fn nullable(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn wraps_nullable(&self, _native: &mir::NativeType, slot: &Ident) -> bool {
		slot.as_str() == VALUE
	}
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<Tokens> {
		let value = value_of(native)?;
		Some(quote!($(names.slot_ty(id, &Ident::new(VALUE), value)) | null))
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let value_use = ctx.specialization_use(VALUE).context("option value type")?;
		let value = value_use.target;
		let ty = self
			.inline_ty(ctx.id, ctx.native, ctx.names)
			.context("option type")?;
		let slot = Ident::new(VALUE);
		let inner = if ctx.boxed(&slot) {
			quote!(_0.value)
		} else {
			quote!(_0)
		};
		let read = ctx.slot_new(&slot, ctx.deserialize_call(value_use));
		let boolean = ctx.helper("Present", pds2_core::specializer::Scalar::Bool)?;
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = $ty;

			export function serialize(_0: Ty, output: $poutput): void {
				$(ctx.names.serialize(boolean))(_0 !== null, output);
				if (_0 !== null) {
					$(ctx.names.serialize(value))($(&inner), output);
				}
			}

			export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
				return $(layout::ternary(quote!($(ctx.names.deserialize(boolean))(input)), read, quote!(null), layout::TS_TAB + "return ".len(), quote!(;)))
			}

			export function size_of(_0: Ty): number {
				let n = $(ctx.names.size_of(boolean))(_0 !== null);
				if (_0 !== null) {
					n += $(ctx.names.size_of(value))($(&inner));
				}
				return n;
			}
		})
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		let mir::Construction::Wrap(inner) = c else {
			return Ok(quote!(null));
		};
		Ok(cx
			.names
			.slot_new(id, &Ident::new(VALUE), (cx.lower)(inner)?))
	}
}

impl NativeCodegen<JavaScript> for Buffer {
	fn construct(
		&self,
		_cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		pds2_core::specializer::reflect::construct_bytes_js(c)
	}
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<JavaScript>,
	) -> Option<Tokens> {
		Some(quote!(Uint8Array))
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let main = match ctx.variant.as_str() {
			"inline" => {
				let count = ctx.specialization("Count").context("buffer count type")?;
				quote! {
					export function serialize(_0: Ty, output: $poutput): void {
						$(layout::call(ctx.names.serialize(count), vec![int_as(ctx.names, count, quote!(_0.length)), quote!(output)]));
						output.write(_0);
					}

					export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
						$(read_count(ctx, quote!($(ctx.names.deserialize(count))(input))))
						return input.read_bytes(count);
					}

					export function size_of(_0: Ty): number {
						return $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(_0.length)))) + _0.length;
					}
				}
			}
			"sized" => quote! {
				$(check_count_js(ctx))

				export function serialize(_0: Ty, output: $poutput): void {
					output.write(_0);
				}

				export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
					$(read_count(ctx, quote!($(ctx.arg("count")))))
					return input.read_bytes(count);
				}

				export function size_of(_0: Ty): number {
					return _0.length;
				}
			},
			v => bail!("unknown buffer overload: {v:?}"),
		};
		let virtual_size = match ctx.virtual_field("size") {
			Some(virt) => quote! {
				export function virtual_size(_0: Ty): $(ctx.names.ty(virt)) {
					return $(int_as(ctx.names, virt, quote!(_0.length)));
				}
			},
			None => quote!(),
		};
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = Uint8Array;

			$main

			$virtual_size
		})
	}
}

impl NativeCodegen<JavaScript> for PString {
	fn construct(
		&self,
		_cx: &LowerCx<JavaScript>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		Ok(quote!($(quoted(pds2_core::specializer::reflect::string_of(c)?))))
	}
	fn inline_ty(
		&self,
		_id: TypeId,
		_native: &mir::NativeType,
		_names: &dyn Names<JavaScript>,
	) -> Option<Tokens> {
		Some(quote!(string))
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let count = ctx.specialization("Count").context("pstring count type")?;
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let (encode, decode) = (
			&pds(ctx.names, "utf8_encode"),
			&pds(ctx.names, "utf8_decode"),
		);
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = string;

			export function serialize(_0: Ty, output: $poutput): void {
				const bytes = $encode(_0);
				$(layout::call(ctx.names.serialize(count), vec![int_as(ctx.names, count, quote!(bytes.length)), quote!(output)]));
				output.write(bytes);
			}

			export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
				$(read_count(ctx, quote!($(ctx.names.deserialize(count))(input))))
				return $decode(input.read_bytes(count));
			}

			export function size_of(_0: Ty): number {
				const len = $encode(_0).length;
				return $(ctx.names.size_of(count))($(int_as(ctx.names, count, quote!(len)))) + len;
			}
		})
	}
}

impl NativeCodegen<JavaScript> for Bitfield {
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		pds2_core::specializer::reflect::construct_object(cx, id, c)
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let entries = bitfield_entries(&ctx.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		if !total.is_multiple_of(8) {
			bail!("bitfield does not pack into whole bytes: {total} bits");
		}
		let byte_count = total / 8;
		let bytes = byte_count.to_string();
		let u8id = ctx.helper("U8", pds2_core::specializer::Scalar::U8)?;
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let mut pack = Vec::new();
		let mut unpack = Vec::new();
		let mut offset = 0;
		if total <= 32 {
			for e in &entries {
				let shift = total - offset - e.size;
				let mask = format!("{:#x}", (1u64 << e.size) - 1);
				let name = ctx.field(e.name.as_str());
				if shift == 0 {
					pack.push(quote!(acc |= _0.$(&name) & $(&mask);));
				} else {
					pack.push(quote!(acc |= (_0.$(&name) & $(&mask)) << $(shift.to_string());));
				}
				let value = if e.signed {
					let left = 32 - shift - e.size;
					let right = 32 - e.size;
					if left == 0 && right == 0 {
						quote!(acc | 0)
					} else if left == 0 {
						quote!(acc >> $(right.to_string()))
					} else {
						quote!((acc << $(left.to_string())) >> $(right.to_string()))
					}
				} else if e.size == 32 {
					quote!(acc >>> 0)
				} else if shift == 0 {
					quote!(acc & $(&mask))
				} else {
					quote!((acc >>> $(shift.to_string())) & $(&mask))
				};
				unpack.push(quote!($name: $value,));
				offset += e.size;
			}
			let write_bytes = if byte_count == 1 {
				quote!($(ctx.names.serialize(u8id))(acc & 0xff, output);)
			} else {
				quote! {
					for (let i = $(&bytes) - 1; i >= 0; i--) {
						$(ctx.names.serialize(u8id))((acc >>> (i * 8)) & 0xff, output);
					}
				}
			};
			let read_bytes = if byte_count == 1 {
				quote!(const acc = $(ctx.names.deserialize(u8id))(input);)
			} else {
				quote! {
					let acc = 0;
					for (let i = 0; i < $(&bytes); i++) {
						acc = (acc << 8) | $(ctx.names.deserialize(u8id))(input);
					}
				}
			};
			return Ok(quote! {
				$((ctx.args_struct)())

				export type Ty = {
					$(for (e, (_, ty)) in entries.iter().zip(ctx.native.fields.iter()) join($['\r']) =>
						$(ctx.field(e.name.as_str())): $(ctx.names.ty(ty.target));
					)
				};

				export function serialize(_0: Ty, output: $poutput): void {
					let acc = 0;
					$(for p in &pack join($['\r']) => $p)
					$write_bytes
				}

				export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
					$read_bytes
					return {
						$(for u in &unpack join($['\r']) => $u)
					};
				}

				export function size_of(_0: Ty): number {
					return $(&bytes);
				}
			});
		}
		for e in &entries {
			let shift = total - offset - e.size;
			let mask = format!("{:#x}n", (1u128 << e.size) - 1);
			let name = ctx.field(e.name.as_str());
			pack.push(
				quote!(acc = (acc << $(format!("{}n", e.size))) | (BigInt(_0.$(&name)) & $(&mask));),
			);
			let raw = quote!((acc >> $(format!("{shift}n"))) & $(&mask));
			let raw = if e.signed {
				quote!(BigInt.asIntN($(e.size.to_string()), $raw))
			} else {
				raw
			};
			let value = if e.bits == 64 {
				raw
			} else {
				quote!(Number($raw))
			};
			unpack.push(quote!($name: $value,));
			offset += e.size;
		}
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = {
				$(for (e, (_, ty)) in entries.iter().zip(ctx.native.fields.iter()) join($['\r']) =>
					$(ctx.field(e.name.as_str())): $(ctx.names.ty(ty.target));
				)
			};

			export function serialize(_0: Ty, output: $poutput): void {
				let acc = 0n;
				$(for p in &pack join($['\r']) => $p)
				for (let i = $(&bytes) - 1; i >= 0; i--) {
					$(ctx.names.serialize(u8id))(Number((acc >> BigInt(i * 8)) & 0xffn), output);
				}
			}

			export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
				let acc = 0n;
				for (let i = 0; i < $(&bytes); i++) {
					acc = (acc << 8n) | BigInt($(ctx.names.deserialize(u8id))(input));
				}
				return {
					$(for u in &unpack join($['\r']) => $u)
				};
			}

			export function size_of(_0: Ty): number {
				return $(&bytes);
			}
		})
	}
}

impl NativeCodegen<JavaScript> for Bitflags {
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<Tokens> {
		pds2_core::specializer::reflect::construct_object(cx, id, c)
	}
	fn generate(&self, ctx: &Ctx) -> Result<Tokens> {
		let value = ctx.specialization(VALUE)?;
		let bit = |i: usize| format!("{:#x}n", 1u64 << i);
		let (pinput, poutput) = (
			&pds_type(ctx.names, "Input"),
			&pds_type(ctx.names, "Output"),
		);
		let packed = if wide(ctx.names, value) {
			quote!(pack(_0))
		} else {
			quote!(Number(pack(_0)))
		};
		Ok(quote! {
			$((ctx.args_struct)())

			export type Ty = {
				$(for (name, ty) in ctx.native.fields.iter() join($['\r']) =>
					$(name.as_str()): $(ctx.names.ty(ty.target));
				)
			};

			function pack(_0: Ty): bigint {
				let acc = 0n;
				$(for (i, (name, _)) in ctx.native.fields.iter().enumerate() join($['\r']) =>
					if (_0.$(name.as_str())) {
						acc |= $(bit(i));
					}
				)
				return acc;
			}

			export function serialize(_0: Ty, output: $poutput): void {
				$(ctx.names.serialize(value))($(&packed), output);
			}

			export function deserialize$(ctx.de_params(quote!(input: $pinput))): Ty {
				const acc = BigInt($(ctx.names.deserialize(value))(input));
				return {
					$(for (i, (name, _)) in ctx.native.fields.iter().enumerate() join($['\r']) =>
						$(name.as_str()): (acc & $(bit(i))) !== 0n,
					)
				};
			}

			export function size_of(_0: Ty): number {
				return $(ctx.names.size_of(value))($(&packed));
			}
		})
	}
}
