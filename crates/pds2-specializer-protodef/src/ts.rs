#[cfg(not(prefer_ir))]
use anyhow::{Context as _, Result, bail};
#[cfg(not(prefer_ir))]
use genco::prelude::*;
#[cfg(not(prefer_ir))]
use pds2_core::lang::JavaScript;

#[cfg(not(prefer_ir))]
use pds2_core::ast::Ident;
#[cfg(not(prefer_ir))]
use pds2_core::generator::layout;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::ts::{
	Ctx, Tokens, collect, int_as, pds, read_count, typed_array, wide,
};
#[cfg(not(prefer_ir))]
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, Scalar, TsCodecCx, TsDefault, TsWireCodec, VALUE,
};
#[cfg(not(prefer_ir))]
use pds2_specializer_bytes::{Endian, fixed_numeric};

use crate::natives::{Array, Bitfield, Bitflags, Buffer, MapP, OptionP, PString};
#[cfg(not(prefer_ir))]
use crate::natives::{KEY, bitfield_entries, const_count};

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(MapP);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for MapP {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl MapP {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let key_use = ctx.core.specialization_use(KEY).context("map key type")?;
		let value_use = ctx.core.specialization_use(VALUE).context("map value type")?;
		let (key, value) = (key_use.target, value_use.target);
		let count = ctx.core.specialization("Count").context("map count type")?;
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(_0.size)), quote!(output)]));
				for (const [k, v] of _0) {
					$(ctx.core.names.serialize(key))(k, output);
					$(ctx.core.names.serialize(value))(v, output);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
				const out: Ty = new Map();
				for (let i = 0; i < count; i++) {
					const k = $(ctx.deserialize_call(key_use));
					if (out.has(k)) {
						throw new $(ctx.core.names.item(ctx.core.thrown_id("DuplicateMapKey")?, "Error"))();
					}
					out.set(k, $(ctx.deserialize_call(value_use)));
				}
				return out;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				let n = $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.size))))));
				for (const [k, v] of _0) {
					n += $(ctx.core.names.sized(key, quote!(k))) + $(ctx.core.names.sized(value, quote!(v)));
				}
				return n;
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Array);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Array {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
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
				let ta = typed_array(ctx.core.names, value).context("fixed numeric typed array")?;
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
						let mismatch = &ctx.core.names.item(ctx.core.thrown_id("LengthMismatch")?, "Error");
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

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(OptionP);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for OptionP {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl OptionP {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let value_use = ctx.core.specialization_use(VALUE).context("option value type")?;
		let value = value_use.target;
		let slot = Ident::new(VALUE);
		let inner = if ctx.core.boxed(&slot) {
			quote!(_0.value)
		} else {
			quote!(_0)
		};
		let read = ctx.core.slot_new(&slot, ctx.deserialize_call(value_use));
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		if ctx.core.variant.as_str() == "external" {
			let present = &ctx.core.arg("present");
			return Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					if (_0 !== null) {
						$(ctx.core.names.serialize(value))($(&inner), output);
					}
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					return $(layout::ternary(quote!($present), read, quote!(null), layout::TS_TAB + "return ".len(), quote!(;)))
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return _0 !== null ? $(ctx.core.names.sized(value, quote!($(&inner)))) : 0;
				}
			});
		}
		let boolean = ctx.core.helper("Present", pds2_core::specializer::Scalar::Bool)?;
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(ctx.core.names.serialize(boolean))(_0 !== null, output);
				if (_0 !== null) {
					$(ctx.core.names.serialize(value))($(&inner), output);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				return $(layout::ternary(quote!($(ctx.core.names.deserialize(boolean))(input)), read, quote!(null), layout::TS_TAB + "return ".len(), quote!(;)))
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				let n = $(ctx.core.names.sized(boolean, quote!(_0 !== null)));
				if (_0 !== null) {
					n += $(ctx.core.names.sized(value, quote!($(&inner))));
				}
				return n;
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Buffer);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Buffer {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Buffer {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		Ok(match ctx.core.variant.as_str() {
			"inline" => {
				let count = ctx.core.specialization("Count").context("buffer count type")?;
				quote! {
					export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
						$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(_0.length)), quote!(output)]));
						output.write(_0);
					}

					export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
						$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
						return input.read_bytes(count);
					}

					export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
						return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(_0.length)))))) + _0.length;
					}
				}
			}
			"sized" => quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					output.write(_0);
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$(read_count(ctx, quote!($(ctx.core.arg("count")))))
					return input.read_bytes(count);
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return _0.length;
				}
			},
			v => bail!("unknown buffer overload: {v:?}"),
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(PString);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for PString {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl PString {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let count = ctx.core.specialization("Count").context("pstring count type")?;
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		let (encode, decode) = (
			&pds(ctx.core.names, "utf8_encode"),
			&pds(ctx.core.names, "utf8_decode"),
		);
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				const bytes = $encode(_0);
				$(layout::call(ctx.core.names.serialize(count), vec![int_as(ctx.core.names, count, quote!(bytes.length)), quote!(output)]));
				output.write(bytes);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$(read_count(ctx, quote!($(ctx.core.names.deserialize(count))(input))))
				return $decode(input.read_bytes(count));
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				const len = $encode(_0).length;
				return $(ctx.core.names.sized(count, quote!($(int_as(ctx.core.names, count, quote!(len)))))) + len;
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Bitfield);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Bitfield {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Bitfield {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let entries = bitfield_entries(&ctx.core.native.body)?;
		let total: u32 = entries.iter().map(|e| e.size).sum();
		if !total.is_multiple_of(8) {
			bail!("bitfield does not pack into whole bytes: {total} bits");
		}
		let byte_count = total / 8;
		let bytes = byte_count.to_string();
		let u8id = ctx.core.helper("U8", pds2_core::specializer::Scalar::U8)?;
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		let mut pack = Vec::new();
		let mut unpack = Vec::new();
		let mut offset = 0;
		if total <= 32 {
			for e in &entries {
				let shift = total - offset - e.size;
				let mask = format!("{:#x}", (1u64 << e.size) - 1);
				let name = ctx.core.field(e.name.as_str());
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
				quote!($(ctx.core.names.serialize(u8id))(acc & 0xff, output);)
			} else {
				quote! {
					for (let i = $(&bytes) - 1; i >= 0; i--) {
						$(ctx.core.names.serialize(u8id))((acc >>> (i * 8)) & 0xff, output);
					}
				}
			};
			let read_bytes = if byte_count == 1 {
				quote!(const acc = $(ctx.core.names.deserialize(u8id))(input);)
			} else {
				quote! {
					let acc = 0;
					for (let i = 0; i < $(&bytes); i++) {
						acc = (acc << 8) | $(ctx.core.names.deserialize(u8id))(input);
					}
				}
			};
			return Ok(quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					let acc = 0;
					$(for p in &pack join($['\r']) => $p)
					$write_bytes
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$read_bytes
					return {
						$(for u in &unpack join($['\r']) => $u)
					};
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					return $(&bytes);
				}
			});
		}
		for e in &entries {
			let shift = total - offset - e.size;
			let mask = format!("{:#x}n", (1u128 << e.size) - 1);
			let name = ctx.core.field(e.name.as_str());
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
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				let acc = 0n;
				$(for p in &pack join($['\r']) => $p)
				for (let i = $(&bytes) - 1; i >= 0; i--) {
					$(ctx.core.names.serialize(u8id))(Number((acc >> BigInt(i * 8)) & 0xffn), output);
				}
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				let acc = 0n;
				for (let i = 0; i < $(&bytes); i++) {
					acc = (acc << 8n) | BigInt($(ctx.core.names.deserialize(u8id))(input));
				}
				return {
					$(for u in &unpack join($['\r']) => $u)
				};
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $(&bytes);
			}
		})
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Bitflags);

#[cfg(not(prefer_ir))]
impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Bitflags {
	fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

#[cfg(not(prefer_ir))]
impl Bitflags {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<Tokens> {
		let value = ctx.core.specialization(VALUE)?;
		let bit = |i: usize| format!("{:#x}n", 1u64 << i);
		let (pinput, poutput) = (&ctx.input(), &ctx.output());
		let packed = if wide(ctx.core.names, value) {
			quote!(pack(_0))
		} else {
			quote!(Number(pack(_0)))
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(ctx.core.names.serialize(value))($(&packed), output);
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				const acc = BigInt($(ctx.core.names.deserialize(value))(input));
				return {
					$(for (i, (name, _)) in ctx.core.native.fields.iter().enumerate() join($['\r']) =>
						$(name.as_str()): (acc & $(bit(i))) !== 0n,
					)
				};
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $(ctx.core.names.sized(value, quote!($(&packed))));
			}
		})
	}
}
