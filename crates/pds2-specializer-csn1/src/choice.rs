use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::generator::common::sanitize;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, Embed, FunctionCodegen, LowerCx, Members, StructCodegen, TsCx,
	NativeLayout, Projection, SlotVisitor, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx, TsDefault, TsWireCodec,
};

use crate::natives::{invalid, no_view};
use crate::pattern::{Pattern, lh_arg, pattern, prefix_free};
use crate::wire::{Encoder, Encoding, Input, Output, choose};

pub struct Choice;

pub struct Arm<'a> {
	pub name: &'a Ident,
	pub bits: Pattern,
	pub ty: &'a mir::Type,
}

pub fn arms(native: &mir::NativeType) -> Result<Vec<Arm<'_>>> {
	let lh = lh_arg(native)?;
	let arms = native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let bits = match item.constant("bits") {
				Some(v) if let Some(b) = v.bits() => {
					pattern(b, lh).with_context(|| format!("choice arm {name:?}"))?
				}
				other => {
					bail!("choice arm {name:?} needs a `bits` bit string like 'b01, got {other:?}")
				}
			};
			Ok(Arm { name, bits, ty })
		})
		.collect::<Result<Vec<_>>>()?;
	ensure!(!arms.is_empty(), "a choice needs at least one variant");
	prefix_free(&arms.iter().map(|a| (a.name, &a.bits)).collect::<Vec<_>>())?;
	Ok(arms)
}

impl AstHir for Choice {
	fn project(&self, ctx: &HirSpecializerCtx) -> Result<Projection> {
		let mut out = Projection::default();
		for f in ctx.body {
			let name = f.expect_name()?;
			ensure!(
				f.constant("bits").and_then(hir::Value::bits).is_some(),
				"choice arm {name:?} needs a `bits` bit string like 'b01"
			);
			let ty =
				f.ty.clone()
					.ok_or_else(|| anyhow!("choice arm {name:?} has no type"))?;
			out.fields.push((name.clone(), ty));
		}
		Ok(out)
	}
}

impl NativeLayout for Choice {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		for (name, ty) in &native.fields {
			v.slot(name, ty.target, Embed::Boxable(BoxCost::Low));
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		Members {
			variants: native.fields.iter().map(|(n, _)| n.clone()).collect(),
			..Default::default()
		}
	}
}

impl ValueModel for Choice {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let arm = |name: &Ident| {
			native
				.fields
				.iter()
				.find(|(n, _)| sanitize(n.as_str()) == sanitize(name.as_str()))
				.ok_or_else(|| {
					let known: Vec<&str> = native.fields.iter().map(|(n, _)| n.as_str()).collect();
					anyhow!(
						"{} has no variant {name:?}, expected one of {known:?}",
						cx.name(id)
					)
				})
		};
		match value {
			Expr::Const(Value::UnionDescriminator(name)) => {
				let (arm, ty) = arm(name)?;
				ensure!(
					cx.types.is_void(ty.target),
					"variant {name:?} carries a value, write it as `({name:?}: ...)`"
				);
				Ok(Construction::Variant(arm.clone(), vec![]))
			}
			Expr::Record(fields) => {
				let [(name, payload)] = fields.as_slice() else {
					bail!(
						"a {} value names one variant, `(variant: value)`, got {} fields",
						cx.name(id),
						fields.len()
					);
				};
				let (arm, ty) = arm(name)?;
				ensure!(
					!cx.types.is_void(ty.target),
					"variant {name:?} carries no value, write it as `{name:?}`"
				);
				let payload = cx
					.coerce(payload.clone(), ty.target)
					.with_context(|| format!("variant {name:?}"))?;
				Ok(Construction::Variant(arm.clone(), vec![payload]))
			}
			v => bail!("{} can't be written as {}", cx.name(id), describe(v)),
		}
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Choice {
	fn nominal(&self) -> bool {
		true
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let Construction::Variant(name, payload) = c else {
			bail!("choice is constructed from a variant, got {c:?}");
		};
		let variant = cx.names.variant(id, name.as_str());
		Ok(match payload.as_slice() {
			[] => quote!($(cx.names.ty(id))::$variant),
			[value] => {
				let value = cx.names.slot_new(id, name, (cx.lower)(value)?);
				layout::call(quote!($(cx.names.ty(id))::$variant), vec![value])
			}
			_ => bail!("variant {name:?} holds one value"),
		})
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Choice {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Choice {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let arms = arms(ctx.core.native)?;
		let mut decl = Vec::new();
		for arm in arms.iter() {
			let v = &ctx.core.variant(arm.name.as_str());
			if ctx.core.types.is_void(arm.ty.target) {
				decl.push(quote!($v,));
			} else {
				let target = arm.ty.target;
				decl.push(quote!($v($(ctx.core.slot_ty(arm.name, target))),));
			}
		}
		Ok(quote! {
			$((ctx.code.args_struct)())

			$(ctx.derive())
			pub enum $(ctx.nominal()) $(layout::block(decl))
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		no_view(ctx)?;
		let arms = arms(ctx.core.native)?;
		let names = ctx.core.names;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let write = &arms[0].bits.writer();
		let mut ser = Vec::new();
		let mut de = Vec::new();
		let mut size = Vec::new();
		for (i, arm) in arms.iter().enumerate() {
			let v = &ctx.core.variant(arm.name.as_str());
			let p = &arm.bits.literal();
			let len = &arm.bits.len().to_string();
			let index = i.to_string();
			if ctx.core.types.is_void(arm.ty.target) {
				ser.push(layout::arm(
					quote!(Ty::$v),
					vec![],
					quote!($write(output, $p)),
					2,
				));
				de.push(layout::arm(quote!($index), vec![], quote!(Ty::$v), 2));
				size.push(layout::arm(quote!(Ty::$v), vec![], quote!($len), 2));
			} else {
				let target = arm.ty.target;
				let read = ctx.core.slot_new(arm.name, quote!($(ctx.deserialize_call(arm.ty))?));
				ser.push(quote! {
					Ty::$v(v) => {
						$write(output, $p);
						$(names.serialize(target))(v, output)?;
					}
				});
				de.push(layout::arm(
					quote!($index),
					vec![],
					layout::call(quote!(Ty::$v), vec![read]),
					2,
				));
				size.push(layout::arm(
					quote!(Ty::$v(v)),
					vec![],
					quote!($len + $(names.sized(target, quote!(v)))),
					2,
				));
			}
		}
		let patterns =
			quote!(&$(layout::array("[", arms.iter().map(|a| a.bits.literal()).collect())));
		let choose = layout::call(arms[0].bits.chooser(), vec![quote!(input), patterns]);
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				match _0 {
					$(for s in ser join($['\r']) => $s)
				}
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<Ty>$(ctx.de_where()) {
				Ok(match $choose? {
					$(for d in de join($['\r']) => $d)
					_ => return Err($(invalid("NoArmMatched"))),
				})
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				match _0 {
					$(for s in size join($['\r']) => $s)
				}
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Choice {
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let Construction::Variant(name, payload) = c else {
			bail!("choice is constructed from a variant, got {c:?}");
		};
		let kind = quote!(kind: $(quoted(cx.names.variant(id, name.as_str()))));
		Ok(match payload.as_slice() {
			[] => layout::record(quote!(), vec![kind]),
			[value] => {
				let value = cx.names.slot_new(id, name, (cx.lower)(value)?);
				layout::record(quote!(), vec![kind, quote!(value: $value)])
			}
			_ => bail!("variant {name:?} holds one value"),
		})
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Choice {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Choice {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let arms = arms(ctx.core.native)?;
		let mut variants = Vec::new();
		for arm in arms.iter() {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(arm.name.as_str()))));
			if ctx.core.types.is_void(arm.ty.target) {
				variants.push(quote!({ kind: $(&kind) }));
			} else {
				let target = arm.ty.target;
				variants.push(quote!({ kind: $(&kind); value: $(ctx.core.slot_ty(arm.name, target)) }));
			}
		}
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty =
				$(for v in variants join($['\r']) => | $v);
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let arms = arms(ctx.core.native)?;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("errors");
		let write = &arms[0].bits.ts_writer(ctx);
		let mut ser = Vec::new();
		let mut de = Vec::new();
		let mut size = Vec::new();
		for (i, arm) in arms.iter().enumerate() {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(arm.name.as_str()))));
			let p = &arm.bits.ts_literal();
			let len = &arm.bits.len().to_string();
			let index = i.to_string();
			if ctx.core.types.is_void(arm.ty.target) {
				ser.push(quote! {
					case $(&kind):
						$write(output, $p);
						return;
				});
				de.push(quote! {
					case $index:
						return { kind: $(&kind) };
				});
				size.push(quote! {
					case $(&kind):
						return $len;
				});
			} else {
				let target = arm.ty.target;
				let read = ctx.core.slot_new(arm.name, ctx.deserialize_call(arm.ty));
				let v_ref = if ctx.core.boxed(arm.name) {
					quote!(_0.value.value)
				} else {
					quote!(_0.value)
				};
				ser.push(quote! {
					case $(&kind):
						$write(output, $p);
						$(names.serialize(target))($(&v_ref), output);
						return;
				});
				de.push(quote! {
					case $index:
						return { kind: $(&kind), value: $read };
				});
				size.push(quote! {
					case $(&kind):
						return $len + $(names.sized(target, quote!($v_ref)));
				});
			}
		}
		let patterns = layout::array("[", arms.iter().map(|a| a.bits.ts_literal()).collect());
		let choose = layout::call(arms[0].bits.ts_chooser(ctx), vec![quote!(input), patterns]);
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				switch (_0.kind) $(layout::block(ser))
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				switch ($choose) {
					$(for d in de join($['\r']) => $d)
					default:
						throw new $perror.NoArmMatched.Error();
				}
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				switch (_0.kind) $(layout::block(size))
			}
		})
	}
}

impl Encoder for Choice {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		arms(native).map_or(0, |arms| {
			arms.iter()
				.map(|a| a.bits.len() + cx.min_size(a.ty.target))
				.min()
				.unwrap_or(0)
		})
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let Construction::Variant(name, payload) = v.c else {
			bail!("{} is constructed from a variant", cx.name(v.id));
		};
		let arms = arms(v.native)?;
		let arm = arms
			.iter()
			.find(|a| a.name == name)
			.ok_or_else(|| anyhow!("{} has no variant {name:?}", cx.name(v.id)))?;
		arm.bits.write(out);
		match payload.as_slice() {
			[] => Ok(()),
			[value] => cx
				.encode_use(arm.ty, value, &v.scope(), out)
				.with_context(|| format!("variant {name:?}")),
			_ => bail!("variant {name:?} holds one value"),
		}
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let arms = arms(t.native)?;
		let patterns: Vec<&Pattern> = arms.iter().map(|a| &a.bits).collect();
		let arm = &arms[choose(input, &patterns)?];
		if cx.types().is_void(arm.ty.target) {
			return Ok(Construction::Variant(arm.name.clone(), vec![]));
		}
		let value = cx
			.decode_use(arm.ty, &t.scope(), input)
			.with_context(|| format!("variant {:?}", arm.name))?;
		Ok(Construction::Variant(arm.name.clone(), vec![value]))
	}
}
