use std::collections::BTreeSet;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds2_core::ast::{self, Ident, Statement};
use pds2_core::codec::builder::{int, int_bin, int_cmp};
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, CmpOp, ConstructKind, IntBinOp, IntRange, IrExpr, IrType,
	LoweringCx, MirScope, SizeCx, value_range,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::int_of;
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::reflect::{record_of, use_of};
use pds2_core::specializer::{AstHir, VALUE, specialization_use};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

use crate::upgrade::{NativeSig, NativeSigVariant, Upgrade, UpgradeCtx};

/// A `Value`-typed integer projected to a set of named booleans, one per flag bit.
#[derive(Clone, Copy)]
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

impl CodecLowering for Bitflags {
	fn min_size(&self, cx: &SizeCx, _id: TypeId, native: &mir::NativeType) -> usize {
		specialization_use(native, VALUE).map_or(0, |v| cx.min_size(v.target))
	}
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let value = cx.specialization_use(VALUE)?;
		let flags = &cx.native.fields;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let acc_range = value_range(cx.types, cx.reg, value.target).unwrap_or(IntRange::U64);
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

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Bitflags);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Bitflags);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::Result;
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::generator::layout;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::specializer::ts::{Ctx, Tokens, wide};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
		TsDefault, TsWireCodec, VALUE,
	};

	use super::Bitflags;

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

	pds2_core::delegate_rust_struct_ir!(Bitflags, extra: bitflags_rust_extra);
	pds2_core::delegate_ts_struct_ir!(Bitflags, extra: bitflags_ts_extra);

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Bitflags {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Bitflags {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			let value = ctx.core.specialization("Value")?;
			let bit = |i: usize| format!("{:#x}", 1u64 << i);
			let (pinput, poutput, presult) = ctx.io();
			let (pinput, poutput, presult) = (&pinput, &poutput, &presult);

			let built = layout::record(
				quote!(Ty),
				ctx.core
					.native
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

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Bitflags {
		fn functions(&self, ctx: &Ctx) -> Result<Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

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
}
