use anyhow::{Context as _, Result, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx};
use pds2_core::mir::{self, Value};
use pds2_core::specializer::{AstHir, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, SumRepr, Type, Variant};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, tlv_functions};
use crate::tags::own;

#[derive(Clone, Copy)]
pub struct Enumerated;

fn values(native: &mir::NativeType) -> Result<Vec<(&Ident, i128)>> {
	let values = native
		.body
		.iter()
		.map(|item| {
			let name = item.expect_name()?;
			let n = match item.constant("number") {
				Some(Value::Signed(n)) => *n,
				Some(Value::Unsigned(n)) => i128::try_from(*n)?,
				other => {
					bail!("enumerated value {name:?} needs an integer `number`, got {other:?}")
				}
			};
			Ok((name, n))
		})
		.collect::<Result<Vec<_>>>()?;
	ensure!(
		!values.is_empty(),
		"an enumerated type needs at least one value"
	);
	for (i, (a, n)) in values.iter().enumerate() {
		if let Some((b, _)) = values[i + 1..].iter().find(|(_, m)| m == n) {
			bail!("enumerated values {a:?} and {b:?} are both {n}");
		}
	}
	Ok(values)
}

impl AstHir for Enumerated {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		for f in ctx.body {
			let name = f.expect_name()?;
			ensure!(
				matches!(f.constant("number"), Some(hir::Value::Number(_))),
				"enumerated value {name:?} needs an integer `number`"
			);
			ensure!(f.ty.is_none(), "enumerated value {name:?} carries no type");
		}
		Ok(vec![])
	}
}

fn rust_number_fn(ctx: &RustCx) -> Result<Vec<rust::Tokens>> {
	let vals = values(ctx.core.native)?;
	let arms = vals
		.into_iter()
		.map(|(name, num)| quote!(Ty::$(ctx.core.variant(name.as_str())) => $(num.to_string()),))
		.collect();
	Ok(vec![quote! {
		pub fn number(_0: &Ty) -> i128 {
			match _0 $(layout::block(arms))
		}
	}])
}

impl StructLowering for Enumerated {
	fn is_nominal(&self) -> bool {
		true
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if let Some(types) = env.types {
			own(types, env.id)?.context("enumerated has a tag")?;
		}
		let variants = values(env.native)?
			.into_iter()
			.map(|(n, _)| Variant::unit(n.clone()))
			.collect();
		Ok(StructIr::nominal(Type::sum(variants, SumRepr::Tagged)).with_supports_view(false))
	}
}

pds2_core::delegate_layout_ir!(Enumerated);
pds2_core::delegate_value_model_ir!(Enumerated);
pds2_core::delegate_lean_struct_ir!(Enumerated);
pds2_core::delegate_rust_struct_ir!(Enumerated, extra: rust_number_fn);

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Enumerated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Enumerated {
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let values = values(ctx.core.native)?;
		let own = own(ctx.core.types, ctx.core.id)?.context("enumerated has a tag")?;
		let a = &asn1();
		let v = |n: &Ident| ctx.core.variant(n.as_str());
		let body = Body {
			ser: quote!($a::write_integer(output, number(_0)); Ok(())),
			de: quote! {
				Ok(match $a::integer(input, constructed)? {
					$(for (n, num) in &values join($['\r']) => $(num.to_string()) => Ty::$(v(n)),)
					value => return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "UnknownEnumValue")) {
						value: value.clamp(i64::MIN.into(), i64::MAX.into()) as i64,
					}).into()),
				})
			},
			size: quote!($a::integer_size(number(_0))),
		};
		Ok(tlv_functions(ctx, rules_of, own, body))
	}
}

impl pds2_core::codec::CodecLowering for Enumerated {
	fn lower(&self, cx: &pds2_core::codec::LoweringCx) -> Result<pds2_core::codec::CodecIr> {
		use pds2_core::codec::builder::int;
		use pds2_core::codec::{
			Block, CodecError, ConstructKind, IrConst, IrExpr, IrPattern, IrType, Op,
		};
		use crate::wire::{Asn1Op, extern_op};

		let der = cx.codec == "der";
		let name = cx.name(cx.id);
		let own = own(cx.types, cx.id)?.context("an enumerated has a tag")?;
		let vals = values(cx.native)?;

		let mut enc = cx.block();
		let num_arms = vals
			.iter()
			.map(|(v, n)| {
				(
					IrPattern::Variant {
						name: (*v).clone(),
						payloads: vec![],
					},
					int(*n),
				)
			})
			.collect();
		let n = IrExpr::MatchExpr {
			scrutinee: Box::new(IrExpr::SelfVal),
			arms: num_arms,
		};
		let content = enc.let_("content", IrType::Bytes, extern_op(Asn1Op::EncodeInt, vec![n]));
		enc.do_(extern_op(Asn1Op::PutTlv { own }, vec![content]));

		let mut dec = cx.block();
		let el = dec.let_(
			"el",
			IrType::Tuple(vec![IrType::Bytes, IrType::Bytes, IrType::Bool]),
			extern_op(
				Asn1Op::ExpectTlv {
					own,
					der,
					constructed: None,
					name: name.clone(),
				},
				vec![],
			),
		);
		let num = dec.let_(
			"num",
			IrType::INT,
			extern_op(
				Asn1Op::DecodeInt,
				vec![
					IrExpr::TupleGet {
						tuple: Box::new(el.clone()),
						index: 0,
					},
					IrExpr::TupleGet {
						tuple: Box::new(el),
						index: 2,
					},
				],
			),
		);
		let mut arms: Vec<_> = vals
			.iter()
			.map(|(v, m)| {
				(
					IrPattern::Const(IrConst::Int(*m)),
					Block::ret(IrExpr::Construct {
						ty: cx.id,
						kind: ConstructKind::Variant((*v).clone(), vec![]),
					}),
				)
			})
			.collect();
		let mut err_blk = dec.sub();
		err_blk.fail(CodecError::Runtime {
			name: "UnknownEnumValue",
			fields: vec![("value", num.clone())],
			context: Some(format!("{name} has unknown enum value")),
		});
		arms.push((IrPattern::Wildcard, err_blk.finish_unit()));
		let ret = dec.let_(
			"val",
			IrType::Pds(cx.id),
			Op::Match {
				scrutinee: num,
				arms,
			},
		);
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
