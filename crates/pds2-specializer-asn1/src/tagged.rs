use anyhow::{Context as _, Result, anyhow};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::specializer::{
	AstHir, CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, VALUE,
};
use pds2_core::struct_ir::{StructEnv, StructIr, StructLowering, Type};

use crate::{Asn1Codec, Rules};
use crate::code::{Body, asn1, check, tlv_functions};
use crate::tags::{own, value};

#[derive(Clone, Copy)]
pub struct Tagged {
	pub explicit: bool,
}

impl AstHir for Tagged {}

impl StructLowering for Tagged {
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		if let Some(types) = env.types {
			own(types, env.id)?.context("a tagged type has a tag")?;
		}
		let inner = value(env.native)?.target;
		Ok(
			StructIr::alias(Type::ref_fixed(inner, Some(Ident::new(VALUE))))
				.with_supports_view(false),
		)
	}
}

pds2_core::delegate_layout_ir!(Tagged);
pds2_core::delegate_value_model_ir!(Tagged);
pds2_core::delegate_lean_struct_ir!(Tagged);
pds2_core::delegate_rust_struct_ir!(Tagged);

impl<R: RustRepr, C: Asn1Codec + RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Tagged {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>(), C::RULES)
	}
}

impl Tagged {
	fn codec_functions(&self, ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
		check(ctx)?;
		let own = own(ctx.core.types, ctx.core.id)?.context("a tagged type has a tag")?;
		let inner = value(ctx.core.native)?;
		let t = inner.target;
		let names = ctx.core.names;
		let body = match self.explicit {
			true => Body {
				ser: quote!($(names.serialize(t))(_0, output)),
				de: quote! {
					$(asn1())::constructed(constructed)?;
					$(ctx.deserialize_call(inner))
				},
				size: quote!($(names.size_of(t))(_0)),
			},
			false => {
				let guard = match names.guarded(t) {
					true => quote!($(rust::import("crate::pds", "stack"))::check()?;),
					false => quote!(),
				};
				Body {
					ser: quote! {
						$(&guard)
						$(names.codec_fn(t, "serialize_content", None))(_0, output)
					},
					de: quote! {
						$(&guard)
						$(names.codec_fn(t, "deserialize_content", None))(input, constructed)
					},
					size: quote!($(names.codec_fn(t, "content_size", None))(_0)),
				}
			}
		};
		Ok(tlv_functions(ctx, rules_of, own, body))
	}
}

impl pds2_core::codec::CodecLowering for Tagged {
	fn lower(&self, cx: &pds2_core::codec::LoweringCx) -> Result<pds2_core::codec::CodecIr> {
		use pds2_core::codec::{ConstructKind, IrExpr, IrType, MirScope, Op};
		use crate::wire::{Asn1Op, extern_op};

		let der = cx.codec == "der";
		let name = cx.name(cx.id);
		let own = own(cx.types, cx.id)?.context("a tagged type has a tag")?;
		let inner = value(cx.native)?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		let mut cap = enc.sub();
		cx.encode_use(
			&mut cap,
			inner,
			IrExpr::Unwrap(Box::new(IrExpr::SelfVal)),
			&enc_scope,
		)?;
		let inner_bytes = enc.let_(
			"inner",
			IrType::Bytes,
			Op::CaptureEncode {
				wire: pds2_core::specializer::Wire::Bytes,
				body: cap.finish_unit(),
			},
		);
		if self.explicit {
			enc.do_(extern_op(Asn1Op::PutTlv { own }, vec![inner_bytes]));
		} else {
			enc.do_(extern_op(Asn1Op::RetagEncode { own }, vec![inner_bytes]));
		}

		let dec_scope = MirScope::empty();
		let mut dec = cx.block();
		let buf = if self.explicit {
			let el = dec.let_(
				"el",
				IrType::Tuple(vec![IrType::Bytes, IrType::Bytes, IrType::Bool]),
				extern_op(
					Asn1Op::ExpectTlv {
						own,
						der,
						constructed: Some(true),
						name: name.clone(),
					},
					vec![],
				),
			);
			IrExpr::TupleGet {
				tuple: Box::new(el),
				index: 0,
			}
		} else {
			let inner_own = crate::tags::own(cx.types, inner.target)?.ok_or_else(|| {
				anyhow!("{} has no tag of its own to replace", cx.name(inner.target))
			})?;
			dec.let_(
				"retagged",
				IrType::Bytes,
				extern_op(
					Asn1Op::RetagDecode {
						own,
						inner_own,
						der,
						name: name.clone(),
					},
					vec![],
				),
			)
		};
		let mut sub = dec.sub();
		let val = cx.decode_use(&mut sub, "val", inner, &dec_scope)?;
		sub.do_(extern_op(Asn1Op::CheckDone { name }, vec![]));
		let decoded = dec.let_(
			"decoded",
			IrType::Tuple(vec![IrType::Pds(inner.target), IrType::INT]),
			Op::DecodeFrom {
				wire: pds2_core::specializer::Wire::Bytes,
				buf,
				body: sub.finish(val),
			},
		);
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Wrap(Box::new(IrExpr::TupleGet {
				tuple: Box::new(decoded),
				index: 0,
			})),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}
