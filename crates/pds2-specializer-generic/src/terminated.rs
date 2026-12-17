use anyhow::{Context as _, Result, anyhow, ensure};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use pds2_core::ast::Ident;
use pds2_core::generator::layout::Layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir;
use pds2_core::specializer::eval::{Args, Target, Val, const_eq};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::reflect::{list_of, use_of};
use pds2_core::specializer::{
	AstHir, CodecCx, Embed, FunctionCodegen, LowerCx, Names, StructCodegen, NativeCx, RustCodecCx, RustWireCodec,
	NativeLayout, SlotVisitor, VALUE, ViewPolicy, construct_vec, into_view_vec, list_value, vec_of_value, view_vec,
	visit_specialization, RustRepr, RustCx,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

impl ValueModel for Terminated {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &mir::Expr,
	) -> Result<mir::Construction> {
		list_value(cx, id, native, value)
	}
}

pub struct Terminated;

impl NativeLayout for Terminated {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		visit_specialization(native, VALUE, Embed::Indirect, v);
	}
}

pub fn terminator<L: Lang>(core: &NativeCx<L>) -> Result<(TypeId, Tokens<L>)> {
	let end = core
		.native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "end")
		.map(|(_, e)| e)
		.ok_or_else(|| {
			anyhow!("terminated array needs `end`, declared as `argument(end) => <type>`")
		})?;
	let ty = end.ty().ok_or_else(|| {
		anyhow!("terminator `end` has no type, declare `argument(end) => <type>`")
	})?;
	Ok((ty, (core.lower)(end, false)?))
}

impl<R: RustRepr> StructCodegen<Rust, R> for Terminated {
	fn inline_ty(
		&self,
		_id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		vec_of_value(native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &mir::Construction,
	) -> Result<rust::Tokens> {
		construct_vec(cx, c)
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn view_take(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn view_heap(&self, _native: &mir::NativeType) -> bool {
		true
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		let value = ctx
			.core
			.specialization("Value")
			.context("terminated array value")?;
		Ok(Some(into_view_vec(ctx, value)))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Terminated {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Terminated {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let value = ctx
			.core
			.specialization("Value")
			.context("terminated array value")?;
		let ty = vec_of_value(ctx.core.native, ctx.core.names).context("terminated array type")?;
		terminator(&ctx.core)?;
		let this = &ctx.this();
		Ok(quote! {
			$((ctx.code.args_struct)())

			pub type $this = $ty;

			$(if ctx.converts => $(view_vec(ctx, value)))
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let value_use = ctx
			.core
			.specialization_use("Value")
			.context("terminated array value")?;
		let value = value_use.target;
		let (end_ty, end) = terminator(&ctx.core)?;
		let end = &if Rust::text(&end).contains(' ') {
			quote!(($end))
		} else {
			end
		};
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let lt = &ctx.lt();
		let this = &ctx.this();
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				for e in _0.iter() {
					$(ctx.core.names.serialize(value))(e, output)?;
				}
				$(ctx.core.names.serialize(end_ty))(&$end, output)
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				let mut out = Vec::new();
				loop {
					let at = input.offset();
					if $(ctx.core.names.deserialize(end_ty))(input)? == $end {
						return Ok(out);
					}
					input.rewind(at);
					out.push($(ctx.deserialize_call(value_use))?);
				}
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				let mut n = $(ctx.core.names.sized(end_ty, quote!(&$end)));
				for e in _0.iter() {
					n += $(ctx.core.names.sized(value, quote!(e)));
				}
				n
			}
		})
	}
}

impl AstHir for Terminated {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(
			ctx.body.is_empty(),
			"terminated array does not accept a body, got {:?}",
			ctx.body
		);
		ensure!(
			ctx.args.iter().any(|(n, _)| n.as_str() == "end"),
			"terminated array needs an `end:` argument"
		);
		Ok(vec![])
	}
}

fn end_of(native: &mir::NativeType) -> Result<&mir::Expr> {
	native
		.ref_args
		.iter()
		.find(|(n, _)| n.as_str() == "end")
		.map(|(_, e)| e)
		.ok_or_else(|| anyhow!("terminated array without `end`"))
}

impl Encoder for Terminated {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		pds2_core::specializer::specialization_use(native, "End")
			.map_or(0, |e| cx.min_size(e.target))
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let end = cx.eval(end_of(v.native)?, &v.scope())?;
		let mut terminator = Vec::new();
		cx.encode(&end, &Args::new(), &mut terminator)
			.context("end")?;
		let value = use_of(v.native, VALUE)?;
		for (i, item) in list_of(v.c)?.iter().enumerate() {
			let mut buf = Vec::new();
			cx.encode_use(value, item, &v.scope(), &mut buf)
				.with_context(|| format!("item {i}"))?;
			ensure!(
				!buf.starts_with(&terminator),
				"item {i} starts with the terminator {terminator:?}, reading would stop there"
			);
			out.extend(buf);
		}
		out.extend(terminator);
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<mir::Construction> {
		let end = cx.eval(end_of(t.native)?, &t.scope())?;
		let end_ty = end
			.ty()
			.ok_or_else(|| anyhow!("terminator `end` has no type"))?;
		let value = use_of(t.native, VALUE)?;
		let mut items = Vec::new();
		loop {
			let at = input.offset();
			let next = cx.decode(end_ty, &Args::new(), input).context("end")?;
			if const_eq(&next, &end) {
				return Ok(mir::Construction::List(items));
			}
			input.rewind(at);
			let item = cx
				.decode_use(value, &t.scope(), input)
				.with_context(|| format!("item {}", items.len()))?;
			items.push(item);
		}
	}
}
