use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use crate::natives::sized_count;
use crate::union::{self, TagView, UnionView};
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::generator::common::local;
use pds2_core::generator::layout;
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap};
use pds2_core::specializer::eval::{Scope, Target, Val, const_eq};
use pds2_core::specializer::expr::{Elaborator, ValueModel, describe};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, Embed, FunctionCodegen, LowerCx, Members, TsCx,
	NativeLayout, StructCodegen,
	SlotVisitor, ViewPolicy, RustRepr, RustCx, RustCodecCx, RustWireCodec, TsCodecCx, TsDefault, TsWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input};

pub struct Container;

pub struct ContainerField<'a> {
	pub name: &'a Ident,
	pub ty: &'a mir::Type,
	pub load_from: Option<&'a Expr>,
}

pub fn view(native: &mir::NativeType) -> Option<Vec<ContainerField<'_>>> {
	let (spec, _) = native.specializer.as_ref()?;
	if spec.as_str() != "container" {
		return None;
	}
	native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let load_from = match item.kind.as_str() {
				"field" => None,
				"virtual_field" => Some(item.arg("value")?),
				_ => return None,
			};
			Some(ContainerField {
				name,
				ty,
				load_from,
			})
		})
		.collect()
}

pub fn is_container(types: &TypeMap, id: TypeId) -> bool {
	matches!(&types[id].kind, TypeKind::Native(n) if view(n).is_some())
}

impl AstHir for Container {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ctx.body
			.iter()
			.map(|f| {
				let name = f.expect_name()?;
				if f.kind.as_str() == "virtual_field" {
					ensure!(
						!matches!(
							f.args.get(&Ident::new("value")),
							Some(hir::Expr::Const(_)) | None
						),
						"virtual_field {name:?} needs a `value` computed from the container"
					);
				}
				let ty =
					f.ty.clone()
						.ok_or_else(|| anyhow!("field {name:?} has no type"))?;
				Ok((name.clone(), ty))
			})
			.collect()
	}
}

impl ValueModel for Container {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::Record(given) = value else {
			bail!(
				"{} is written as a record `(field: value, ...)`",
				cx.name(id)
			);
		};
		let fields = view(native).ok_or_else(|| anyhow!("malformed container"))?;
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		for (n, _) in given {
			ensure!(
				stored.iter().any(|f| f.name == n),
				"{} has no stored field {n:?}",
				cx.name(id)
			);
		}
		let mut out = Vec::new();
		for f in stored {
			let e = match given.iter().find(|(n, _)| n == f.name) {
				Some((_, e)) => cx
					.coerce(e.clone(), f.ty.target)
					.with_context(|| format!("field {:?}", f.name))?,
				None if cx.types.is_void(f.ty.target) => {
					cx.build(f.ty.target, &Expr::Record(vec![]))?
				}
				None => bail!("{} needs field {:?}", cx.name(id), f.name),
			};
			out.push((f.name.clone(), e));
		}
		Ok(Construction::Record(out))
	}
	fn field(&self, cx: &Elaborator, v: &Val, name: &Ident) -> Result<Expr> {
		let fields = view(v.native).ok_or_else(|| anyhow!("malformed container"))?;
		let f = fields
			.iter()
			.find(|f| f.name == name)
			.ok_or_else(|| anyhow!("{} has no field {name:?}", cx.name(v.id)))?;
		match f.load_from {
			Some(from) => cx.typed(cx.eval(from, &v.scope())?, f.ty.target),
			None => record_of(v.c)?
				.iter()
				.find(|(n, _)| n == name)
				.map(|(_, e)| e.clone())
				.ok_or_else(|| anyhow!("{} value lacks field {name:?}", cx.name(v.id))),
		}
	}
}

impl Encoder for Container {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		view(native)
			.into_iter()
			.flatten()
			.map(|f| cx.min_size(f.ty.target))
			.fold(0, usize::saturating_add)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let fields = view(v.native).ok_or_else(|| anyhow!("malformed container"))?;
		let scope = v.scope();
		for f in &fields {
			ValueModel::field(self, cx.elab, v, f.name)
				.and_then(|value| cx.encode_use(f.ty, &value, &scope, out))
				.with_context(|| format!("field {:?}", f.name))?;
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let fields = view(t.native).ok_or_else(|| anyhow!("malformed container"))?;
		let mut read: Vec<(Ident, Expr)> = Vec::new();
		for f in &fields {
			let scope = Scope {
				fields: &read,
				..t.scope()
			};
			let value = cx
				.decode_use(f.ty, &scope, input)
				.with_context(|| format!("field {:?}", f.name))?;
			read.push((f.name.clone(), value));
		}
		let scope = Scope {
			fields: &read,
			..t.scope()
		};
		for f in &fields {
			let Some(from) = f.load_from else {
				continue;
			};
			let expected = cx
				.typed(cx.eval(from, &scope)?, f.ty.target)
				.with_context(|| format!("virtual field {:?}", f.name))?;
			let (_, got) = read
				.iter()
				.find(|(n, _)| n == f.name)
				.expect("every field was read");
			ensure!(
				const_eq(got, &expected),
				"virtual field {:?} reads {}, but its value source gives {}",
				f.name,
				describe(got),
				describe(&expected)
			);
		}
		let stored = read
			.iter()
			.filter(|(n, _)| fields.iter().any(|f| f.name == n && f.load_from.is_none()))
			.cloned()
			.collect();
		Ok(Construction::Record(stored))
	}
}

fn record_of(c: &Construction) -> Result<&[(Ident, Expr)]> {
	match c {
		Construction::Record(fields) => Ok(fields),
		c => bail!("container is constructed from a record, got {c:?}"),
	}
}

impl NativeLayout for Container {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		for f in view(native).into_iter().flatten() {
			if f.load_from.is_none() {
				v.slot(f.name, f.ty.target, Embed::Boxable(BoxCost::High));
			}
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		Members {
			fields: view(native)
				.into_iter()
				.flatten()
				.filter(|f| f.load_from.is_none())
				.map(|f| f.name.clone())
				.collect(),
			..Default::default()
		}
	}
}

// For a container field that is an external-tag union, a debug-build check that
// the union variant agrees with the tag field it is keyed on.
fn assert_tag_arg<'a>(
	types: &'a TypeMap,
	siblings: &[ContainerField],
	field: &'a ContainerField,
) -> Option<&'a Expr> {
	if field.load_from.is_some() {
		return None;
	}
	let Some(UnionView {
		tag: TagView::External(tagref),
		arms,
		default,
		..
	}) = union::view_of(types, field.ty.target)
	else {
		return None;
	};
	if arms.is_empty() && default.is_none() {
		return None;
	}
	let Some(FieldRefSegment::Arg(tag_param)) = tagref.0.first().map(|i| &i.segment) else {
		return None;
	};
	let (_, val) = field.ty.args.iter().find(|(n, _)| n == tag_param)?;
	// The tag must be readable from `_0` alone. A tag that is itself a
	// closure-converted param (threaded only at deserialize time, e.g. a
	// bitflags field passed down through an array) is not available in
	// serialize, so skip the check there.
	readable_in_serialize(siblings, val).then_some(val)
}

fn readable_in_serialize(siblings: &[ContainerField], val: &Expr) -> bool {
	let mut readable = true;
	val.walk(&mut |e| {
		let Expr::Field(f) = e else {
			return;
		};
		match f.0.first().map(|i| &i.segment) {
			Some(FieldRefSegment::Arg(_)) => readable = false,
			Some(FieldRefSegment::Down { to, .. })
				if siblings
					.iter()
					.any(|s| s.name == to && s.load_from.is_some()) =>
			{
				readable = false
			}
			_ => {}
		}
	});
	readable
}

fn count_check_arg<'a>(
	types: &'a TypeMap,
	siblings: &[ContainerField],
	field: &'a ContainerField,
) -> Option<&'a Expr> {
	if field.load_from.is_some() {
		return None;
	}
	sized_count(types, field.ty).filter(|val| readable_in_serialize(siblings, val))
}

impl<R: RustRepr> StructCodegen<Rust, R> for Container {
	fn nominal(&self) -> bool {
		true
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
		let parts = fields
			.iter()
			.filter(|f| f.load_from.is_none())
			.map(|f| {
				let name = ctx.core.field(f.name.as_str());
				let v = ctx.core.slot_new(
					f.name,
					quote!($(ctx.core.names.into_view_fn(f.ty.target))(&mut _0.$(&name))),
				);
				layout::field(&name, v)
			})
			.collect();
		Ok(Some(
			ctx.into_view_fn(layout::record(ctx.into_path(), parts)),
		))
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let mut parts = Vec::new();
		for (n, e) in record_of(c)? {
			let value = cx.names.slot_new(id, n, (cx.lower)(e)?);
			parts.push(layout::field(&cx.names.field(id, n.as_str()), value));
		}
		Ok(layout::record(cx.names.ty(id), parts))
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Container {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl Container {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
		let names = ctx.core.names;
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		let fname = |f: &ContainerField| ctx.core.field(f.name.as_str());
		let view_fields = stored
			.iter()
			.map(|f| {
				let v = ctx.core.slot_new(
					f.name,
					quote!($(names.view_fn(f.ty.target))(&_0.$(fname(f)))),
				);
				layout::field(&fname(f), v)
			})
			.collect();
		let decls = fields.iter().map(|field| match field.load_from {
			None => quote!(pub $(fname(field)): $(ctx.core.slot_ty(field.name, field.ty.target)),),
			Some(_) => quote!($(format!("// {} - virtual field", field.name.as_str()))),
		});
		Ok(quote! {
			$((ctx.code.args_struct)())

			$(ctx.derive())
			pub struct $(ctx.nominal()) $(layout::block(decls.collect()))

			$(if ctx.converts =>
				pub fn view<'i>(_0: &'i $(ctx.owned_this())) -> Ty<'i> {
					$(layout::record(quote!(Ty), view_fields))
				}
			)
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
		let min = match ctx.wire.bit_sized() {
			false => <Encoding>::new(ctx.core.elab).min_size(ctx.core.id),
			true => 0,
		};
		let expect = (min > 0).then(|| quote!(input.expect($(min.to_string()))?;));
		let names = ctx.core.names;
		let (_, poutput, presult) = ctx.io();
		let (poutput, presult) = (&poutput, &presult);
		let lt = &ctx.lt();
		let this = &ctx.this();
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		let fname = |f: &ContainerField| ctx.core.field(f.name.as_str());
		let assert_tag_call = |field: &ContainerField| -> rust::Tokens {
			let Some(val) = assert_tag_arg(ctx.core.types, &fields, field) else {
				return quote!();
			};
			let call = layout::call(
				names.item(field.ty.target, "debug_assert_tag"),
				vec![quote!(&_0.$(fname(field))), (ctx.code.read)(val, false)],
			);
			quote!($call;)
		};
		let check_count_call = |field: &ContainerField| -> rust::Tokens {
			let Some(val) = count_check_arg(ctx.core.types, &fields, field) else {
				return quote!();
			};
			let call = layout::call(
				names.item(field.ty.target, "check_count"),
				vec![quote!(&_0.$(fname(field))), (ctx.code.read)(val, false)],
			);
			quote!($call?;)
		};
		let value_of = |field: &ContainerField| -> rust::Tokens {
			match field.load_from {
				None => quote!(&_0.$(fname(field))),
				Some(from) => (ctx.code.read)(from, false),
			}
		};
		let serialize = fields.iter().map(|field| {
			let call = layout::call(
				names.serialize(field.ty.target),
				vec![value_of(field), quote!(output)],
			);
			layout::lines([
				assert_tag_call(field),
				check_count_call(field),
				quote!($call?;),
			])
		});
		let deserialize = fields.iter().map(|field| {
			let name = local(field.name);
			let flat = ctx.deserialize_call(field.ty);
			match layout::width(&flat) {
				Some(w) if layout::TAB + "let  = ?;".len() + name.len() + w <= 100 => {
					quote!(let $name = $flat?;)
				}
				Some(w) if 2 * layout::TAB + w + "?;".len() <= 100 => {
					layout::assign(quote!(let $name), quote!($flat?), 1, quote!(;))
				}
				_ => quote!(let $name = $(ctx.deserialize_at(field.ty, 100))?;),
			}
		});
		let checks = fields.iter().filter_map(|field| {
			let from = field.load_from?;
			let cond = quote!($(local(field.name)) == $((ctx.operand)(from, true)));
			let message = quoted(format!(
				"virtual field {} does not match its value source",
				field.name.as_str()
			));
			Some(quote!($(layout::call(quote!(debug_assert!), vec![cond, quote!($message)]));))
		});
		let built = layout::record(
			quote!(Ty),
			stored
				.iter()
				.map(|f| layout::field(&fname(f), ctx.core.slot_new(f.name, quote!($(local(f.name))))))
				.collect(),
		);
		let sizes: Vec<rust::Tokens> = fields
			.iter()
			.map(|field| {
				let mut args = vec![value_of(field)];
				if names.sized_in_context(field.ty.target) {
					args.push(quote!(context));
				}
				layout::call(names.size_of(field.ty.target), args)
			})
			.collect();
		let size = if sizes.is_empty() {
			quote!(0)
		} else {
			layout::binary(sizes, "+", 100 - layout::TAB, quote!())
		};
		Ok(quote! {
			pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(for s in serialize join($['\r']) => $s)
				Ok(())
			}

			pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$(ctx.de_params(quote!(input: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
				$expect
				$(for d in deserialize join($['\r']) => $d)
				$(for c in checks join($['\r']) => $c)
				Ok($built)
			}

			pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Container {
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let mut parts = Vec::new();
		for (n, e) in record_of(c)? {
			parts.push(layout::field(
				&cx.names.field(id, n.as_str()),
				(cx.lower)(e)?,
			));
		}
		Ok(layout::record(quote!(), parts))
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Container {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Container {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
		let names = ctx.core.names;
		let fname = |f: &ContainerField| ctx.core.field(f.name.as_str());
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(layout::block(stored.iter().map(|f| quote!($(fname(f)): $(names.ty(f.ty.target));)).collect()));
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("PdsError");
		let pequal = &ctx.core.runtime("equal");
		let fname = |f: &ContainerField| ctx.core.field(f.name.as_str());
		let assert_tag_call = |field: &ContainerField| -> js::Tokens {
			let Some(val) = assert_tag_arg(ctx.core.types, &fields, field) else {
				return quote!();
			};
			let call = layout::call(
				names.item(field.ty.target, "assert_tag"),
				vec![quote!(_0.$(fname(field))), (ctx.code.read)(val, false)],
			);
			quote!($call;)
		};
		let check_count_call = |field: &ContainerField| -> js::Tokens {
			let Some(val) = count_check_arg(ctx.core.types, &fields, field) else {
				return quote!();
			};
			let call = layout::call(
				names.item(field.ty.target, "check_count"),
				vec![quote!(_0.$(fname(field))), (ctx.code.read)(val, false)],
			);
			quote!($call;)
		};
		let value_of = |field: &ContainerField| -> js::Tokens {
			match field.load_from {
				None => quote!(_0.$(fname(field))),
				Some(from) => (ctx.code.read)(from, false),
			}
		};
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		let serialize = fields.iter().map(|f| {
			let call = layout::call(
				names.serialize(f.ty.target),
				vec![value_of(f), quote!(output)],
			);
			layout::lines([assert_tag_call(f), check_count_call(f), quote!($call;)])
		});
		let checks = fields.iter().filter_map(|f| {
			let from = f.load_from?;
			let message = quoted(format!(
				"virtual field {} does not match its value source",
				f.name.as_str()
			));
			let error = layout::call(
				quote!(new $perror),
				vec![quote!("InvalidValue"), quote!($message)],
			);
			Some(quote! {
				if (!$pequal($(local(f.name)), $((ctx.code.read)(from, true)))) {
					throw $error;
				}
			})
		});
		let built = layout::record(
			quote!(),
			stored
				.iter()
				.map(|f| layout::field(&fname(f), quote!($(local(f.name)))))
				.collect(),
		);
		let sizes: Vec<js::Tokens> = fields
			.iter()
			.map(|f| {
				let mut args = vec![value_of(f)];
				if names.sized_in_context(f.ty.target) {
					args.push(quote!(context));
				}
				layout::call(names.size_of(f.ty.target), args)
			})
			.collect();
		let size = if sizes.is_empty() {
			quote!(0;)
		} else {
			layout::fill(sizes, "+", layout::TS_TAB + 7, 1, quote!(;))
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(for s in serialize join($['\r']) => $s)
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$(for f in fields.iter() join($['\r']) =>
					const $(local(f.name)) = $(ctx.deserialize_call(f.ty));
				)
				$(for c in checks join($['\r']) => $c)
				return $built;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				return $size
			}
		})
	}
}
