use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds2_core::ast::{BinOp, FieldRefSegment, Ident};
use pds2_core::codec::builder::eq;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrExpr, IrType, LoweringCx, MirScope,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::generator::common::scalar_of;
use pds2_core::mir::{self, Construction, Expr, FieldItem, TypeKind, TypeMap};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{AstHir, BoxCost, Scalar, ViewPolicy};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct Container;

pub struct ContainerField<'a> {
	pub name: &'a Ident,
	pub ty: &'a mir::Type,
	pub load_from: Option<&'a Expr>,
	pub computed: Option<&'a Expr>,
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
				"field" | "computed_field" => None,
				"virtual_field" => Some(item.arg("value")?),
				_ => return None,
			};
			Some(ContainerField {
				name,
				ty,
				load_from,
				computed: match item.kind.as_str() {
					"computed_field" => Some(item.arg("value")?),
					_ => None,
				},
			})
		})
		.collect()
}

pub fn is_container(types: &TypeMap, id: TypeId) -> bool {
	matches!(&types[id].kind, TypeKind::Native(n) if view(n).is_some())
}

fn downs(f: &mir::Field) -> Option<Vec<&Ident>> {
	f.0.iter()
		.map(|i| match &i.segment {
			FieldRefSegment::Down { to, .. } => Some(to),
			_ => None,
		})
		.collect()
}

fn written_from(e: &Expr, fields: &[ContainerField]) -> Result<Expr> {
	let sub = |e: &Expr| written_from(e, fields).map(Box::new);
	Ok(match e {
		Expr::Field(f) => {
			let virt = f.0.first().and_then(|i| match &i.segment {
				FieldRefSegment::Down { to, .. } => fields
					.iter()
					.find(|s| s.name == to)
					.and_then(|s| s.load_from),
				_ => None,
			});
			match virt {
				Some(from) => {
					ensure!(f.0.len() == 1, "{f:?} reads a part of a virtual field");
					from.clone()
				}
				None => e.clone(),
			}
		}
		Expr::Construct(_, Construction::Literal(_)) => e.clone(),
		Expr::Cast(e, to) => Expr::Cast(sub(e)?, *to),
		Expr::Binary(op, a, b) => Expr::Binary(*op, sub(a)?, sub(b)?),
		Expr::Compare(op, a, b, ty) => Expr::Compare(*op, sub(a)?, sub(b)?, *ty),
		_ => bail!("a computed field takes references, numbers and arithmetic"),
	})
}

fn computed_parts(
	types: &TypeMap,
	fields: &[ContainerField],
	path: &mut Vec<FieldItem>,
	value: &Expr,
	out: &mut Vec<(Expr, Expr)>,
) -> Result<()> {
	if let Expr::Construct(id, Construction::Record(parts)) = value {
		for (name, part) in parts {
			let to = part
				.ty()
				.ok_or_else(|| anyhow!("{name:?} has no type"))?;
			path.push(FieldItem {
				from: (*id).into(),
				segment: FieldRefSegment::Down {
					to: name.clone(),
					ignore_delegation: false,
				},
				to: to.into(),
				local: false.into(),
			});
			computed_parts(types, fields, path, part, out)
				.with_context(|| format!("{name:?}"))?;
			path.pop();
		}
		return Ok(());
	}
	let ty = value.ty().ok_or_else(|| anyhow!("value has no type"))?;
	ensure!(
		scalar_of(types, ty).is_some_and(|s| s.is_number() || s == Scalar::Bool),
		"a computed field is a number, a bool or a record of them"
	);
	let written = written_from(value, fields)?;
	let stored = mir::Field(path.clone());
	if let Expr::Field(f) = &written
		&& downs(f).is_some_and(|f| Some(f) == downs(&stored))
	{
		return Ok(());
	}
	out.push((written, Expr::Field(stored)));
	Ok(())
}

fn computed_checks(
	types: &TypeMap,
	holder: TypeId,
	fields: &[ContainerField],
) -> Result<Vec<(Ident, Expr, Expr)>> {
	let mut out = Vec::new();
	for (idx, f) in fields.iter().enumerate() {
		let Some(value) = f.computed else {
			continue;
		};
		let mut late = None;
		value.walk(&mut |e| {
			if let Expr::Field(r) = e
				&& let Some(FieldRefSegment::Down { to, .. }) = r.0.first().map(|i| &i.segment)
				&& !fields[..idx].iter().any(|s| s.name == to)
			{
				late = Some(to.clone());
			}
		});
		if let Some(late) = late {
			bail!(
				"computed field {:?} uses {late:?}, which is not read before it",
				f.name
			);
		}
		let mut path = vec![FieldItem {
			from: holder.into(),
			segment: FieldRefSegment::Down {
				to: f.name.clone(),
				ignore_delegation: false,
			},
			to: f.ty.target.into(),
			local: false.into(),
		}];
		let mut parts = Vec::new();
		computed_parts(types, fields, &mut path, value, &mut parts)
			.with_context(|| format!("computed field {:?}", f.name))?;
		out.extend(parts.into_iter().map(|(a, b)| (f.name.clone(), a, b)));
	}
	Ok(out)
}

fn uses_argument(e: &Expr) -> bool {
	let mut used = false;
	e.walk(&mut |e| {
		if let Expr::Field(f) = e
			&& matches!(
				f.0.first().map(|i| &i.segment),
				Some(FieldRefSegment::Arg(_))
			) {
			used = true;
		}
	});
	used
}

fn uses_computed(e: &Expr, fields: &[ContainerField]) -> bool {
	let mut used = false;
	e.walk(&mut |e| {
		if let Expr::Field(r) = e
			&& let Some(FieldRefSegment::Down { to, .. }) = r.0.first().map(|i| &i.segment)
		{
			used |= fields.iter().any(|f| f.name == to && f.computed.is_some());
		}
	});
	used
}

fn encode_checks(
	types: &TypeMap,
	holder: TypeId,
	fields: &[ContainerField],
) -> Result<Vec<Expr>> {
	Ok(computed_checks(types, holder, fields)?
		.into_iter()
		.filter(|(_, written, _)| !uses_argument(written))
		.map(|(_, written, stored)| {
			Expr::Compare(
				BinOp::Ne,
				Box::new(stored),
				Box::new(written),
				TypeId::default(),
			)
		})
		.collect())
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

impl StructLowering for Container {
	fn is_nominal(&self) -> bool {
		true
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let fields = view(env.native).ok_or_else(|| anyhow!("malformed container"))?;
		if let Some(types) = env.types {
			computed_checks(types, TypeId::default(), &fields)?;
		}
		let defs = fields
			.into_iter()
			.map(|f| match f.load_from {
				Some(_) => Field::comment(f.name.clone()),
				None => Field::named(
					f.name.clone(),
					Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::High),
				),
			})
			.collect();
		Ok(StructIr::nominal(Type::product(defs)))
	}
	fn lower_field(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let fields = view(native).ok_or_else(|| anyhow!("malformed container"))?;
		let f = fields
			.iter()
			.find(|f| f.name == name)
			.ok_or_else(|| anyhow!("{} has no field {name:?}", cx.name(id)))?;
		match f.load_from {
			Some(from) => {
				let mut sub = scope.clone();
				sub.self_val = Some((id, base));
				let val = cx.lower_mir(from, &sub)?;
				Ok(IrExpr::Coerce {
					val: Box::new(val),
					ty: f.ty.target,
				})
			}
			None => Ok(IrExpr::RecordField {
				base: Box::new(base),
				field: name.clone(),
			}),
		}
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
}

impl CodecLowering for Container {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let fields = view(cx.native).ok_or_else(|| anyhow!("malformed container"))?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		for (name, written, stored) in computed_checks(cx.types, cx.id, &fields)? {
			let got = cx.lower_mir(&stored, &enc_scope)?;
			let expected = cx.lower_mir(&written, &enc_scope)?;
			enc.guard(
				eq(got.clone(), expected.clone()),
				CodecError::VirtualFieldMismatch {
					field: name,
					got: Box::new(got),
					expected: Box::new(expected),
				},
			);
		}
		for f in fields.iter().filter(|f| f.computed.is_none()) {
			let val = cx
				.lower_field(cx.id, IrExpr::SelfVal, f.name, &enc_scope)
				.with_context(|| format!("field {:?}", f.name))?;
			cx.encode_use(&mut enc, f.ty, val, &enc_scope)
				.with_context(|| format!("field {:?}", f.name))?;
		}

		let mut dec = cx.block();
		let mut read: Vec<(Ident, IrExpr)> = Vec::new();
		for f in &fields {
			let scope = MirScope::empty().with_fields(read.clone());
			if let Some(value) = f.computed {
				let val = cx
					.lower_mir(value, &scope)
					.with_context(|| format!("computed field {:?}", f.name))?;
				let val = dec.let_val(f.name.as_str(), IrType::Pds(f.ty.target), val);
				read.push((f.name.clone(), val));
				continue;
			}
			let val = cx
				.decode_use(&mut dec, f.name.as_str(), f.ty, &scope)
				.with_context(|| format!("field {:?}", f.name))?;
			read.push((f.name.clone(), val));
		}
		let full_scope = MirScope::empty().with_fields(read.clone());
		for f in &fields {
			let Some(from) = f.load_from else {
				continue;
			};
			let expected = IrExpr::Coerce {
				val: Box::new(
					cx.lower_mir(from, &full_scope)
						.with_context(|| format!("virtual field {:?}", f.name))?,
				),
				ty: f.ty.target,
			};
			let (_, got) = read
				.iter()
				.find(|(n, _)| n == f.name)
				.expect("every field was read");
			dec.guard(
				eq(got.clone(), expected.clone()),
				CodecError::VirtualFieldMismatch {
					field: f.name.clone(),
					got: Box::new(got.clone()),
					expected: Box::new(expected),
				},
			);
		}
		let stored: Vec<(Ident, IrExpr)> = read
			.into_iter()
			.filter(|(n, _)| fields.iter().any(|f| f.name == n && f.load_from.is_none()))
			.collect();
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(stored),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

#[cfg(prefer_ir)]
pds2_core::delegate_rust_codec_ir!(Container);
#[cfg(prefer_ir)]
pds2_core::delegate_ts_codec_ir!(Container);

#[cfg(not(prefer_ir))]
mod manual {
	use anyhow::{Result, anyhow};
	use genco::lang::{Rust, rust};
	use genco::prelude::*;
	use pds2_core::ast::FieldRefSegment;
	use pds2_core::codec::CodecRuntime;
	use pds2_core::generator::common::local;
	use pds2_core::generator::layout;
	use pds2_core::generator::rust::ahead;
	use pds2_core::lang::{JavaScript, js};
	use pds2_core::mir::{Expr, TypeMap};
	use pds2_core::specializer::{
		CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, TsCodecCx, TsCx,
		TsDefault, TsWireCodec,
	};

	use crate::natives::sized_count;
	use crate::union::{self, TagView, UnionView};

	use super::{Container, ContainerField, encode_checks, uses_computed, view};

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

	impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Container {
		fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
			self.codec_functions(&ctx.of_codec::<C, R>())
		}
	}

	impl Container {
		fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
			let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
			let min = match ctx.wire.bit_sized() {
				false => CodecRuntime::new(ctx.core.elab).min_size("bytes", ctx.core.id),
				true => 0,
			};
			let expect = (min > 0).then(|| quote!(input.expect($(min.to_string()))?;));
			let names = ctx.core.names;
			let (_, poutput, presult) = ctx.io();
			let (poutput, presult) = (&poutput, &presult);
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
			let on_wire: Vec<&ContainerField> =
				fields.iter().filter(|f| f.computed.is_none()).collect();
			let mismatches = encode_checks(ctx.core.types, ctx.core.id, &fields)?
				.iter()
				.map(|e| {
					let cond = (ctx.core.lower)(e, false)?;
					Ok(quote! {
						if $cond {
							return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "VirtualFieldMismatch")) {}).into());
						}
					})
				})
				.collect::<Result<Vec<rust::Tokens>>>()?;
			let serialize = on_wire.iter().map(|&field| {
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
			let computed = fields
				.iter()
				.map(|f| f.computed.map(|e| (ctx.core.lower)(e, true)).transpose())
				.collect::<Result<Vec<_>>>()?;
			let deserialize = fields.iter().zip(computed).map(|(field, computed)| {
				let name = local(field.name);
				if let Some(value) = computed {
					return layout::assign(quote!(let $name), value, 1, quote!(;));
				}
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
				let (got, expected) = (quote!($(local(field.name))), (ctx.operand)(from, true));
				if uses_computed(from, &fields) {
					return Some(quote! {
						if $got != $expected {
							return Err($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", "VirtualFieldMismatch")) {}).into());
						}
					});
				}
				let cond = quote!($got == $expected);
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
					.map(|f| {
						layout::field(
							&fname(f),
							ctx.core.slot_new(f.name, quote!($(local(f.name)))),
						)
					})
					.collect(),
			);
			let sizes: Vec<rust::Tokens> = on_wire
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
			let reserve = ahead::reserve(ctx);
			let estimate = ahead::estimated(ctx, ctx.core.id).then(|| {
				let size = ahead::sum(on_wire.iter().map(|f| match f.load_from {
					None => ahead::estimate(
							ctx,
							f.ty.target,
							quote!(&_0.$(fname(f))),
							quote!(_0.$(fname(f))),
						),
					Some(_) => ahead::Estimate {
						least: ahead::least_of(ctx, f.ty.target),
						more: vec![],
					},
				}));
				quote! {
					pub fn $(ctx.func(ahead::ESTIMATE))$(ctx.lt())(_0: &$this) -> usize {
						$(size.tokens())
					}
				}
			});
			let out_param = if on_wire.is_empty() {
				"_output"
			} else {
				"output"
			};
			let in_param = if on_wire.is_empty() && expect.is_none() {
				"_input"
			} else {
				"input"
			};
			Ok(quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &$this, $out_param: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					$(for m in mismatches join($['\r']) => $m)
					$reserve
					$(for s in serialize join($['\r']) => $s)
					Ok(())
				}

				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$(ctx.de_params(quote!($in_param: &mut $(ctx.input())))) -> $presult<$this>$(ctx.de_where()) {
					$expect
					$(for d in deserialize join($['\r']) => $d)
					$(for c in checks join($['\r']) => $c)
					Ok($built)
				}

				$estimate

				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$size
				}
			})
		}
	}

	impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Container {
		fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
			self.ts_codec_functions(&ctx.of_codec::<C>())
		}
	}

	impl Container {
		fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
			let fields = view(ctx.core.native).ok_or_else(|| anyhow!("malformed container"))?;
			let names = ctx.core.names;
			let pinput = &ctx.input();
			let poutput = &ctx.output();
			let perror = &ctx.core.runtime("errors");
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
			let on_wire: Vec<&ContainerField> =
				fields.iter().filter(|f| f.computed.is_none()).collect();
			let mismatches = encode_checks(ctx.core.types, ctx.core.id, &fields)?
				.iter()
				.map(|e| {
					let cond = (ctx.core.lower)(e, false)?;
					Ok(quote! {
						if ($cond) {
							throw new $perror.VirtualFieldMismatch.Error();
						}
					})
				})
				.collect::<Result<Vec<js::Tokens>>>()?;
			let reads = fields
				.iter()
				.map(|f| match f.computed {
					Some(e) => (ctx.core.lower)(e, true),
					None => Ok(ctx.deserialize_call(f.ty)),
				})
				.collect::<Result<Vec<_>>>()?;
			let serialize = on_wire.iter().map(|&f| {
				let call = layout::call(
					names.serialize(f.ty.target),
					vec![value_of(f), quote!(output)],
				);
				layout::lines([assert_tag_call(f), check_count_call(f), quote!($call;)])
			});
			let checks = fields.iter().filter_map(|f| {
				let from = f.load_from?;
				let error = quote!(new $perror.VirtualFieldMismatch.Error());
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
			let sizes: Vec<js::Tokens> = on_wire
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
					$(for m in mismatches join($['\r']) => $m)
					$(for s in serialize join($['\r']) => $s)
				}

				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
					$(for (f, read) in fields.iter().zip(reads) join($['\r']) =>
						const $(local(f.name)) = $read;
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
}
