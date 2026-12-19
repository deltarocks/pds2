use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::Tokens;
use genco::lang::{Rust, rust};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use pds2_core::ast::Ident;
use pds2_core::generator::common::scalar_of;
use pds2_core::generator::layout::{self, Layout};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::mir::{self, Construction, Expr, TypeKind, TypeMap, Value};
use pds2_core::specializer::eval::{Target, Val};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{
	AstHir, BoxCost, CodecCx, Embed, FunctionCodegen, LowerCx, Members, StructCodegen,
	TsCx, NativeLayout, Scalar, SlotVisitor, RustRepr, RustCx, RustCodecCx, RustWireCodec,
	TsCodecCx, TsDefault, TsWireCodec,
};
use pds2_specializer_bytes::{Encoder, Encoding, Input, write_varint};

pub struct Message;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wire {
	Varint = 0,
	I64 = 1,
	Len = 2,
	I32 = 5,
}

pub enum Label<'a> {
	Required,
	Implicit,
	Optional,
	Repeated,
	Oneof(&'a str),
}

#[derive(Clone, Copy)]
pub enum Zero {
	Scalar(Scalar),
	Enum(TypeId),
}

pub struct MessageField<'a> {
	pub name: &'a Ident,
	pub number: u32,
	pub label: Label<'a>,
	pub ty: &'a mir::Type,
}

fn is_message(native: &mir::NativeType) -> bool {
	matches!(&native.specializer, Some((s, _)) if s.as_str() == "message")
}

fn embedded_message(types: &TypeMap, u: &mir::Type) -> Option<(TypeId, Vec<TypeId>)> {
	let mut chain = vec![u.target];
	let mut id = u.target;
	while let TypeKind::Alias(t) = &types[id].kind {
		id = t.target;
		chain.push(id);
	}
	match &types[id].kind {
		TypeKind::Native(n) if is_message(n) => Some((id, chain)),
		_ => None,
	}
}

pub fn view(native: &mir::NativeType) -> Option<Vec<MessageField<'_>>> {
	if !is_message(native) {
		return None;
	}
	native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let number = match item.constant("number")? {
				Value::Signed(n) => u32::try_from(*n).ok()?,
				Value::Unsigned(n) => u32::try_from(*n).ok()?,
				_ => return None,
			};
			let label = match item.kind.as_str() {
				"field" => Label::Required,
				"implicit" => Label::Implicit,
				"optional" => Label::Optional,
				"repeated" => Label::Repeated,
				"oneof" => match item.constant("group")? {
					Value::String(g) => Label::Oneof(g),
					_ => return None,
				},
				_ => return None,
			};
			Some(MessageField {
				name,
				number,
				label,
				ty,
			})
		})
		.collect()
}

pub fn zero_of(types: &TypeMap, id: TypeId) -> Result<Zero> {
	if let Some(s) = scalar_of(types, id) {
		return Ok(Zero::Scalar(s));
	}
	let mut target = id;
	while let TypeKind::Alias(t) = &types[target].kind {
		target = t.target;
	}
	match &types[target].kind {
		TypeKind::Native(n) if crate::enumeration::view(n).is_some() => Ok(Zero::Enum(target)),
		_ => bail!(
			"{} has no zero value, an implicit field holds a scalar or an enum",
			types[id].name.readable_name()
		),
	}
}

pub fn zero(elab: &Elaborator, id: TypeId) -> Result<Expr> {
	let value = match zero_of(elab.types, id)? {
		Zero::Scalar(Scalar::Bool) => Value::Bool(false),
		Zero::Scalar(Scalar::String) => Value::String(String::new()),
		Zero::Scalar(Scalar::Bytes) => Value::Bytes(vec![]),
		Zero::Scalar(Scalar::F32 | Scalar::F64) => Value::Float(0.0),
		Zero::Scalar(_) | Zero::Enum(_) => Value::Signed(0),
	};
	elab.build(id, &Expr::Const(value))
}

fn is_zero(wire: Wire, payload: &[u8]) -> bool {
	match wire {
		Wire::Varint => payload.iter().all(|b| b & 0x7f == 0),
		Wire::I32 | Wire::I64 => payload.iter().all(|b| *b == 0),
		Wire::Len => payload.is_empty(),
	}
}

fn reaches_required(types: &TypeMap, msg: TypeId, visited: &mut Vec<TypeId>) -> bool {
	if visited.contains(&msg) {
		return false;
	}
	visited.push(msg);
	let TypeKind::Native(n) = &types[msg].kind else {
		return false;
	};
	view(n).into_iter().flatten().any(|f| match f.label {
		Label::Required => true,
		Label::Optional | Label::Oneof(_) => {
			embedded_message(types, f.ty).is_some_and(|(m, _)| reaches_required(types, m, visited))
		}
		Label::Implicit | Label::Repeated => false,
	})
}

pub fn wire_of(types: &TypeMap, id: TypeId) -> Result<Wire> {
	let name = || types[id].name.readable_name();
	match &types[id].kind {
		TypeKind::Alias(t) => wire_of(types, t.target),
		TypeKind::Native(n) => {
			if let Some(attr) = n.attr("protobuf") {
				return Ok(match attr {
					[w] if w.as_str() == "varint" => Wire::Varint,
					[w] if w.as_str() == "i64" => Wire::I64,
					[w] if w.as_str() == "len" => Wire::Len,
					[w] if w.as_str() == "i32" => Wire::I32,
					w => bail!("{}: unknown protobuf wire type {w:?}", name()),
				});
			}
			if is_message(n) {
				return Ok(Wire::Len);
			}
			if let Some(e) = crate::enumeration::view(n) {
				return wire_of(types, e.tag.target);
			}
			bail!("{} has no protobuf wire type", name())
		}
	}
}

impl AstHir for Message {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ctx.body
			.iter()
			.map(|f| {
				let name = f.expect_name()?;
				ensure!(
					matches!(f.constant("number"), Some(hir::Value::Number(n)) if *n > 0),
					"{name:?} needs a positive `number`"
				);
				if f.kind.as_str() == "oneof" {
					ensure!(
						matches!(f.constant("group"), Some(hir::Value::String(_))),
						"oneof {name:?} needs a `group` string"
					);
				}
				let ty =
					f.ty.clone()
						.ok_or_else(|| anyhow!("{name:?} has no type"))?;
				Ok((name.clone(), ty))
			})
			.collect()
	}
}

impl NativeLayout for Message {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		for f in view(native).into_iter().flatten() {
			let embed = match f.label {
				Label::Repeated => Embed::Indirect,
				_ => Embed::Boxable(BoxCost::Low),
			};
			v.slot(f.name, f.ty.target, embed);
		}
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		let mut out = Members::default();
		for f in view(native).into_iter().flatten() {
			match f.label {
				Label::Oneof(g) => {
					out.variants.push(f.name.clone());
					let g = Ident::new(g);
					if !out.types.contains(&g) {
						out.fields.push(g.clone());
						out.types.push(g);
					}
				}
				_ => out.fields.push(f.name.clone()),
			}
		}
		out
	}
}

impl ValueModel for Message {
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
		let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
		let mut groups = Vec::new();
		let mut out = Vec::new();
		for (n, e) in given {
			let f = fields
				.iter()
				.find(|f| f.name == n)
				.ok_or_else(|| anyhow!("{} has no field {n:?}", cx.name(id)))?;
			let e = match f.label {
				Label::Repeated => {
					let Expr::List(items) = e else {
						bail!("repeated field {n:?} is written as a list `[...]`");
					};
					Expr::List(
						items
							.iter()
							.enumerate()
							.map(|(i, item)| {
								cx.coerce(item.clone(), f.ty.target)
									.with_context(|| format!("item {i}"))
							})
							.collect::<Result<_>>()
							.with_context(|| format!("field {n:?}"))?,
					)
				}
				Label::Oneof(g) => {
					ensure!(!groups.contains(&g), "oneof {g:?} is set twice, by {n:?}");
					groups.push(g);
					cx.coerce(e.clone(), f.ty.target)
						.with_context(|| format!("field {n:?}"))?
				}
				Label::Required | Label::Implicit | Label::Optional => cx
					.coerce(e.clone(), f.ty.target)
					.with_context(|| format!("field {n:?}"))?,
			};
			out.push((n.clone(), e));
		}
		for f in fields.iter().filter(|f| matches!(f.label, Label::Required)) {
			ensure!(
				given.iter().any(|(n, _)| n == f.name),
				"{} needs its required field {:?}",
				cx.name(id),
				f.name
			);
		}
		Ok(Construction::Record(out))
	}
}

impl Encoder for Message {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Vec<u8>) -> Result<()> {
		let Plan {
			fields,
			wires,
			by_number,
			..
		} = plan(cx.types(), v.native)?;
		let given = entries(&fields, v.c)?;
		let scope = v.scope();
		let key = |out: &mut Vec<u8>, number: u32, wire: u8| {
			write_varint(out, (u64::from(number) << 3) | u64::from(wire))
		};
		let framed = |out: &mut Vec<u8>, ty: &mir::Type, value: &Expr| -> Result<()> {
			let mut buf = Vec::new();
			cx.encode_use(ty, value, &scope, &mut buf)?;
			write_varint(out, buf.len() as u64);
			out.extend(buf);
			Ok(())
		};
		for &i in &by_number {
			let f = &fields[i];
			let Some((_, value)) = given.iter().find(|(g, _)| g.name == f.name) else {
				ensure!(
					!matches!(f.label, Label::Required),
					"required field {:?} is not set",
					f.name
				);
				continue;
			};
			let wire = wires[i];
			let field = || format!("field {:?}", f.name);
			match f.label {
				Label::Repeated => {
					let Expr::List(items) = value else {
						bail!("repeated field {:?} is not a list", f.name);
					};
					if wire == Wire::Len {
						for item in items {
							key(out, f.number, Wire::Len as u8);
							framed(out, f.ty, item).with_context(field)?;
						}
					} else if !items.is_empty() {
						let mut buf = Vec::new();
						for item in items {
							cx.encode_use(f.ty, item, &scope, &mut buf)
								.with_context(field)?;
						}
						key(out, f.number, Wire::Len as u8);
						write_varint(out, buf.len() as u64);
						out.extend(buf);
					}
				}
				Label::Implicit => {
					let mut buf = Vec::new();
					cx.encode_use(f.ty, value, &scope, &mut buf)
						.with_context(field)?;
					if is_zero(wire, &buf) {
						continue;
					}
					key(out, f.number, wire as u8);
					if wire == Wire::Len {
						write_varint(out, buf.len() as u64);
					}
					out.extend(buf);
				}
				Label::Required | Label::Optional | Label::Oneof(_) => {
					key(out, f.number, wire as u8);
					if wire == Wire::Len {
						framed(out, f.ty, value).with_context(field)?;
					} else {
						cx.encode_use(f.ty, value, &scope, out)
							.with_context(field)?;
					}
				}
			}
		}
		Ok(())
	}

	fn decode(&self, cx: &Encoding, t: &Target, input: &mut Input) -> Result<Construction> {
		let Plan {
			fields,
			wires,
			groups,
			..
		} = plan(cx.types(), t.native)?;
		let scope = t.scope();
		let mut single: Vec<Option<Expr>> = vec![None; fields.len()];
		let mut repeated: Vec<Vec<Expr>> = vec![vec![]; fields.len()];
		let mut merged: Vec<Option<(usize, Vec<u8>)>> = vec![None; fields.len()];
		let mergeable: Vec<bool> = fields
			.iter()
			.map(|f| {
				!matches!(f.label, Label::Repeated) && embedded_message(cx.types(), f.ty).is_some()
			})
			.collect();
		while input.remaining() > 0 {
			let at = input.position();
			let key = input.varint()?;
			let (number, wire) = (key >> 3, (key & 7) as u8);
			let Some(i) = fields.iter().position(|f| u64::from(f.number) == number) else {
				skip(input, wire).with_context(|| format!("byte {at}: unknown field {number}"))?;
				cx.skip(format!("unknown field {number} of {}", cx.name(t.id)));
				continue;
			};
			let f = &fields[i];
			let field = || format!("field {:?}", f.name);
			if matches!(f.label, Label::Repeated)
				&& wire == Wire::Len as u8
				&& wires[i] != Wire::Len
			{
				let mut packed = frame(input)?;
				while packed.remaining() > 0 {
					let item = cx
						.decode_use(f.ty, &scope, &mut packed)
						.with_context(field)?;
					repeated[i].push(item);
				}
				continue;
			}
			ensure!(
				wire == wires[i] as u8,
				"byte {at}: field {:?} has wire type {wire}, expected {}",
				f.name,
				wires[i] as u8
			);
			if let Label::Oneof(g) = f.label {
				for (_, members) in groups.iter().filter(|(n, _)| *n == g) {
					for &j in members.iter().filter(|j| **j != i || !mergeable[i]) {
						single[j] = None;
						merged[j] = None;
					}
				}
			}
			if mergeable[i] {
				let mut sub = frame(input)?;
				let base = sub.position();
				merged[i]
					.get_or_insert_with(|| (base, vec![]))
					.1
					.extend_from_slice(sub.rest());
				continue;
			}
			let (value, zero) = if wires[i] == Wire::Len {
				let mut sub = frame(input)?;
				let zero = sub.remaining() == 0;
				let value = cx.decode_use(f.ty, &scope, &mut sub).with_context(field)?;
				ensure!(
					sub.remaining() == 0,
					"{}: {} bytes are left in its frame",
					field(),
					sub.remaining()
				);
				(value, zero)
			} else {
				let payload = input.peek();
				let value = cx.decode_use(f.ty, &scope, input).with_context(field)?;
				(
					value,
					is_zero(wires[i], &payload[..payload.len() - input.remaining()]),
				)
			};
			match f.label {
				Label::Repeated => repeated[i].push(value),
				Label::Implicit if zero => single[i] = None,
				Label::Required | Label::Implicit | Label::Optional | Label::Oneof(_) => {
					single[i] = Some(value)
				}
			}
		}
		for (i, m) in merged.into_iter().enumerate() {
			let Some((base, bytes)) = m else {
				continue;
			};
			let f = &fields[i];
			let field = || format!("field {:?}", f.name);
			let mut sub = Input::at(&bytes, base);
			let value = cx.decode_use(f.ty, &scope, &mut sub).with_context(field)?;
			ensure!(
				sub.remaining() == 0,
				"{}: {} bytes are left in its frame",
				field(),
				sub.remaining()
			);
			single[i] = Some(value);
		}
		for (f, one) in fields.iter().zip(&single) {
			ensure!(
				!matches!(f.label, Label::Required) || one.is_some(),
				"required field {:?} of {} is missing",
				f.name,
				cx.name(t.id)
			);
		}
		let record = fields
			.iter()
			.zip(single.into_iter().zip(repeated))
			.filter_map(|(f, (one, many))| match f.label {
				Label::Repeated => (!many.is_empty()).then(|| (f.name.clone(), Expr::List(many))),
				_ => one.map(|v| (f.name.clone(), v)),
			})
			.collect();
		Ok(Construction::Record(record))
	}
}

fn frame<'b>(input: &mut Input<'b>) -> Result<Input<'b>> {
	let len = input.varint()?;
	input.sub(usize::try_from(len).map_err(|_| anyhow!("length {len} is too large"))?)
}

fn skip(input: &mut Input, wire: u8) -> Result<()> {
	match wire {
		0 => {
			input.varint()?;
		}
		1 => {
			input.take(8)?;
		}
		2 => {
			frame(input)?;
		}
		5 => {
			input.take(4)?;
		}
		w => bail!("wire type {w} can't be skipped"),
	}
	Ok(())
}

fn entries<'f, 'c>(
	fields: &'f [MessageField<'f>],
	c: &'c Construction,
) -> Result<Vec<(&'f MessageField<'f>, &'c Expr)>> {
	let Construction::Record(given) = c else {
		bail!("message is constructed from a record, got {c:?}");
	};
	given
		.iter()
		.map(|(n, e)| {
			let f = fields
				.iter()
				.find(|f| f.name == n)
				.ok_or_else(|| anyhow!("no message field {n:?}"))?;
			Ok((f, e))
		})
		.collect()
}

struct Plan<'a> {
	fields: Vec<MessageField<'a>>,
	wires: Vec<Wire>,
	groups: Vec<(&'a str, Vec<usize>)>,
	by_number: Vec<usize>,
	zeros: Vec<Option<Zero>>,
}

fn plan<'a>(types: &TypeMap, native: &'a mir::NativeType) -> Result<Plan<'a>> {
	let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
	let wires = fields
		.iter()
		.map(|f| wire_of(types, f.ty.target))
		.collect::<Result<Vec<_>>>()?;
	let zeros = fields
		.iter()
		.map(|f| match f.label {
			Label::Implicit => zero_of(types, f.ty.target)
				.with_context(|| format!("field {:?}", f.name))
				.map(Some),
			_ => Ok(None),
		})
		.collect::<Result<Vec<_>>>()?;
	let mut groups: Vec<(&str, Vec<usize>)> = Vec::new();
	for (i, f) in fields.iter().enumerate() {
		if let Label::Oneof(g) = f.label {
			match groups.iter_mut().find(|(n, _)| *n == g) {
				Some((_, members)) => members.push(i),
				None => groups.push((g, vec![i])),
			}
		}
	}
	let mut by_number: Vec<usize> = (0..fields.len()).collect();
	by_number.sort_by_key(|i| fields[*i].number);
	Ok(Plan {
		fields,
		wires,
		groups,
		by_number,
		zeros,
	})
}

fn whole(types: &TypeMap, fields: &[MessageField]) -> Vec<bool> {
	fields
		.iter()
		.map(|f| match f.label {
			Label::Required | Label::Optional | Label::Oneof(_) => embedded_message(types, f.ty)
				.is_some_and(|(m, _)| reaches_required(types, m, &mut vec![])),
			Label::Implicit | Label::Repeated => false,
		})
		.collect()
}

fn params<L: Layout>(first: Tokens<L>, args: Tokens<L>, rest: Vec<Tokens<L>>) -> Tokens<L> {
	let list: Vec<Tokens<L>> = std::iter::once(first)
		.chain((!args.is_empty()).then_some(args))
		.chain(rest)
		.collect();
	quote!(($(for p in list join(, ) => $p)))
}

fn with_base(head: rust::Tokens, fields: Vec<rust::Tokens>) -> rust::Tokens {
	let base = quote!(..Default::default());
	let fits =
		layout::flat_width(&fields, 2).is_some_and(|w| w + 22 <= <Rust as Layout>::RECORD_WIDTH);
	if fields.is_empty() || fits {
		quote!($head { $(for f in fields => $f,$[' ']) $base })
	} else {
		let mut out = head;
		out.space();
		out.append("{");
		out.indent();
		for f in fields {
			out.append(f);
			out.append(",");
			out.push();
		}
		out.append(base);
		out.unindent();
		out.append("}");
		out
	}
}

impl Message {
	fn declaration(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		let Plan { fields, groups, .. } = plan(ctx.core.types, ctx.core.native)?;
		let names = ctx.core.names;
		let group_ty = |g: &str| ctx.core.member_type(g);
		let group_field = |g: &str| ctx.core.field(g);
		let mut decl = Vec::new();
		let mut seen_groups = Vec::new();
		for f in &fields {
			let name = ctx.core.field(f.name.as_str());
			decl.push(match f.label {
				Label::Required | Label::Implicit => {
					quote!(pub $name: $(ctx.core.slot_ty(f.name, f.ty.target)),)
				}
				Label::Optional => quote!(pub $name: Option<$(ctx.core.slot_ty(f.name, f.ty.target))>,),
				Label::Repeated => quote!(pub $name: Vec<$(names.ty(f.ty.target))>,),
				Label::Oneof(g) => {
					if seen_groups.contains(&g) {
						continue;
					}
					seen_groups.push(g);
					quote!(pub $(group_field(g)): Option<$(group_ty(g))>,)
				}
			});
		}
		let enums: Vec<rust::Tokens> = groups
			.iter()
			.map(|(g, members)| {
				let variants = members
					.iter()
					.map(|i| {
						let f = &fields[*i];
						quote!($(ctx.core.variant(f.name.as_str()))($(ctx.core.slot_ty(f.name, f.ty.target))),)
					})
					.collect();
				quote! {
					#[derive(Debug, Clone, PartialEq)]
					pub enum $(group_ty(g)) $(layout::block(variants))
				}
			})
			.collect();
		Ok(quote! {
			$((ctx.code.args_struct)())

			#[derive(Debug, Clone, PartialEq, Default)]
			pub struct $(ctx.nominal()) $(layout::block(decl))

			$(for e in enums join($['\n']) => $e)
		})
	}
	fn codec_functions(&self, ctx: &RustCodecCx) -> Result<rust::Tokens> {
		let Plan {
			fields,
			wires,
			groups,
			by_number,
			zeros,
		} = plan(ctx.core.types, ctx.core.native)?;
		let whole = whole(ctx.core.types, &fields);
		let names = ctx.core.names;
		let pb = |f: &str| rust::import("crate::pds::protobuf", f);
		let pinput = &rust::import("crate::pds", "Input");
		let poutput = &rust::import("crate::pds", "Output");
		let presult = &ctx.core.names.result();
		let group_ty = |g: &str| ctx.core.member_type(g);
		let group_field = |g: &str| ctx.core.field(g);
		let has_args = !ctx.core.params.is_empty();
		let required: Vec<usize> = (0..fields.len())
			.filter(|i| matches!(fields[*i].label, Label::Required))
			.collect();
		let seen = |i: usize| -> rust::Tokens {
			let k = required
				.iter()
				.position(|r| *r == i)
				.expect("a required field");
			quote!(seen[$(k.to_string())] = true;)
		};
		let pending = |i: usize| format!("pending_{i}");
		let clear = |i: usize| -> Vec<rust::Tokens> {
			let Label::Oneof(g) = fields[i].label else {
				return vec![];
			};
			groups
				.iter()
				.filter(|(n, _)| *n == g)
				.flat_map(|(_, m)| m.iter().copied())
				.filter(|j| *j != i && whole[*j])
				.map(|j| quote!($(pending(j)) = None;))
				.collect()
		};

		let decode = |i: usize, from: rust::Tokens| -> rust::Tokens {
			quote!($(ctx.deserialize_from(fields[i].ty, from))?)
		};
		let framed = || quote!(&mut $(pb("len"))(input)?);
		let read = |i: usize| -> rust::Tokens {
			if wires[i] == Wire::Len {
				decode(i, framed())
			} else {
				decode(i, quote!(input))
			}
		};
		type Extend = (Option<rust::Tokens>, rust::Tokens, Vec<rust::Tokens>);
		let extend =
			|f: &MessageField, from: rust::Tokens, into: rust::Tokens| -> Result<Option<Extend>> {
				let Some((msg, chain)) = embedded_message(ctx.core.types, f.ty) else {
					return Ok(None);
				};
				let pass = if msg == f.ty.target {
					(ctx.code.pass_args)(f.ty)
				} else {
					ensure!(
						ctx.core.types[msg].params.is_empty(),
						"{:?} reaches a message with arguments through an alias",
						f.name
					);
					quote!()
				};
				let check = chain.iter().any(|t| names.guarded(*t)).then(|| {
					let check = rust::import("crate::pds::stack", "check").qualified();
					quote!($check()?;)
				});
				let args = std::iter::once(from)
					.chain((!pass.is_empty()).then_some(pass))
					.chain([into])
					.collect();
				Ok(Some((check, names.codec_fn(msg, "deserialize_extend", None), args)))
			};
		let fit = |callee: rust::Tokens, args: Vec<rust::Tokens>, used: usize| -> rust::Tokens {
			let flat = layout::width(&callee)
				.zip(layout::flat_width(&args, 2))
				.map(|(c, a)| c + a + 3);
			let call = if flat.is_some_and(|w| used + w <= 100) {
				layout::call(callee, args)
			} else {
				let mut out = callee;
				out.append(layout::delimited("(", args, ")", 0));
				out
			};
			quote!($call?)
		};
		let into_binding = |f: &MessageField| {
			if ctx.core.boxed(f.name) {
				quote!(&mut **v)
			} else {
				quote!(v)
			}
		};
		let into_place = |f: &MessageField, name: &str| {
			if ctx.core.boxed(f.name) {
				quote!(&mut *out.$name)
			} else {
				quote!(&mut out.$name)
			}
		};
		let merge_match = |scrutinee: rust::Tokens,
		                   found: rust::Tokens,
		                   (check, callee, args): Extend,
		                   missing: rust::Tokens,
		                   assign: rust::Tokens,
		                   indent: usize| {
			let call = fit(callee, args, (indent + 1) * layout::TAB);
			let arms = vec![
				layout::arm(found, check.into_iter().collect(), call, indent),
				layout::arm(missing, vec![], assign, indent),
			];
			quote!(match &mut $scrutinee $(layout::block(arms)))
		};
		let arms: Vec<rust::Tokens> = fields
			.iter()
			.enumerate()
			.map(|(i, f)| -> Result<rust::Tokens> {
				let name = ctx.core.field(f.name.as_str());
				let w = wires[i] as u8;
				let expect = quote!($(pb("expect"))(wire, $(w.to_string()))?;);
				let number = f.number.to_string();
				let mut body = vec![expect.clone()];
				if whole[i] {
					body.extend(clear(i));
					if let Label::Oneof(g) = f.label {
						let (field, ty) = (group_field(g), group_ty(g));
						let v = ctx.core.variant(f.name.as_str());
						body.push(quote! {
							if !matches!(out.$(&field), Some($(&ty)::$(&v)(_))) {
								out.$(&field) = None;
							}
						});
					}
					body.push(layout::chain(
						quote!($(pending(i))),
						vec![
							quote!(.get_or_insert_with(Vec::new)),
							quote!(.extend_from_slice($(pb("len"))(input)?.rest())),
						],
						quote!(;),
					));
					if matches!(f.label, Label::Required) {
						body.push(seen(i));
					}
					return Ok(quote!($number => $(layout::block(body))));
				}
				let value = || ctx.core.slot_new(f.name, read(i));
				match f.label {
					Label::Implicit => body.push(quote!(out.$(&name) = $(value());)),
					Label::Required => match extend(f, framed(), into_place(f, &name))? {
						None => body.push(quote!(out.$(&name) = $(value());)),
						Some((check, callee, args)) => {
							body.extend(check);
							body.push(quote!($(fit(callee, args, 4 * layout::TAB + 1));));
						}
					},
					Label::Optional => match extend(f, framed(), into_binding(f))? {
						None => body.push(quote!(out.$(&name) = Some($(value()));)),
						Some(merge) => body.push(merge_match(
							quote!(out.$(&name)),
							quote!(Some(v)),
							merge,
							quote!(None),
							quote!(out.$(&name) = Some($(value()))),
							5,
						)),
					},
					Label::Oneof(g) => {
						body.extend(clear(i));
						let v = ctx.core.variant(f.name.as_str());
						let (field, ty) = (group_field(g), group_ty(g));
						let set = quote!(out.$(&field) = Some($(&ty)::$(&v)($(value()))));
						match extend(f, framed(), into_binding(f))? {
							None => body.push(quote!($set;)),
							Some(merge) => body.push(merge_match(
								quote!(out.$(&field)),
								quote!(Some($(&ty)::$(&v)(v))),
								merge,
								quote!(_),
								set,
								5,
							)),
						}
					}
					Label::Repeated if wires[i] == Wire::Len => {
						body.push(quote!(out.$(&name).push($(read(i)));));
					}
					Label::Repeated => {
						body = vec![quote! {
							if wire == 2 {
								let mut sub = $(pb("len"))(input)?;
								while sub.remaining() > 0 {
									out.$(&name).push($(decode(i, quote!(&mut sub))));
								}
							} else {
								$expect
								out.$(&name).push($(read(i)));
							}
						}];
					}
				}
				if matches!(f.label, Label::Required) {
					body.push(seen(i));
				}
				Ok(quote!($number => $(layout::block(body))))
			})
			.collect::<Result<_>>()?;
		let finish: Vec<rust::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| -> Result<rust::Tokens> {
				let f = &fields[i];
				let name = ctx.core.field(f.name.as_str());
				let missing = || anyhow!("{:?} is merged but holds no message", f.name);
				let value = ctx.core.slot_new(f.name, decode(i, quote!(input)));
				let apply = match f.label {
					Label::Required => {
						let (check, callee, args) =
							extend(f, quote!(input), into_place(f, &name))?.ok_or_else(missing)?;
						let call = fit(callee, args, 3 * layout::TAB + 1);
						quote! {
							if check {
								out.$(&name) = $value;
							} else {
								$check
								$call;
							}
						}
					}
					Label::Optional => merge_match(
						quote!(out.$(&name)),
						quote!(Some(v)),
						extend(f, quote!(input), into_binding(f))?.ok_or_else(missing)?,
						quote!(None),
						quote!(out.$(&name) = Some($value)),
						3,
					),
					Label::Oneof(g) => {
						let v = ctx.core.variant(f.name.as_str());
						let (field, ty) = (group_field(g), group_ty(g));
						merge_match(
							quote!(out.$(&field)),
							quote!(Some($(&ty)::$(&v)(v))),
							extend(f, quote!(input), into_binding(f))?.ok_or_else(missing)?,
							quote!(_),
							quote!(out.$(&field) = Some($(&ty)::$(&v)($value))),
							3,
						)
					}
					Label::Implicit | Label::Repeated => bail!("{:?} can't be merged", f.name),
				};
				Ok(quote! {
					if let Some(bytes) = $(pending(i)) {
						let input = &mut $pinput::new(&bytes);
						$apply
					}
				})
			})
			.collect::<Result<_>>()?;
		let pendings: Vec<rust::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| quote!(let mut $(pending(i)): Option<Vec<u8>> = None;))
			.collect();
		let body = quote! {
			$(for p in pendings join($['\r']) => $p)
			while input.remaining() > 0 {
				let (number, wire) = $(pb("read_key"))(input)?;
				match number {
					$(for a in arms join($['\r']) => $a)
					_ => $(pb("skip"))(input, wire)?,
				}
			}
			$(for f in finish join($['\r']) => $f)
		};
		let input_param = || quote!(input: &mut $pinput);
		let sig = |head: rust::Tokens, rest: Vec<rust::Tokens>, ret: rust::Tokens| {
			let list = std::iter::once(input_param())
				.chain(Some((ctx.code.args_param)()).filter(|a| !a.is_empty()))
				.chain(rest)
				.collect();
			layout::signature(head, list, quote!($[' ']-> $presult<$ret>), 0)
		};
		let call = |f: &str, rest: Vec<rust::Tokens>| {
			let f = ctx.func(f);
			let list = std::iter::once(quote!(input))
				.chain(has_args.then(|| quote!(args)))
				.chain(rest)
				.collect();
			layout::call(quote!($(&f)), list)
		};
		let deserialize = if required.is_empty() {
			quote! {
				$(sig(quote!(pub fn $(ctx.func("deserialize_extend"))), vec![quote!(out: &mut Ty)], quote!(()))) {
					$body
					Ok(())
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize"))), vec![], quote!(Ty))) {
					let mut out = Ty::default();
					$(call("deserialize_extend", vec![quote!(&mut out)]))?;
					Ok(out)
				}
			}
		} else {
			quote! {
				$(sig(quote!(fn $(ctx.func("deserialize_into"))), vec![quote!(out: &mut Ty), quote!(check: bool)], quote!(()))) {
					let mut seen = [false; $(required.len().to_string())];
					$body
					if check && let Some(missing) = seen.iter().position(|seen| !seen) {
						const REQUIRED: [&str; $(required.len().to_string())] = [$(for i in &required join (, ) => $(quoted(fields[*i].name.as_str())))];
						return Err($(ctx.core.thrown("MissingRequiredField")?) {
							field: REQUIRED[missing].to_owned(),
						}
						.into());
					}
					Ok(())
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize_extend"))), vec![quote!(out: &mut Ty)], quote!(()))) {
					$(call("deserialize_into", vec![quote!(out), quote!(false)]))
				}

				$(sig(quote!(pub fn $(ctx.func("deserialize"))), vec![], quote!(Ty))) {
					let mut out = Ty::default();
					$(call("deserialize_into", vec![quote!(&mut out), quote!(true)]))?;
					Ok(out)
				}
			}
		};

		let size = |i: usize, v: rust::Tokens, context: rust::Tokens| -> rust::Tokens {
			let size = names.sized_from(fields[i].ty.target, v, context);
			if wires[i] == Wire::Len {
				quote!($(pb("len_size"))($size))
			} else {
				size
			}
		};
		let write = |i: usize, v: rust::Tokens| -> Vec<rust::Tokens> {
			let f = &fields[i];
			let ser = names.serialize(f.ty.target);
			let mut out = Vec::new();
			if wires[i] == Wire::Len && names.sized_in_context(f.ty.target) {
				out.push(quote!(let size = $(names.sized_from(f.ty.target, v.clone(), ctx.sink()));));
				out.push(quote!($(pb("write_len"))(output, size);));
			} else if wires[i] == Wire::Len {
				let len = layout::call(
					quote!($(pb("write_len"))),
					vec![quote!(output), quote!($(names.size_of(f.ty.target))($(&v)))],
				);
				out.push(quote!($len;));
			}
			out.push(quote!($ser($v, output)?;));
			out
		};
		let add = |i: usize, key_size: &rust::Tokens, v: rust::Tokens, indent: usize| {
			let sum = layout::binary(
				vec![key_size.clone(), size(i, v, quote!(context))],
				"+",
				100 - indent * layout::TAB - 5,
				quote!(;),
			);
			quote!(n += $sum)
		};
		let nonzero = |i: usize, place: &rust::Tokens| -> rust::Tokens {
			match zeros[i] {
				Some(Zero::Scalar(Scalar::F32 | Scalar::F64)) => quote!($place.to_bits() != 0),
				_ => {
					let ty = names.ty(fields[i].ty.target);
					if Rust::text(&ty).contains('<') {
						quote!($place != <$ty>::default())
					} else {
						quote!($place != $ty::default())
					}
				}
			}
		};
		let mut ser = Vec::new();
		let mut sizes = Vec::new();
		for &i in &by_number {
			let f = &fields[i];
			let name = ctx.core.field(f.name.as_str());
			let n = f.number.to_string();
			let w = (wires[i] as u8).to_string();
			let key = quote!($(pb("write_key"))(output, $(&n), $(&w)););
			let key_size = quote!($(pb("key_size"))($(&n)));
			let place = quote!(_0.$(&name));
			let within = |head: rust::Tokens, stmts: Vec<rust::Tokens>| quote!($head $(layout::block(stmts)));
			match f.label {
				Label::Required => {
					ser.push(key.clone());
					ser.extend(write(i, quote!(&$(&place))));
					sizes.push(add(i, &key_size, quote!(&$(&place)), 1));
				}
				Label::Implicit => {
					let set = nonzero(i, &place);
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(&$(&place))));
					ser.push(within(quote!(if $(&set)), stmts));
					sizes.push(within(
						quote!(if $(&set)),
						vec![add(i, &key_size, quote!(&$(&place)), 2)],
					));
				}
				Label::Optional | Label::Oneof(_) => {
					let pattern = match f.label {
						Label::Oneof(g) => {
							quote!(Some($(group_ty(g))::$(ctx.core.variant(f.name.as_str()))(v)) = &_0.$(group_field(g)))
						}
						_ => quote!(Some(v) = &$(&place)),
					};
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(quote!(if let $(&pattern)), stmts));
					sizes.push(within(
						quote!(if let $(&pattern)),
						vec![add(i, &key_size, quote!(v), 2)],
					));
				}
				Label::Repeated if wires[i] == Wire::Len => {
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(quote!(for v in &$(&place)), stmts));
					sizes.push(within(
						quote!(for v in &$(&place)),
						vec![add(i, &key_size, quote!(v), 2)],
					));
				}
				Label::Repeated => {
					let total = |context: rust::Tokens| {
						let sum = layout::chain(
							place.clone(),
							vec![
								quote!(.iter()),
								quote!(.map(|v| $(size(i, quote!(v), context)))),
								quote!(.sum::<usize>()),
							],
							quote!(;),
						);
						quote!(let size = $sum)
					};
					let packed = quote!(for v in &$(&place) $(layout::block(write(i, quote!(v)))));
					ser.push(within(
						quote!(if !$(&place).is_empty()),
						vec![
							quote!($(pb("write_key"))(output, $(&n), 2);),
							total(ctx.sink()),
							quote!($(pb("write_len"))(output, size);),
							packed,
						],
					));
					sizes.push(within(
						quote!(if !$(&place).is_empty()),
						vec![
							total(quote!(context)),
							quote!(n += $(&key_size) + $(pb("len_size"))(size);),
						],
					));
				}
			}
		}
		let serialize_body = layout::lines(ser.into_iter().chain([quote!(Ok(()))]));
		let size_body = if sizes.is_empty() {
			quote!(0)
		} else {
			layout::lines(
				std::iter::once(quote!(let mut n = 0;))
					.chain(sizes)
					.chain([quote!(n)]),
			)
		};

		Ok(quote! {
			$deserialize

			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$serialize_body
			}

			pub fn $(ctx.func("size_of"))$(ctx.size_generics())(_0: &Ty$(ctx.size_context())) -> usize$(ctx.size_where()) {
				$size_body
			}
		})
	}
}

impl<R: RustRepr, C: RustWireCodec<R>> FunctionCodegen<Rust, C, R> for Message {
	fn functions(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.codec_functions(&ctx.of_codec::<C, R>())
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for Message {
	fn nominal(&self) -> bool {
		true
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		self.declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
		let mut parts = Vec::new();
		for (f, e) in entries(&fields, c)? {
			let value = (cx.lower)(e)?;
			let field = cx.names.field(id, f.name.as_str());
			parts.push(match f.label {
				Label::Required | Label::Implicit => {
					layout::field(&field, cx.names.slot_new(id, f.name, value))
				}
				Label::Optional => layout::field(
					&field,
					quote!(Some($(cx.names.slot_new(id, f.name, value)))),
				),
				Label::Repeated => layout::field(&field, value),
				Label::Oneof(g) => {
					let member = cx.names.slot_new(id, f.name, value);
					let group = cx.names.item(id, &cx.names.member_type(id, g));
					let variant = cx.names.variant(id, f.name.as_str());
					layout::field(
						&cx.names.field(id, g),
						quote!(Some($group::$variant($member))),
					)
				}
			});
		}
		Ok(with_base(cx.names.ty(id), parts))
	}
}

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Message {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Message {
	fn ts_declaration(&self, ctx: &TsCx) -> Result<js::Tokens> {
		let Plan { fields, groups, .. } = plan(ctx.core.types, ctx.core.native)?;
		let names = ctx.core.names;
		let mut decl = Vec::new();
		let mut seen = Vec::new();
		for f in &fields {
			let name = ctx.core.field(f.name.as_str());
			decl.push(match f.label {
				Label::Required | Label::Implicit => quote!($name: $(names.ty(f.ty.target));),
				Label::Optional => quote!($name?: $(names.ty(f.ty.target));),
				Label::Repeated => quote!($name?: Array<$(names.ty(f.ty.target))>;),
				Label::Oneof(g) => {
					if seen.contains(&g) {
						continue;
					}
					seen.push(g);
					let gf = ctx.core.field(g);
					let members = &groups.iter().find(|(n, _)| *n == g).expect("collected").1;
					let mut member = quote!($gf?:);
					member.indent();
					for (k, i) in members.iter().enumerate() {
						if k > 0 {
							member.push();
						}
						let f = &fields[*i];
						let v = ctx.core.variant(f.name.as_str());
						member.append(
							quote!(| { kind: $(quoted(v)); value: $(names.ty(f.ty.target)) }),
						);
					}
					member.append(";");
					member.unindent();
					member
				}
			});
		}
		Ok(quote! {
			$((ctx.code.args_struct)())

			export type Ty = $(layout::block(decl));
		})
	}
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		ctx.own_io(pds2_core::specializer::Direction::Input)?;
		let Plan {
			fields,
			wires,
			groups,
			by_number,
			zeros,
		} = plan(ctx.core.types, ctx.core.native)?;
		let whole = whole(ctx.core.types, &fields);
		let names = ctx.core.names;
		let pb = &ctx.core.runtime("protobuf");
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let zero_lit = |i: usize| -> Result<js::Tokens> {
			(ctx.core.lower)(&zero(ctx.core.elab, fields[i].ty.target)?, false)
		};
		let pending = |i: usize| format!("pending_{i}");
		let clear = |i: usize| -> Vec<js::Tokens> {
			let Label::Oneof(g) = fields[i].label else {
				return vec![];
			};
			groups
				.iter()
				.filter(|(n, _)| *n == g)
				.flat_map(|(_, m)| m.iter().copied())
				.filter(|j| *j != i && whole[*j])
				.map(|j| quote!($(pending(j)) = undefined;))
				.collect()
		};

		let decode =
			|i: usize, from: js::Tokens| -> js::Tokens { ctx.deserialize_from(fields[i].ty, from) };
		let read = |i: usize, from: js::Tokens| -> js::Tokens {
			if wires[i] == Wire::Len {
				decode(i, quote!($pb.len($from)))
			} else {
				decode(i, from)
			}
		};
		let extend =
			|f: &MessageField, from: js::Tokens, into: js::Tokens| -> Result<Option<js::Tokens>> {
				let Some((msg, _)) = embedded_message(ctx.core.types, f.ty) else {
					return Ok(None);
				};
				let pass = if msg == f.ty.target {
					(ctx.code.pass_args)(f.ty)
				} else {
					ensure!(
						ctx.core.types[msg].params.is_empty(),
						"{:?} reaches a message with arguments through an alias",
						f.name
					);
					quote!()
				};
				let args = std::iter::once(from)
					.chain((!pass.is_empty()).then_some(pass))
					.chain([into])
					.collect();
				let call = layout::call(names.codec_fn(msg, "deserialize_extend", None), args);
				Ok(Some(quote!($call;)))
			};
		let object = |fields: Vec<js::Tokens>, used: usize| {
			layout::record_within(quote!(), fields, layout::TS_WIDTH.saturating_sub(used + 4))
		};
		let if_else = |cond: js::Tokens, then: js::Tokens, otherwise: js::Tokens| quote!(if ($cond) $(layout::block(vec![then])) else $(layout::block(vec![otherwise])));
		let arms: Vec<js::Tokens> = fields
			.iter()
			.enumerate()
			.map(|(i, f)| -> Result<js::Tokens> {
				let name = ctx.core.field(f.name.as_str());
				let vname = ctx.core.variant(f.name.as_str());
				let w = (wires[i] as u8).to_string();
				let expect = quote!($pb.expect(wire, $(&w)););
				let framed = quote!($pb.len(input));
				let mut body = vec![expect.clone()];
				if whole[i] {
					body.extend(clear(i));
					if let Label::Oneof(g) = f.label {
						let gf = ctx.core.field(g);
						body.push(quote! {
							if (out.$(&gf)?.kind !== $(quoted(&vname))) {
								out.$gf = undefined;
							}
						});
					}
					body.push(
						quote!(($(pending(i)) ??= new $(ctx.core.runtime("Output"))()).write($pb.len(input).read_rest());),
					);
				} else {
					match f.label {
						Label::Implicit => {
							body.push(quote!(out.$name = $(read(i, quote!(input)));))
						}
						Label::Required | Label::Optional => {
							let set = quote!(out.$(&name) = $(read(i, quote!(input))););
							match extend(f, framed, quote!(out.$(&name)))? {
								None => body.push(set),
								Some(merge) => {
									body.push(if_else(quote!(out.$name === undefined), set, merge))
								}
							}
						}
						Label::Oneof(g) => {
							body.extend(clear(i));
							let gf = ctx.core.field(g);
							let merged = extend(f, framed, quote!(out.$(&gf).value))?;
							let depth = if merged.is_some() { 5 } else { 4 };
							let value = object(
								vec![
									quote!(kind: $(quoted(&vname))),
									quote!(value: $(read(i, quote!(input)))),
								],
								depth * layout::TS_TAB + gf.len() + 8,
							);
							let set = quote!(out.$(&gf) = $value;);
							match merged {
								None => body.push(set),
								Some(merge) => body.push(if_else(
									quote!(out.$gf?.kind === $(quoted(&vname))),
									merge,
									set,
								)),
							}
						}
						Label::Repeated if wires[i] == Wire::Len => {
							body.push(quote!((out.$name ??= []).push($(read(i, quote!(input))));))
						}
						Label::Repeated => {
							body = vec![quote! {
								if (wire === 2) {
									const sub = $pb.len(input);
									const items = (out.$(&name) ??= []);
									while (sub.remaining() > 0) {
										items.push($(read(i, quote!(sub))));
									}
								} else {
									$expect
									(out.$name ??= []).push($(read(i, quote!(input))));
								}
							}];
						}
					}
				}
				body.push(quote!(break;));
				Ok(quote!(case $(f.number.to_string()): $(layout::block(body))))
			})
			.collect::<Result<_>>()?;
		let finish: Vec<js::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| -> Result<js::Tokens> {
				let f = &fields[i];
				let raw_name = f.name.as_str();
				let name = ctx.core.field(raw_name);
				let vname = ctx.core.variant(raw_name);
				let value = decode(i, quote!(sub));
				let apply = match f.label {
					Label::Required | Label::Optional => {
						let merge = extend(f, quote!(sub), quote!(out.$(&name)))?
							.ok_or_else(|| anyhow!("{raw_name:?} is merged but holds no message"))?;
						if_else(
							quote!(out.$(&name) === undefined),
							quote!(out.$name = $value;),
							merge,
						)
					}
					Label::Oneof(g) => {
						let gf = ctx.core.field(g);
						let merge = extend(f, quote!(sub), quote!(out.$(&gf).value))?
							.ok_or_else(|| anyhow!("{raw_name:?} is merged but holds no message"))?;
						let built = object(
							vec![quote!(kind: $(quoted(&vname))), quote!(value: $value)],
							3 * layout::TS_TAB + gf.len() + 8,
						);
						if_else(
							quote!(out.$(&gf)?.kind === $(quoted(&vname))),
							merge,
							quote!(out.$gf = $built;),
						)
					}
					Label::Implicit | Label::Repeated => bail!("{raw_name:?} can't be merged"),
				};
				Ok(quote! {
					if ($(pending(i)) !== undefined) {
						const sub = new $(ctx.core.runtime("Input"))($(pending(i)).into_inner());
						$apply
					}
				})
			})
			.collect::<Result<_>>()?;
		let pendings: Vec<js::Tokens> = (0..fields.len())
			.filter(|i| whole[*i])
			.map(|i| quote!(let $(pending(i)): $poutput | undefined = undefined;))
			.collect();
		let defaults = (0..fields.len())
			.filter(|i| matches!(fields[*i].label, Label::Implicit))
			.map(|i| Ok(layout::field(&ctx.core.field(fields[i].name.as_str()), zero_lit(i)?)))
			.collect::<Result<Vec<js::Tokens>>>()?;
		let required: Vec<(&str, String)> = fields
			.iter()
			.filter(|f| matches!(f.label, Label::Required))
			.map(|f| (f.name.as_str(), ctx.core.field(f.name.as_str())))
			.collect();

		let size = |i: usize, v: js::Tokens, context: js::Tokens| -> js::Tokens {
			let size = names.sized_from(fields[i].ty.target, v, context);
			if wires[i] == Wire::Len {
				quote!($pb.lenSize($size))
			} else {
				size
			}
		};
		let write = |i: usize, v: js::Tokens| -> Vec<js::Tokens> {
			let f = &fields[i];
			let ser = names.serialize(f.ty.target);
			let mut out = Vec::new();
			if wires[i] == Wire::Len {
				out.push(quote!($pb.writeLen(output, $(names.sized_from(f.ty.target, v.clone(), ctx.sink())));));
			}
			out.push(quote!($ser($v, output);));
			out
		};
		let nonzero = |i: usize, v: &js::Tokens| -> Result<js::Tokens> {
			Ok(match zeros[i] {
				Some(Zero::Scalar(Scalar::F32 | Scalar::F64)) => quote!(!Object.is($v, 0)),
				Some(Zero::Scalar(Scalar::Bytes)) => quote!($v.length !== 0),
				Some(Zero::Enum(e)) => {
					let tag = match &ctx.core.types[e].kind {
						TypeKind::Native(n) => crate::enumeration::view(n).map(|v| v.tag.target),
						TypeKind::Alias(_) => None,
					}
					.ok_or_else(|| anyhow!("malformed enum"))?;
					let lit =
						(ctx.core.lower)(&ctx.core.elab.build(tag, &Expr::Const(Value::Signed(0)))?, false)?;
					quote!($(names.item(e, "number"))($v) !== $lit)
				}
				Some(Zero::Scalar(_)) => quote!($v !== $(zero_lit(i)?)),
				None => bail!("{:?} is not implicit", fields[i].name),
			})
		};
		let within =
			|head: js::Tokens, stmts: Vec<js::Tokens>| quote!($head $(layout::block(stmts)));
		let mut ser = Vec::new();
		let mut sizes = Vec::new();
		for &i in &by_number {
			let f = &fields[i];
			let name = ctx.core.field(f.name.as_str());
			let vname = ctx.core.variant(f.name.as_str());
			let n = f.number.to_string();
			let w = (wires[i] as u8).to_string();
			let key = quote!($pb.writeKey(output, $(&n), $(&w)););
			let key_size = quote!($pb.keySize($(&n)));
			let place = quote!(_0.$name);
			let add = |v: js::Tokens, depth: usize| {
				let sum = layout::fill(
					vec![key_size.clone(), size(i, v, quote!(context))],
					"+",
					depth * layout::TS_TAB + 5,
					depth,
					quote!(;),
				);
				quote!(n += $sum)
			};
			match f.label {
				Label::Required => {
					ser.push(key.clone());
					ser.extend(write(i, place.clone()));
					sizes.push(add(place.clone(), 1));
				}
				Label::Implicit => {
					let set = nonzero(i, &place)?;
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, place.clone()));
					ser.push(within(quote!(if ($(&set))), stmts));
					sizes.push(within(quote!(if ($(&set))), vec![add(place.clone(), 2)]));
				}
				Label::Optional => {
					let test = quote!(if ($(&place) !== undefined));
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, place.clone()));
					ser.push(within(test.clone(), stmts));
					sizes.push(within(test, vec![add(place.clone(), 2)]));
				}
				Label::Oneof(g) => {
					let gf = ctx.core.field(g);
					let test = quote!(if (_0.$(&gf)?.kind === $(quoted(&vname))));
					let value = quote!(_0.$gf.value);
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, value.clone()));
					ser.push(within(test.clone(), stmts));
					sizes.push(within(test, vec![add(value, 2)]));
				}
				Label::Repeated if wires[i] == Wire::Len => {
					let each = quote!(for (const v of $(&place) ?? []));
					let mut stmts = vec![key.clone()];
					stmts.extend(write(i, quote!(v)));
					ser.push(within(each.clone(), stmts));
					sizes.push(within(each, vec![add(quote!(v), 2)]));
				}
				Label::Repeated => {
					let total = |context: js::Tokens| {
						quote!($(&place).reduce((t: number, v) => t + $(size(i, quote!(v), context)), 0))
					};
					let test = quote!(if ($(&place) !== undefined && $(&place).length > 0));
					ser.push(within(
						test.clone(),
						vec![
							quote!($pb.writeKey(output, $(&n), 2);),
							quote!($pb.writeLen(output, $(total(ctx.sink())));),
							within(quote!(for (const v of $(&place))), write(i, quote!(v))),
						],
					));
					sizes.push(within(
						test,
						vec![quote!(n += $(&key_size) + $pb.lenSize($(total(quote!(context))));)],
					));
				}
			}
		}

		let defaults = if required.is_empty() {
			object(defaults, layout::TS_TAB + 17)
		} else {
			object(defaults, layout::TS_TAB + 19)
		};
		let out_decl = if required.is_empty() {
			quote!(const out: Ty = $defaults;)
		} else {
			quote!(const out = $defaults as Ty;)
		};
		let extend_params = params(
			quote!(input: $pinput),
			(ctx.code.args_param)(),
			vec![quote!(out: Ty)],
		);
		let extend_args = std::iter::once(quote!(input))
			.chain(
				ctx.core.params
					.iter()
					.map(|(n, _)| quote!($(ctx.core.arg(n.as_str())))),
			)
			.chain([quote!(out)])
			.collect();
		let missing = ctx.core.names.item(ctx.core.thrown_id("MissingRequiredField")?, "Error");
		let checks = required.iter().map(|(raw, fname)| {
			let error = quote!(new $(&missing)({ field: $(quoted(*raw)) }));
			quote! {
				if (out.$fname === undefined) {
					throw $error;
				}
			}
		});
		let size_body = if sizes.is_empty() {
			quote!(return 0;)
		} else {
			layout::lines(
				std::iter::once(quote!(let n = 0;))
					.chain(sizes)
					.chain([quote!(return n;)]),
			)
		};
		Ok(quote! {
			export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
				$(for s in ser join($['\r']) => $s)
			}

			export function $(ctx.func("deserialize_extend"))$extend_params: void {
				$(for p in pendings join($['\r']) => $p)
				while (input.remaining() > 0) {
					const [number, wire] = $pb.readKey(input);
					switch (number) {
						$(for a in arms join($['\r']) => $a)
						default:
							$pb.skip(input, wire);
					}
				}
				$(for f in finish join($['\r']) => $f)
			}

			export function $(ctx.func("deserialize"))$(ctx.de_params(quote!(input: $pinput))): Ty {
				$out_decl
				$(layout::call(quote!($(ctx.func("deserialize_extend"))), extend_args));
				$(for c in checks join($['\r']) => $c)
				return out;
			}

			export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
				$size_body
			}
		})
	}
}

impl StructCodegen<JavaScript, TsDefault> for Message {
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_declaration(ctx)
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		let fields = view(native).ok_or_else(|| anyhow!("malformed message"))?;
		let given = entries(&fields, c)?;
		let mut parts = Vec::new();
		for (f, e) in &given {
			let value = (cx.lower)(e)?;
			parts.push(match f.label {
				Label::Oneof(g) => {
					let member = layout::record(
						quote!(),
						vec![
							quote!(kind: $(quoted(cx.names.variant(id, f.name.as_str())))),
							quote!(value: $value),
						],
					);
					layout::field(&cx.names.field(id, g), member)
				}
				_ => layout::field(&cx.names.field(id, f.name.as_str()), value),
			});
		}
		for f in &fields {
			if matches!(f.label, Label::Implicit) && !given.iter().any(|(g, _)| g.name == f.name) {
				let value = (cx.lower)(&zero(cx.elab, f.ty.target)?)?;
				parts.push(layout::field(&cx.names.field(id, f.name.as_str()), value));
			}
		}
		Ok(layout::record(quote!(), parts))
	}
}
