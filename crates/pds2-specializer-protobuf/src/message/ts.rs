use anyhow::{Result, anyhow, bail, ensure};
use genco::Tokens;
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use pds2_core::generator::layout::{self, Layout};
use pds2_core::mir::{Expr, TypeKind, Value};
use pds2_core::specializer::{
	CodecCx, Direction, FunctionCodegen, Scalar, TsCodecCx, TsCx, TsDefault, TsWireCodec,
};

use super::{Label, Message, MessageField, Plan, Wire, Zero, embedded_message, plan, whole, zero};

fn params<L: Layout>(first: Tokens<L>, args: Tokens<L>, rest: Vec<Tokens<L>>) -> Tokens<L> {
	let list: Vec<Tokens<L>> = std::iter::once(first)
		.chain((!args.is_empty()).then_some(args))
		.chain(rest)
		.collect();
	quote!(($(for p in list join(, ) => $p)))
}

impl Message {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		ctx.own_io(Direction::Input)?;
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
			.map(|i| {
				Ok(layout::field(
					&ctx.core.field(fields[i].name.as_str()),
					zero_lit(i)?,
				))
			})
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
					let lit = (ctx.core.lower)(
						&ctx.core.elab.build(tag, &Expr::Const(Value::Signed(0)))?,
						false,
					)?;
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
				ctx.core
					.params
					.iter()
					.map(|(n, _)| quote!($(ctx.core.arg(n.as_str())))),
			)
			.chain([quote!(out)])
			.collect();
		let missing = ctx
			.core
			.names
			.item(ctx.core.thrown_id("MissingRequiredField")?, "Error");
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

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Message {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}
