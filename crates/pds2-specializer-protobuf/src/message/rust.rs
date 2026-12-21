use anyhow::{Result, anyhow, bail, ensure};
use genco::lang::{Rust, rust};
use genco::prelude::*;

use pds2_core::generator::layout::{self, Layout};
use pds2_core::specializer::{
	CodecCx, FunctionCodegen, RustCodecCx, RustCx, RustRepr, RustWireCodec, Scalar,
};

use super::{Label, Message, MessageField, Plan, Wire, Zero, embedded_message, plan, whole};

impl Message {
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
				Ok(Some((
					check,
					names.codec_fn(msg, "deserialize_extend", None),
					args,
				)))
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
		let out_arg = if fields.is_empty() {
			quote!(_out: &mut Ty)
		} else {
			quote!(out: &mut Ty)
		};
		let deserialize = if required.is_empty() {
			quote! {
				$(sig(quote!(pub fn $(ctx.func("deserialize_extend"))), vec![out_arg], quote!(()))) {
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
			let within =
				|head: rust::Tokens, stmts: Vec<rust::Tokens>| quote!($head $(layout::block(stmts)));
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
		let ser_out = if ser.is_empty() { "_output" } else { "output" };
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

			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(_0: &Ty, $ser_out: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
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
