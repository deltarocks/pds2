use anyhow::{Result, anyhow, bail};
use genco::prelude::*;
use pds2_core::lang::{JavaScript, js};

use crate::natives::{is_constant, sized_count};
use pds2_core::ast::FieldRefSegment;
use pds2_core::generator::layout;
use pds2_core::mir;
use pds2_core::specializer::{CodecCx, FunctionCodegen, TsCodecCx, TsCx, TsDefault, TsWireCodec};

use super::{ArmMatch, TagView, Union, arm_conds, binds_tag, view};

impl<C: TsWireCodec> FunctionCodegen<JavaScript, C, TsDefault> for Union {
	fn functions(&self, ctx: &TsCx) -> Result<js::Tokens> {
		self.ts_codec_functions(&ctx.of_codec::<C>())
	}
}

impl Union {
	fn ts_codec_functions(&self, ctx: &TsCodecCx) -> Result<js::Tokens> {
		let u = view(ctx.core.native).ok_or_else(|| anyhow!("malformed union"))?;
		let input = ctx.core.types;
		let names = ctx.core.names;
		let pinput = &ctx.input();
		let poutput = &ctx.output();
		let perror = &ctx.core.runtime("errors");
		let never = |ty: &mir::Type| ctx.core.elab.reg.is_never(ctx.core.types, ty.target);
		let default = u.default.filter(|(_, ty)| !never(ty));
		let is_empty = u.arms.iter().all(|(_, _, ty)| never(ty)) && default.is_none();
		let truthy = input[ctx.core.id].ts_bool.as_ref();
		let subject: js::Tokens = match truthy {
			Some(_) => quote!(_0),
			None => quote!(_0.kind),
		};
		let conds = arm_conds(&ctx.core, &ctx.code, &u)?;
		let error = |kind: &str, _message: &str| quote!(new $perror.$kind.Error());
		let read_tag = match u.tag {
			TagView::External(f) => {
				let tag_param = match f.0.first().map(|i| &i.segment) {
					Some(FieldRefSegment::Arg(name)) => name.clone(),
					other => bail!("union tag should be an argument by codegen: {other:?}"),
				};
				quote!(const __tag = $(ctx.core.arg(tag_param.as_str()));)
			}
			TagView::Inline(t) => quote! {
				const __tag = $(ctx.deserialize_call(t));
			},
		};
		let write_tag = match u.tag {
			TagView::External(_) => quote!(),
			TagView::Inline(t) if u.default_tag.is_some() => quote! {
				const __tag = virtual_tag(_0);
				$(names.serialize(t.target))(__tag, output);
			},
			TagView::Inline(t) => quote! {
				$(names.serialize(t.target))(virtual_tag(_0), output);
			},
		};
		let tag_own_size = match u.tag {
			TagView::External(_) => None,
			TagView::Inline(t) => Some(quote!($(names.sized(t.target, quote!(virtual_tag(_0)))))),
		};
		let size_value = |value: Option<js::Tokens>| match (&tag_own_size, value) {
			(Some(tag), Some(value)) => layout::fill(
				vec![tag.clone(), value],
				"+",
				3 * layout::TS_TAB + "return ".len(),
				3,
				quote!(;),
			),
			(Some(tag), None) => quote!($tag;),
			(None, Some(value)) => quote!($value;),
			(None, None) => quote!(0;),
		};

		let mut ser: Vec<js::Tokens> = Vec::new();
		let mut size: Vec<js::Tokens> = Vec::new();
		let mut de: Vec<js::Tokens> = Vec::new();
		let case = |kind: &js::Tokens, stmts: Vec<js::Tokens>| -> js::Tokens {
			let stmts: Vec<js::Tokens> = stmts.into_iter().filter(|s| !s.is_empty()).collect();
			let mut out = quote!(case $kind:);
			out.indent();
			for s in stmts {
				out.append(s);
				out.push();
			}
			out.unindent();
			out
		};
		for ((matcher, variant, vty), assert_cond) in u.arms.iter().zip(conds) {
			if never(vty) {
				let thrown = quote!(return $(ctx.deserialize_call(vty)););
				de.push(match matcher {
					ArmMatch::Const(_) => quote! {
						if ($(assert_cond.clone())) {
							$thrown
						}
					},
					ArmMatch::Pattern(pat) => (ctx.core.match_branch)(quote!(__tag), pat, thrown)?,
				});
				continue;
			}
			let kind: js::Tokens = match truthy {
				Some(t) => quote!($((t == *variant).to_string())),
				None => quote!($(quoted(ctx.core.variant(variant.as_str())))),
			};
			let unit: js::Tokens = match truthy {
				Some(_) => kind.clone(),
				None => quote!({ kind: $(&kind) }),
			};
			if input.is_void(vty.target) {
				ser.push(case(&kind, vec![quote!(return;)]));
				size.push(case(&kind, vec![quote!(return $(size_value(None)))]));
				match matcher {
					ArmMatch::Const(_) => {
						de.push(quote! {
							if ($(assert_cond.clone())) {
								return $(&unit);
							}
						});
					}
					ArmMatch::Pattern(pat) => {
						de.push((ctx.core.match_branch)(
							quote!(__tag),
							pat,
							quote!(return $(&unit);),
						)?);
					}
				}
			} else {
				let check = match sized_count(ctx.core.types, vty).filter(|e| is_constant(e)) {
					Some(count) => {
						let call = layout::call(
							names.item(vty.target, "check_count"),
							vec![quote!(_0.value), (ctx.code.read)(count, false)],
						);
						quote!($call;)
					}
					None => quote!(),
				};
				ser.push(case(
					&kind,
					vec![
						check,
						quote!($(names.serialize(vty.target))(_0.value, output);),
						quote!(return;),
					],
				));
				size.push(case(
					&kind,
					vec![
						quote!(return $(size_value(Some(quote!($(names.sized(vty.target, quote!(_0.value)))))))),
					],
				));
				let built = layout::record_within(
					quote!(),
					vec![
						quote!(kind: $(&kind)),
						quote!(value: $(ctx.deserialize_call(vty))),
					],
					layout::TS_WIDTH - 2 * layout::TS_TAB - "return {  };".len(),
				);
				match matcher {
					ArmMatch::Const(_) => {
						de.push(quote! {
							if ($(assert_cond.clone())) {
								return $built;
							}
						});
					}
					ArmMatch::Pattern(pat) => {
						de.push((ctx.core.match_branch)(quote!(__tag), pat, quote!(return $built;))?);
					}
				}
			}
		}
		let de_default = if let Some((_, dty)) = u.default.filter(|(_, ty)| never(ty)) {
			quote!(return $(ctx.deserialize_call(dty));)
		} else if let Some((dname, dty)) = default {
			let kind: js::Tokens = quote!($(quoted(ctx.core.variant(dname.as_str()))));
			if input.is_void(dty.target) {
				ser.push(case(&kind, vec![quote!(return;)]));
				size.push(case(&kind, vec![quote!(return $(size_value(None)))]));
				quote!(return { kind: $(&kind), tag: __tag };)
			} else {
				let mut stmts = Vec::new();
				if u.default_tag.is_some() {
					for cond in arm_conds(&ctx.core, &ctx.code, &u)? {
						stmts.push(quote! {
							if ($cond) {
								throw $(error("TagMismatch", ""));
							}
						});
					}
				}
				stmts.push(quote!($(names.serialize(dty.target))(_0.value, output);));
				stmts.push(quote!(return;));
				ser.push(case(&kind, stmts));
				size.push(case(
					&kind,
					vec![
						quote!(return $(size_value(Some(quote!($(names.sized(dty.target, quote!(_0.value)))))))),
					],
				));
				let mut parts = vec![quote!(kind: $(&kind))];
				if u.default_tag.is_none() {
					parts.push(quote!(tag: __tag));
				}
				parts.push(quote!(value: $(ctx.deserialize_call(dty))));
				let built = layout::record_within(
					quote!(),
					parts,
					layout::TS_WIDTH - layout::TS_TAB - "return {  };".len(),
				);
				quote!(return $built;)
			}
		} else {
			quote!(throw $(error("NoArmMatched", "no union arm matches the tag"));)
		};

		let de_params = ctx.de_params(quote!(input: $pinput));
		Ok(if is_empty {
			quote! {
				export function $(ctx.func("serialize"))(_0: Ty, _output: $poutput): void {
					throw $(error("EmptyUnion", "empty union"));
				}

				export function $(ctx.func("deserialize"))$(&de_params): Ty {
					$read_tag
					$(if binds_tag(ctx.core.native) => const b_tag = __tag;)
					$(for b in &de join($['\r']) => $b)
					$(&de_default)
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					throw $(error("EmptyUnion", "empty union"));
				}
			}
		} else {
			quote! {
				export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
					$write_tag
					switch ($(&subject)) $(layout::block(ser))
				}

				export function $(ctx.func("deserialize"))$(&de_params): Ty {
					$read_tag
					$(if binds_tag(ctx.core.native) => const b_tag = __tag;)
					$(for b in &de join($['\r']) => $b)
					$de_default
				}

				export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
					switch ($(&subject)) $(layout::block(size))
				}
			}
		})
	}
}
