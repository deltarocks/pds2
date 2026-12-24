pub mod codec;
mod expr;
mod meta;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::definition::{self, DefinitionUse};
use crate::generator::{GeneratorOutput, common, layout};
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::{self, Expr, Type, TypeKind, TypeMap, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::{
	CheckCx, CodeCx, IoRequirements, Names, NativeCx, Registry, TsCx, TsDefault, repr_name,
	ts_narrowed, ts_size_context,
};

use expr::{
	args_passing, args_passing_list, lower, read_or_const_reference, ts_match_branch,
	ts_match_test,
};
use meta::{Tokens, TsMeta};

pub type TypescriptFiles = BTreeMap<PathBuf, js::Tokens>;

pub fn generator(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	generate(input, output, reg, &[])
}

pub fn generate(
	input: &mir::TypeMap,
	output: &mut GeneratorOutput,
	reg: &Registry,
	definitions: &[DefinitionUse],
) -> Result<()> {
	let mut files = types(input, reg)?;
	definition::generate_typescript(input, definitions, reg, &mut files)?;
	for (path, tokens) in files {
		let text = crate::generator::render(&tokens)
			.with_context(|| format!("formatting {}", path.display()))?;
		output.insert(path, text);
	}
	Ok(())
}

fn types(input: &mir::TypeMap, reg: &Registry) -> Result<TypescriptFiles> {
	let mut files = TypescriptFiles::new();
	common::check_nominals(input)?;
	let root = TsMeta::new(input, reg)?;
	let virtuals_used = common::virtuals_used(input);
	let elab = Elaborator::new(input, reg);
	let elaborated = common::elaborate(&elab)?;
	common::validate_exprs(input, input.0.keys().copied(), |e| lower(&root, e, true))?;

	for (id, ty) in &input.0 {
		let meta = root.at(*id);
		let has_args = !ty.params.is_empty();
		let param_ty = |par: TypeId| -> Tokens {
			if par.is_valid() {
				Names::ty(&meta, par)
			} else {
				quote!(number)
			}
		};
		let args_struct = quote!();
		let args_param = || -> Tokens {
			if !has_args {
				return quote!();
			}
			let params: Vec<Tokens> = ty
				.params
				.iter()
				.map(|(name, par)| quote!($(common::arg_local(name)): $(param_ty(*par))))
				.collect();
			quote!($(for p in params join(, ) => $p))
		};
		let body: Tokens = match &ty.kind {
			TypeKind::Alias(target) => {
				let de_args: Vec<Tokens> = std::iter::once(quote!(input))
					.chain(args_passing_list(&meta, target))
					.collect();
				let extra = args_param();
				let brand = ty.nominal.then(|| ty.name.readable_name());
				let declaration = quote! {
					export type Ty = $(Names::ty(&meta, target.target))$(if let Some(b) = &brand => $[' ']& { readonly __brand: $(quoted(b.as_str())) });
				};
				let functions = |meta: &TsMeta, suffix: &str| -> Tokens {
					let bounds = meta.requirements(*id);
					let pinput = &ts_narrowed(meta.io_type("Input"), &bounds.input);
					let poutput = &ts_narrowed(meta.io_type("Output"), &bounds.output);
					quote! {
						export function serialize$suffix(value: Ty, output: $poutput): void {
							$(Names::serialize(meta, target.target))(value, output);
						}

						export function deserialize$suffix(input: $pinput$(if !extra.is_empty() => , $(&extra))): Ty {
							return $(layout::call(Names::deserialize(meta, target.target), de_args.clone()))$(if ty.nominal => $[' ']as Ty);
						}

						export function size_of$suffix(value: Ty$(ts_size_context(&bounds.size))): number {
							return $(Names::sized(meta, target.target, quote!(value)));
						}
					}
				};
				let set: Vec<&str> = meta.codecs.get(*id).iter().map(Ident::as_str).collect();
				let coded = !common::supported_codecs::<TsDefault>(input, reg, *id).is_empty();
				let mut parts = vec![declaration];
				if !coded {
					parts.push(functions(&meta, ""));
				}
				for codec in &set {
					parts.push(functions(
						&meta.with_codec(*id, Some(codec)),
						&format!("_{codec}"),
					));
				}
				if let [codec] = *set {
					parts.push(plain_names(codec));
				}
				layout::paragraphs(parts)
			}
			TypeKind::Native(native) => match &native.specializer {
				Some((specializer, variant)) => {
					let Some(codegen) = reg.codegen_as::<TsDefault>(native) else {
						anyhow::bail!("no typescript codegen for specializer {specializer:?}");
					};
					let args_struct_gen = || args_struct.clone();
					let pass_args = |u: &Type| -> Tokens {
						if input[u.target].params.is_empty() {
							quote!()
						} else {
							args_passing(&meta, u)
						}
					};
					let virtual_used =
						|name: &str| virtuals_used.contains(&(*id, Ident::new(name)));
					let with = |meta: &TsMeta,
					            run: &dyn Fn(&TsCx) -> Result<Tokens>|
					 -> Result<Tokens> {
						let bounds = &meta.requirements(*id);
						run(&TsCx {
							requirements: IoRequirements {
								input: &bounds.input,
								output: &bounds.output,
								size: &bounds.size,
							},
							core: NativeCx {
								id: *id,
								variant,
								native,
								params: &ty.params,
								names: meta,
								types: input,
								elab: &elab,
								lower: &|e, from_locals| lower(meta, e, from_locals),
								match_branch: &|subject, pat, body| {
									ts_match_branch(meta, subject, pat, body)
								},
								match_test: &|subject, pat| ts_match_test(meta, subject, pat),
							},
							code: CodeCx {
								args_struct: &args_struct_gen,
								args_param: &args_param,
								pass_args: &pass_args,
								exprs: elaborated.exprs(*id),
								cast_to: elaborated.cast_to(*id),
								virtual_used: &virtual_used,
								read: &|v, from_locals| {
									read_or_const_reference(meta, from_locals, v, TypeId::default())
								},
							},
						})
					};
					let functions = reg.functions_as::<TsDefault>(native);
					if functions.is_empty() {
						with(&meta, &|ctx| codegen.generate(ctx))
							.with_context(|| format!("typescript codegen for {:?}", ty.name))?
					} else {
						let set: Vec<&str> =
							meta.codecs.get(*id).iter().map(Ident::as_str).collect();
						let mut parts = vec![
							with(&meta, &|ctx| codegen.declare(ctx))
								.with_context(|| format!("declaration of {:?}", ty.name))?,
						];
						for codec in &set {
							let (_, of_codec) = functions
								.iter()
								.find(|(name, _)| name == codec)
								.with_context(|| format!("{:?} has no codec {codec}", ty.name))?;
							parts.push(
								with(&meta.with_codec(*id, Some(codec)), &|ctx| {
									of_codec.functions(ctx)
								})
								.with_context(|| format!("{codec} functions of {:?}", ty.name))?,
							);
						}
						if let [codec] = *set {
							parts.push(plain_names(codec));
						}
						layout::paragraphs(parts)
					}
				}
				None if native.is_error => quote!(export type Ty = unknown;),
				None if !meta.codecs.contains(*id) => {
					let module = quoted(format!("{}pds_native.ts", meta.up()));
					quote!(export type Ty = ReturnType<typeof import($module).$(meta.name_str(*id)).deserialize>;)
				}
				None => {
					let native_import =
						&js::import(format!("{}pds_native.ts", meta.up()), meta.name_str(*id));
					quote! {
						export type Ty = ReturnType<typeof $native_import.deserialize>;
						export const serialize = $native_import.serialize;
						export const deserialize = $native_import.deserialize;
						export const size_of = $native_import.size_of;
						$(for codec in meta.codecs.get(*id) join($['\r']) =>
							export {
								deserialize as deserialize_$(codec.as_str()),
								serialize as serialize_$(codec.as_str()),
								size_of as size_of_$(codec.as_str()),
							};
						)
					}
				}
			},
		};
		files.insert(root.modules.file(*id, "ts").into(), body);
	}

	for (path, children) in root.modules.dirs(input.0.keys().copied()) {
		let exports = children.iter().map(|(m, is_dir)| {
			let file = if *is_dir {
				format!("./{}/mod.ts", m.stem)
			} else {
				format!("./{}.ts", m.stem)
			};
			quote!(export * as $(&m.ident) from $(quoted(file));)
		});
		let index: Tokens = quote!($(for e in exports join($['\r']) => $e));
		let stems: Vec<&str> = path.iter().map(|m| m.stem.as_str()).collect();
		let file = if stems.is_empty() {
			"mod.ts".to_owned()
		} else {
			format!("{}/mod.ts", stems.join("/"))
		};
		files.insert(file.into(), index);
	}
	Ok(files)
}

fn plain_names(codec: &str) -> Tokens {
	quote! {
		export {
			deserialize_$codec as deserialize,
			serialize_$codec as serialize,
			size_of_$codec as size_of,
		};
	}
}

fn test_value(meta: &TsMeta, e: &Expr) -> Result<Tokens> {
	Ok(match e {
		Expr::Const(Value::Bytes(b)) => {
			quote!(new Uint8Array([$(for b in b join(, ) => $(format!("{b:#04x}")))]))
		}
		Expr::Const(Value::String(s)) => quote!($(quoted(s.as_str()))),
		Expr::Const(Value::Bool(b)) => quote!($(b.to_string())),
		Expr::Const(v) => bail!("{v:?} has no type, cast one side of the check"),
		e => lower(meta, e, false)?,
	})
}

pub(crate) fn test_file(
	input: &TypeMap,
	reg: &Registry,
	tests: &[mir::test::Test],
) -> Result<Tokens> {
	let root = &TsMeta::new(input, reg)?;
	let elab = Elaborator::new(input, reg);
	let lower_value = |e: &Expr| lower(root, e, false);
	let requirement = |id: TypeId, codec: Option<&str>, direction| {
		root.requirements_in(id, codec).first_text(direction)
	};
	let assert_equals = &quote!($(js::import("@std/assert", "assertEquals")));
	let mut fns = Vec::new();
	let mut names = BTreeSet::new();
	for test in tests {
		let mut name = test.name();
		let mut n = 2;
		while !names.insert(name.clone()) {
			name = format!("{} {n}", test.name());
			n += 1;
		}
		let mut body: Vec<Tokens> = Vec::new();
		let mut seen = BTreeSet::new();
		for outcome in mir::test::evaluate(input, reg, test)? {
			let label = outcome.label.as_str();
			let cx = CheckCx {
				requirement: &requirement,
				repr: &repr_name::<TsDefault>(),
				elab: &elab,
				names: root,
				lower: &lower_value,
				label,
			};
			for call in &outcome.calls {
				if !seen.insert(format!("{:?} {:?} {:?}", call.callee, call.args, call.ty)) {
					continue;
				}
				let Some(function) = reg.function(
					call.callee.library.as_ref().map(Ident::as_str),
					call.callee.name.as_str(),
				) else {
					continue;
				};
				let Some(check) = function
					.ts_check(&cx, call)
					.with_context(|| format!("test({}) {label}: {}", test.name(), call.callee))?
				else {
					continue;
				};
				body.push(check);
			}
			if let mir::test::Verdict::Equal { actual, expected } = &outcome.verdict {
				let actual = test_value(root, actual)?;
				let expected = test_value(root, expected)?;
				body.push(quote!($assert_equals($actual, $expected, $(quoted(label)));));
			}
		}
		fns.push(quote! {
			Deno.test($(quoted(&name)), () => {
				$(for b in body join ($['\r']) => $b)
			});
		});
	}
	Ok(layout::paragraphs(fns))
}
