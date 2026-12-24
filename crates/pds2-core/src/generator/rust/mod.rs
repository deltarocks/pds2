pub mod ahead;
pub mod codec;
mod defs;
mod errors;
mod expr;
mod meta;
pub mod size;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::lang::Rust;
use genco::lang::rust::import;
use genco::prelude::*;
use heck::ToUpperCamelCase as _;
use rust::Tokens;

use crate::ast::Ident;
use crate::generator::GeneratorOutput;
use crate::generator::common;
use crate::generator::demand::unit;
use crate::generator::layout::{self, Layout as _, use_as};
use crate::generator::naming::{self, Case, Scope};
use crate::generator::requirements;
use crate::generator::split::Split;
use crate::generator::views;
use crate::hir::TypeId;
use crate::mir::{self, Expr, Type, TypeKind};
use crate::specializer::expr::Elaborator;
use crate::specializer::{
	CodeCx, IoRequirements, Names, NativeCx, Registry, RustBacking, RustCx, RustView, repr_name,
};

pub use defs::DefinitionRustCtx;
pub(crate) use defs::test_module;
pub use meta::{RustCalls, RustNames};
pub(crate) use meta::{Owned, Represented};

use defs::definition_extras;
use expr::{args_passing, lower, operand, read_or_const, rust_match_branch, rust_match_test};
use meta::{Loc, Mode, RustMeta};

type Dir = (Option<usize>, Vec<naming::Module>);

#[derive(Default)]
struct DirItems {
	mods: Vec<(String, Tokens)>,
	uses: Vec<Tokens>,
}

pub fn generator(input: &mir::TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	generate(input, output, reg, None, &[])
}

pub fn generate(
	input: &mir::TypeMap,
	output: &mut GeneratorOutput,
	reg: &Registry,
	split: Option<&Split>,
	definitions: &[crate::definition::DefinitionUse],
) -> Result<()> {
	let meta = RustMeta::new(input, reg, split)?;
	let (mut extras, files) = definition_extras(&meta, reg, definitions)?;
	let view_repr = repr_name::<RustView>();
	let has_view = match input.2.get(&Ident::new(&view_repr)) {
		Some(output) => {
			ensure!(
				output.trim_start_matches("./").trim_end_matches('/') == "view",
				"repr({view_repr}) is output to \"./view\", not {output:?}"
			);
			true
		}
		None => false,
	};
	let plan = has_view
		.then(|| view_plan(&meta, input, reg))
		.transpose()?;
	let root: Dir = (
		meta.layout.as_ref().map(|_| crate::generator::split::ROOT),
		vec![],
	);
	let mut metas = vec![&meta];
	if let Some((view_meta, _, _)) = &plan {
		metas.push(view_meta);
	}
	let root_extras = errors::collect_codec_errors(&meta, &metas, input, reg, &root)?;
	extras.entry(root).or_default().extend(root_extras);
	let ids: Vec<TypeId> = input.0.keys().copied().collect();
	let mut more: BTreeMap<Dir, DirItems> = BTreeMap::new();
	if let Some((view_meta, view_ids, view_more)) = &plan {
		let krates: BTreeSet<Option<usize>> = match &meta.layout {
			None => BTreeSet::from([None]),
			Some(layout) => view_ids
				.iter()
				.map(|id| view_meta.located(*id).0)
				.chain(view_more.keys().map(|(k, _)| *k))
				.filter(|k| k.is_some_and(|k| layout.crates[k].module.is_none()))
				.collect(),
		};
		for krate in krates {
			more.entry((krate, vec![])).or_default().mods.push((
				"view".to_owned(),
				quote!(
					pub mod view;
				),
			));
		}
	}
	for (dir, file, _) in &files {
		more.entry(dir.clone())
			.or_default()
			.mods
			.push((file.name.clone(), file.declaration.clone()));
	}
	let elab = &Elaborator::new(input, reg);
	let view_elab = &Elaborator::new(input, reg);
	let scratch = &mut GeneratorOutput::default();
	emit(&meta, elab, input, reg, &ids, "", &mut extras.clone(), BTreeMap::new(), scratch)?;
	if let Some((view_meta, view_ids, _)) = &plan {
		let (extras, more) = (&mut extras.clone(), BTreeMap::new());
		emit(view_meta, view_elab, input, reg, view_ids, "view", extras, more, scratch)?;
	}
	meta.demand.resolve();
	emit(&meta, elab, input, reg, &ids, "", &mut extras, more, output)?;
	for ((krate, path), file, tokens) in files {
		let stems: Vec<&str> = path
			.iter()
			.map(|m| m.stem.as_str())
			.chain([file.name.as_str()])
			.collect();
		let name = meta.dir_file(krate, &format!("{}.rs", stems.join("/")));
		ensure!(
			!output.contains_key(&name),
			"{} is taken by a module, rename the type that generates it",
			name.display()
		);
		output.insert(name, crate::generator::render(&tokens)?);
	}
	if let Some((view_meta, view_ids, view_more)) = plan {
		emit(
			&view_meta,
			view_elab,
			input,
			reg,
			&view_ids,
			"view/",
			&mut BTreeMap::new(),
			view_more,
			output,
		)?;
	}
	match (split, &meta.layout) {
		(Some(split), Some(layout)) => layout.finish(split, &meta.deps.borrow(), output),
		_ => Ok(()),
	}
}

#[allow(clippy::too_many_arguments)]
fn mod_files(
	meta: &RustMeta,
	ids: &[TypeId],
	exports: &BTreeMap<TypeId, bool>,
	reexports: &BTreeMap<TypeId, TypeId>,
	dir: &str,
	extras: &mut BTreeMap<Dir, Vec<Tokens>>,
	mut more: BTreeMap<Dir, DirItems>,
	output: &mut GeneratorOutput,
) -> Result<()> {
	let mut dirs: BTreeMap<Dir, BTreeMap<naming::Module, bool>> = BTreeMap::new();
	if meta.layout.is_none() {
		dirs.entry((None, vec![])).or_default();
	}
	for key in extras.keys().filter(|(_, path)| path.is_empty()) {
		dirs.entry(key.clone()).or_default();
	}
	for key in more.keys() {
		dirs.entry(key.clone()).or_default();
	}
	for id in ids {
		let (krate, path) = meta.located(*id);
		dirs.entry((krate, vec![])).or_default();
		for i in 0..path.len() {
			dirs.entry((krate, path[..i].to_vec()))
				.or_default()
				.insert(path[i].clone(), i + 1 < path.len());
		}
	}
	for (id, nominal) in exports {
		let (krate, path) = meta.located(*id);
		let (parent, last) = path.split_at(path.len() - 1);
		let m = &last[0];
		let ty = m.ty.as_ref().expect("a type module has a type name");
		more.entry((krate, parent.to_vec()))
			.or_default()
			.uses
			.push(if *nominal {
				quote!(pub use self::$(&m.ident)::$ty;)
			} else {
				quote!(pub use self::$(&m.ident)::Ty as $ty;)
			});
	}
	let mut aliased: BTreeMap<(Dir, naming::Module), TypeId> = BTreeMap::new();
	for (alias, target) in reexports {
		let (krate, path) = meta.located(*alias);
		let (parent, last) = path.split_at(path.len() - 1);
		aliased.insert(((krate, parent.to_vec()), last[0].clone()), *target);
	}
	for ((krate, path), children) in dirs {
		let mut idents = BTreeSet::new();
		for m in children.keys() {
			if !idents.insert(m.ident.as_str()) {
				bail!(
					"two modules are named {:?} in {}",
					m.ident,
					meta.dir_file(krate, dir).display()
				);
			}
		}
		let loc = Loc {
			krate,
			path: path.iter().map(|m| m.ident.clone()).collect(),
		};
		let at = match meta.mode {
			Mode::Owned => meta.at(loc),
			_ => meta.at(loc.view()),
		};
		let key = (krate, path);
		let mut items = more.remove(&key).unwrap_or_default();
		let extra = extras.remove(&key).unwrap_or_default();
		for (m, is_dir) in &children {
			if let Some(target) = aliased.get(&(key.clone(), m.clone())) {
				ensure!(!is_dir, "alias {:?} has nested modules", m.ident);
				let module = match &at.mode {
					Mode::View(v) if v.same(*target) && !v.standalone.contains(target) => {
						at.owned_module(*target)
					}
					_ => at.home(*target),
				};
				items.uses.push(use_as(at.rel(&module), &m.ident));
				continue;
			}
			let decl = if !m.needs_path() {
				quote!(pub mod $(&m.ident);)
			} else {
				let file = if *is_dir {
					format!("{}/mod.rs", m.stem)
				} else {
					format!("{}.rs", m.stem)
				};
				quote! {
					#[path = $(quoted(file))]
					pub mod $(&m.ident);
				}
			};
			items.mods.push((m.ident.clone(), decl));
		}
		items.mods.sort_by(|a, b| {
			a.0.trim_start_matches("r#")
				.cmp(b.0.trim_start_matches("r#"))
		});
		items
			.uses
			.sort_by_cached_key(|u| crate::generator::imports::use_order(&Rust::text(u)));
		let stems: Vec<&str> = key.1.iter().map(|m| m.stem.as_str()).collect();
		let file = match (krate, stems.is_empty()) {
			(Some(k), true) if dir.is_empty() => meta
				.layout
				.as_ref()
				.expect("crates come from a layout")
				.crates[k]
				.root_file(),
			(_, true) => meta.dir_file(krate, &format!("{dir}mod.rs")),
			(_, false) => meta.dir_file(krate, &format!("{dir}{}/mod.rs", stems.join("/"))),
		};
		let tokens: Tokens = layout::paragraphs([
			layout::lines(items.mods.into_iter().map(|(_, d)| d)),
			layout::lines(items.uses),
			layout::paragraphs(extra),
		]);
		output.insert(
			file,
			crate::generator::render(&tokens).expect("formatting should succeed"),
		);
	}
	if let Some(((_, path), _)) = extras.iter().next() {
		let path: Vec<&str> = path.iter().map(|m| m.ident.as_str()).collect();
		bail!(
			"definition output for module {:?} has no place to go",
			path.join("::")
		);
	}
	Ok(())
}

fn view_plan<'a>(
	owned: &RustMeta<'a>,
	input: &mir::TypeMap,
	reg: &'a Registry,
) -> Result<(RustMeta<'a>, Vec<TypeId>, BTreeMap<Dir, DirItems>)> {
	let view_codecs = common::codecs::<RustView>(input, reg)?;
	let view_requirements = requirements::analyze::<RustView>(input, reg, &view_codecs)?;
	let set = Rc::new(views::analyze(input, reg, &owned.boxed, owned.owned)?);
	if let Some(id) = set.included.iter().find(|id| owned.move_only.contains(id)) {
		bail!(
			"views can't include {}: it holds a move-only value (such as a resource)",
			input[*id].name.readable_name()
		);
	}
	let meta = owned.with_view(set.clone(), view_codecs, view_requirements)?;
	for id in input.0.keys() {
		if let Some(m) = meta.located(*id).1.first().filter(|m| m.ident == "view") {
			bail!(
				"a top-level {:?} module clashes with the generated views",
				m.ident
			);
		}
	}
	let ids: Vec<TypeId> = set
		.included
		.iter()
		.copied()
		.filter(|id| set.emitted(*id))
		.collect();
	let mut tops: BTreeMap<Option<usize>, BTreeSet<String>> = BTreeMap::new();
	for id in &ids {
		let (krate, path) = meta.located(*id);
		let names = tops.entry(krate).or_default();
		names.insert(path[0].ident.clone());
		names.extend(path[0].ty.clone());
	}
	let mut more: BTreeMap<Dir, DirItems> = BTreeMap::new();
	for (name, id) in &set.roots {
		let alias = Scope::empty(Case::Snake).get(name);
		let krate = meta.located(*id).0;
		if tops.get(&krate).is_some_and(|t| t.contains(&alias)) {
			continue;
		}
		let root = meta.at(Loc {
			krate,
			path: vec!["view".to_owned()],
		});
		let module = if set.same(*id) {
			root.owned_module(*id)
		} else {
			root.view_module(*id)
		};
		more.entry((krate, vec![]))
			.or_default()
			.uses
			.push(use_as(root.rel(&module), &alias));
	}
	Ok((meta, ids, more))
}

fn codec_set<'m>(meta: &'m RustMeta, id: TypeId) -> Vec<Option<&'m str>> {
	meta.codecs
		.get(id)
		.iter()
		.map(|c| Some(c.as_str()))
		.collect()
}

fn codec_suffixed(name: &str, codec: Option<&str>) -> String {
	match codec {
		Some(codec) => format!("{name}_{codec}"),
		None => name.to_owned(),
	}
}

fn codec_aliases(meta: &RustMeta, id: TypeId, set: &[Option<&str>]) -> Option<Tokens> {
	let [Some(default)] = *set else {
		return None;
	};
	if !meta.demand.is_final() {
		return None;
	}
	let all = meta.wants(id, &unit(default));
	let names: Vec<Tokens> = ["deserialize", "serialize", "size_of"]
		.into_iter()
		.map(|name| (name, codec_suffixed(name, Some(default))))
		.filter(|(_, function)| all || meta.wants(id, function))
		.map(|(name, function)| quote!($function as $name))
		.collect();
	match names.as_slice() {
		[] => None,
		[one] => Some(quote!(pub use self::$one;)),
		[one, two] => Some(quote!(pub use self::{$one, $two};)),
		_ => Some(quote! {
			pub use self::{
				deserialize_$default as deserialize, serialize_$default as serialize,
				size_of_$default as size_of,
			};
		}),
	}
}

fn native_functions(
	meta: &RustMeta,
	id: TypeId,
	lt: &Tokens,
	args_param: &Tokens,
) -> Result<Tokens> {
	let has_args = !Rust::text(args_param).is_empty();
	let mut parts = Vec::new();
	for codec in codec_set(meta, id).into_iter().flatten() {
		let meta = &meta.with_codec(Some(codec));
		let io = &meta.io(id, !Rust::text(lt).is_empty())?;
		let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
		let raw = meta.reg.rust_io(&meta.repr(), meta.wire(id));
		let any_lifetime = raw
			.and_then(|raw| match raw.backing? {
				RustBacking::Shared { bound, .. } => Some((raw.input(), bound)),
				RustBacking::Borrowed { .. } => None,
			})
			.filter(|_| meta.requirements(id).input.is_empty() && Rust::text(lt).is_empty());
		let deserialize = match any_lifetime {
			Some((input, bound)) => quote! {
				pub fn deserialize_$codec<'i, B: $(import(bound.0, bound.1))<'i>>(input: &mut $input<'i, B>$(if has_args => , $args_param)) -> $presult<Ty> {
					Ok(deserialize(input$(if has_args => , args))?)
				}
			},
			None => quote! {
				pub fn deserialize_$codec$(&io.de_generics)(input: &mut $pinput$(if has_args => , $args_param)) -> $presult<Ty$lt>$(&io.de_where) {
					Ok(deserialize(input$(if has_args => , args))?)
				}
			},
		};
		parts.extend([
			meta.define(&format!("serialize_{codec}"), quote! {
				pub fn serialize_$codec$(&io.ser_generics)(value: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
					Ok(serialize(value, output)?)
				}
			}),
			meta.define(&format!("deserialize_{codec}"), deserialize),
			meta.define(&format!("size_of_{codec}"), quote!(pub use self::size_of as size_of_$codec;)),
		]);
	}
	Ok(layout::paragraphs(parts))
}

fn native_view(meta: &RustMeta, id: TypeId, lt: &Tokens, args_param: &Tokens) -> Result<Tokens> {
	Ok(layout::paragraphs([
		quote! {
			pub use $(format!("crate::pds_native::view::{}", meta.name_str(id)))::*;
		},
		native_functions(meta, id, lt, args_param)?,
	]))
}

/// Types whose codecs were asked for, with the unnamed ones declared inside of them, whose names
/// start with those of the types they are in.
fn exported(
	input: &mir::TypeMap,
	reg: &Registry,
	codecs: &common::Codecs,
) -> Result<BTreeSet<(TypeId, Ident)>> {
	let mut out = BTreeSet::new();
	let mut queue = codecs.roots().to_vec();
	while let Some((id, codec)) = queue.pop() {
		if !out.insert((id, codec.clone())) {
			continue;
		}
		let owner = &input[id].name;
		for child in views::children(input, reg, id)? {
			let name = &input[child].name;
			let inside = name.path == owner.path
				&& (name.item.as_str().strip_prefix(owner.item.as_str()))
					.is_some_and(|rest| rest.starts_with('_'));
			if inside && codecs.get(child).contains(&codec) {
				queue.push((child, codec.clone()));
			}
		}
	}
	Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn emit(
	meta: &RustMeta,
	elab: &Elaborator,
	input: &mir::TypeMap,
	reg: &Registry,
	ids: &[TypeId],
	dir: &str,
	extras: &mut BTreeMap<Dir, Vec<Tokens>>,
	more: BTreeMap<Dir, DirItems>,
	output: &mut GeneratorOutput,
) -> Result<()> {
	common::check_nominals(input)?;
	let virtuals_used = common::virtuals_used(input);
	for (id, codec) in &exported(input, reg, &meta.codecs)? {
		let view = (meta.view()).is_some_and(|v| !v.same(*id) || v.standalone.contains(id));
		for name in ["serialize", "deserialize", "deserialize_extend", "size_of"] {
			let name = codec_suffixed(name, Some(codec.as_str()));
			meta.demand.root(meta.function(*id, view, &name));
		}
	}
	let elaborated = common::elaborate(elab)?;
	common::validate_exprs(input, ids.iter().copied(), |e| lower(meta, e, true))?;

	let view = meta.view();
	let lt = &if view.is_some() {
		quote!(<'i>)
	} else {
		quote!()
	};
	let mut exports = BTreeMap::new();
	let mut reexports = BTreeMap::new();

	for id in ids {
		let ty = &input[*id];
		if let Some(target) = meta.reexported(*id) {
			reexports.insert(*id, target);
			exports.insert(*id, false);
			continue;
		}
		let meta = &meta.within(*id);
		meta.demand.start_module();
		let mut declared = false;
		let has_args = !ty.params.is_empty();
		let kind = view.map(|v| v.kind(*id));
		let forward = kind == Some(views::Kind::Native);
		let standalone = view.is_some_and(|v| v.standalone.contains(id));
		let take = kind == Some(views::Kind::Same) && !standalone;
		let converts = view.is_some() && meta.owned == Owned::Default;
		let owned_items = meta.path_to(&meta.owned_module(*id), "*");
		let lt = &match standalone {
			true => quote!(),
			false => lt.clone(),
		};
		// Params with no inferred type (only ever bound to constants) fall back to a
		// plain integer.
		let param_lt = |par: TypeId| par.is_valid() && view.is_some_and(|v| !v.same(par));
		let param_ty = |par: TypeId| -> Tokens {
			if !par.is_valid() {
				quote!(usize)
			} else if view.is_some() && !param_lt(par) {
				meta.owned_path(par, "Ty")
			} else {
				meta.ty(par)
			}
		};
		let args_lt = !forward && ty.params.iter().any(|(_, p)| param_lt(*p));
		let args_struct = quote! {
			$(if has_args =>
				pub struct Args<'a$(if args_lt => , 'i)> {
					$(for (name, par) in ty.params.iter() join($['\r']) => pub $(Names::arg(meta, *id, name.as_str())): &'a $(param_ty(*par)),)
				}
			)
		};
		let args_param = &if !has_args {
			quote!()
		} else if args_lt {
			quote!(args: Args<'_, 'i>)
		} else {
			quote!(args: Args<'_>)
		};
		// args to pass when referencing `target` from generated code
		let args_of = |target: TypeId, ty: &Type| -> Tokens {
			if input[target].params.is_empty() {
				quote!()
			} else {
				args_passing(meta, ty)
			}
		};
		let def = if forward {
			native_view(meta, *id, lt, args_param)?
		} else if !ty.kind.is_native() {
			match &ty.kind {
				TypeKind::Alias(target) if ty.nominal => {
					let name = meta
						.nominal_name(*id)
						.with_context(|| format!("nominal {:?} has no type name", ty.name))?;
					declared = true;
					let mut parts = vec![match standalone {
						true => quote!(pub use $(&owned_items);),
						false => quote! {
							#[derive(Debug, Clone, PartialEq$(for d in &ty.derives => , $(d.as_str())))]
							pub struct $name(pub $(meta.ty(target.target)));
						},
					}];
					let set = codec_set(meta, *id);
					for codec in &set {
						let meta = &meta.with_codec(*codec);
						let io = &meta.io(*id, !Rust::text(lt).is_empty())?;
						let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
						parts.extend([
							meta.define(&codec_suffixed("serialize", *codec), quote! {
								pub fn $(codec_suffixed("serialize", *codec))$(&io.ser_generics)(value: &Ty, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
									$(meta.serialize(target.target))(&value.0, output)
								}
							}),

							meta.define(&codec_suffixed("deserialize", *codec), quote! {
								pub fn $(codec_suffixed("deserialize", *codec))$(&io.de_generics)(input: &mut $pinput) -> $presult<Ty>$(&io.de_where) {
									Ok($name($(meta.deserialize(target.target))(input)?))
								}
							}),

							meta.define(&codec_suffixed("size_of", *codec), quote! {
								pub fn $(codec_suffixed("size_of", *codec))$(&io.size_generics)(value: &Ty$(&io.size_context)) -> usize$(&io.size_where) {
									$(meta.sized(target.target, quote!(&value.0)))
								}
							}),
						]);
					}
					parts.extend(codec_aliases(meta, *id, &set));
					layout::paragraphs(parts)
				}
				TypeKind::Alias(target) => {
					let pass = args_of(target.target, target);
					let de_args: Vec<Tokens> = std::iter::once(quote!(input))
						.chain((!pass.is_empty()).then_some(pass))
						.collect();
					let mut parts = vec![
						args_struct.clone(),
						match standalone {
							true => quote!(pub use $(&owned_items);),
							false => quote!(pub type Ty$lt = $(meta.ty(target.target));),
						},
					];
					let set = codec_set(meta, *id);
					for codec in &set {
						let meta = &meta.with_codec(*codec);
						let io = &meta.io(*id, !Rust::text(lt).is_empty())?;
						let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
						parts.extend([
							meta.define(&codec_suffixed("serialize", *codec), quote! {
								pub fn $(codec_suffixed("serialize", *codec))$(&io.ser_generics)(value: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
									$(meta.serialize(target.target))(value, output)
								}
							}),

							meta.define(&codec_suffixed("deserialize", *codec), quote! {
								pub fn $(codec_suffixed("deserialize", *codec))$(&io.de_generics)(input: &mut $pinput$(if has_args => , $args_param)) -> $presult<Ty$lt>$(&io.de_where) {
									$(layout::call(meta.deserialize(target.target), de_args.clone()))
								}
							}),

							meta.define(&codec_suffixed("size_of", *codec), quote! {
								pub fn $(codec_suffixed("size_of", *codec))$(&io.size_generics)(value: &Ty$lt$(&io.size_context)) -> usize$(&io.size_where) {
									$(meta.sized(target.target, quote!(value)))
								}
							}),
						]);
					}
					parts.extend(codec_aliases(meta, *id, &set));
					parts.push(quote! {
						$(if view.is_some() =>
							pub fn view<'i>(value: &'i $(meta.owned_path(*id, "Ty"))) -> Ty<'i> {
								$(meta.imported(target.target, "view"))(value)
							}
						)

						$(if view.is_some_and(|v| v.moves(*id)) =>
							pub fn into_view<'i>(value: &'i mut $(meta.owned_path(*id, "Ty"))) -> Ty<'i> {
								$(meta.into_view_fn(target.target))(value)
							}
						)
					});
					layout::paragraphs(parts)
				}
				TypeKind::Native(_) => unreachable!("handled by the native branch"),
			}
		} else {
			let TypeKind::Native(native) = &ty.kind else {
				unreachable!();
			};
			match native {
				mir::NativeType {
					specializer: Some((specializer, variant)),
					..
				} => {
					let Some(codegen) = Represented::of(reg, native, view.is_some(), meta.owned)
					else {
						anyhow::bail!("no rust codegen for specializer {specializer:?}");
					};
					let set = match codec_set(meta, *id) {
						set if take || set.is_empty() => vec![None],
						set => set,
					};
					declared = !take && codegen.nominal() && meta.nominal_name(*id).is_some();
					let mut parts = Vec::new();
					for (index, codec) in set.iter().enumerate() {
						let meta = &meta.with_codec(*codec);
						let args_struct_gen = || args_struct.clone();
						let args_param_gen = || args_param.clone();
						let pass_args = |u: &Type| args_of(u.target, u);
						let virtual_used =
							|name: &str| virtuals_used.contains(&(*id, Ident::new(name)));
						let bounds = &meta.requirements(*id);
						let read = |v: &Expr, from_locals| read_or_const(meta, from_locals, v, None);
						let read_operand = |v: &Expr, from_locals| operand(meta, from_locals, v);
						let lower_expr = |e: &Expr, from_locals| lower(meta, e, from_locals);
						let match_branch = |subject, pat: &mir::Pattern, body| {
							rust_match_branch(meta, subject, pat, body)
						};
						let match_test = |subject, pat: &mir::Pattern| {
							rust_match_test(meta, subject, pat)
						};
						let ctx = RustCx {
							core: NativeCx {
								id: *id,
								variant,
								native,
								params: &ty.params,
								names: meta,
								types: input,
								elab,
								lower: &lower_expr,
								match_branch: &match_branch,
								match_test: &match_test,
							},
							code: CodeCx {
								args_struct: &args_struct_gen,
								args_param: &args_param_gen,
								pass_args: &pass_args,
								exprs: elaborated.exprs(*id),
								cast_to: elaborated.cast_to(*id),
								virtual_used: &virtual_used,
								read: &read,
							},
							operand: &read_operand,
							view: view.is_some() && !standalone,
							take,
							type_name: meta.nominal_name(*id),
							move_only: meta.move_only.contains(id),
							converts,
							requirements: IoRequirements {
								input: &bounds.input,
								output: &bounds.output,
								size: &bounds.size,
							},
						};
						let into_view = || -> Result<Tokens> {
							codegen
								.into_view(&ctx)?
								.ok_or_else(|| anyhow!("specializer {specializer:?} has no into_view"))
						};
						let part = if take {
							into_view().with_context(|| format!("into_view for {:?}", ty.name))?
						} else if let Some(codec) = codec {
							if index == 0 && standalone {
								parts.push(quote!(pub use $(&owned_items);));
							} else if index == 0 {
								parts.push(
									codegen
										.declare(&ctx)
										.with_context(|| format!("declaration of {:?}", ty.name))?,
								);
								if view.is_some_and(|v| v.moves(*id)) {
									parts.push(
										into_view().with_context(|| {
											format!("into_view for {:?}", ty.name)
										})?,
									);
								}
							}
							let functions = codegen
								.functions(reg, native, codec, &ctx)
								.with_context(|| format!("{:?} has no codec {codec}", ty.name))?
								.with_context(|| format!("{codec} functions of {:?}", ty.name))?;
							match meta.from_ir(*id, codec) {
								true => functions,
								false => meta.define(&unit(codec), functions),
							}
						} else {
							let module = codegen
								.declare(&ctx)
								.with_context(|| format!("declaration of {:?}", ty.name))?;
							match view {
								Some(v) if v.moves(*id) => {
									let into = into_view()
										.with_context(|| format!("into_view for {:?}", ty.name))?;
									layout::paragraphs([module, into])
								}
								_ => module,
							}
						};
						parts.push(part);
					}
					parts.extend(codec_aliases(meta, *id, &set));
					layout::paragraphs(parts)
				}
				mir::NativeType {
					is_error: true,
					error_generated: false,
					..
				} => quote!(pub type Ty = crate::pds::$(ty.name.item.as_str());),
				mir::NativeType {
					is_error: true,
					nested,
					..
				} => {
					declared = meta.nominal_name(*id).is_some();
					let name = meta.nominal_name(*id).unwrap_or("Ty");
					let members: Vec<(String, Tokens)> = nested
						.iter()
						.map(|member| {
							(
								input[*member].name.item.as_str().to_upper_camel_case(),
								meta.ty(*member),
							)
						})
						.collect();
					let members = &members;
					quote! {
						#[derive(Debug, thiserror::Error)]
						pub enum $name {
							$(for (v, ty) in members join ($['\r']) =>
								#[error(transparent)]
								$v(#[from] $ty),
							)
						}
					}
				}
				_ => {
					let import = import(
						"crate::pds_native",
						format!("pds_{}", ty.name.readable_name()),
					);
					layout::paragraphs([
						quote! {
							pub use $import::*;
						},
						native_functions(meta, *id, lt, args_param)?,
					])
				}
			}
		};
		let def = match meta.nominal_name(*id) {
			Some(name) if declared && !standalone => {
				layout::paragraphs([def, quote!(pub type Ty$lt = $name$lt;)])
			}
			_ => def,
		};
		if !take {
			exports.insert(*id, declared);
		}
		let def = if meta.guarded.contains(id) && !forward && !take {
			let check = &import("crate::pds::stack", "check").qualified();
			let mut parts = vec![def];
			for codec in codec_set(meta, *id) {
				let meta = &meta.with_codec(codec);
				let io = &meta.io(*id, !Rust::text(lt).is_empty())?;
				let (pinput, poutput, presult) = (&io.input, &io.output, &io.result);
				let de_params = if has_args {
					quote!(input: &mut $pinput, $args_param)
				} else {
					quote!(input: &mut $pinput)
				};
				parts.extend([
					meta.define(&codec_suffixed("serialize_guarded", codec), quote! {
						pub fn $(codec_suffixed("serialize_guarded", codec))$(&io.ser_generics)(value: &Ty$lt, output: &mut $poutput) -> $presult<()>$(&io.ser_where) {
							$check()?;
							$(codec_suffixed("serialize", codec))(value, output)
						}
					}),

					meta.define(&codec_suffixed("deserialize_guarded", codec), quote! {
						pub fn $(codec_suffixed("deserialize_guarded", codec))$(&io.de_generics)($(&de_params)) -> $presult<Ty$lt>$(&io.de_where) {
							$check()?;
							$(codec_suffixed("deserialize", codec))(input$(if has_args => , args))
						}
					}),
				]);
			}
			layout::paragraphs(parts)
		} else {
			def
		};
		let stated = input.stated_layout(*id);
		let def = match stated.filter(|_| view.is_none() && meta.owned == Owned::Default) {
			Some(stated) => layout::paragraphs([
				def,
				quote! {
					#[cfg(target_pointer_width = "64")]
					const _: () = assert!(::core::mem::size_of::<Ty>() == $(stated.size) && ::core::mem::align_of::<Ty>() == $(stated.align));
					#[cfg(target_pointer_width = "64")]
					const _: () = assert!(::core::mem::size_of::<Option<Ty>>() $(if stated.niche { == } else { > }) $(stated.size));
				},
			]),
			None => def,
		};
		if !meta.demand.is_final() {
			meta.demand.end_module(&Rust::text(&def));
			extras.remove(&(meta.located(*id).0, meta.located(*id).1.to_vec()));
			continue;
		}
		let (krate, located) = meta.located(*id);
		let def = match extras.remove(&(krate, located.to_vec())) {
			Some(extra) => layout::paragraphs(std::iter::once(def).chain(extra)),
			None => def,
		};
		output.insert(
			meta.file(*id, dir),
			crate::generator::render(&def).expect("formatting should succeed"),
		);
	}
	if !meta.demand.is_final() {
		return Ok(());
	}
	mod_files(meta, ids, &exports, &reexports, dir, extras, more, output)
}
