mod codec;
mod errors;
mod expr;
mod memory;
mod proofs;
mod work;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use anyhow::{Context as _, Result, ensure};
use genco::fmt as gfmt;
use genco::prelude::*;
use heck::ToUpperCamelCase;

use self::codec::{LEAN_CODEC_PRELUDE, LeanCodecEmitter, collect_for_proofs, collect_reachable, fail_in_place};
use self::errors::LeanErrors;
use self::expr::LeanEnv;
use self::proofs::LeanProofEmitter;
use super::GeneratorOutput;
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::lang::Lean;
use crate::mir::{self, Expr, TypeKind, TypeMap};
use crate::specializer::expr::Elaborator;
use crate::specializer::model::{Tokens, text};
use crate::specializer::{LeanModel, Names, NativeCx, Registry, Scalar, Wire, repr_name};

const RESERVED: &[&str] = &[
	"Option", "Bool", "Nat", "Int", "Unit", "Prop", "Type", "True", "False", "UInt8", "UInt16",
	"UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64", "Float", "Float32", "String", "List",
	"Empty",
];

struct LeanNames<'a>(&'a BTreeMap<TypeId, String>);

impl Names<Lean> for LeanNames<'_> {
	fn ty(&self, id: TypeId) -> Tokens {
		text(self.0[&id].clone())
	}
	fn serialize(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn deserialize(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn size_of(&self, _id: TypeId) -> Tokens {
		Tokens::new()
	}
	fn from_ir(&self, _id: TypeId, _codec: &str) -> bool {
		false
	}
	fn requires(&self, _id: TypeId, _direction: crate::specializer::Direction) -> bool {
		false
	}
	fn boxed(&self, _owner: TypeId, _slot: &Ident) -> bool {
		false
	}
	fn slot_ty(&self, _owner: TypeId, _slot: &Ident, target: TypeId) -> Tokens {
		self.ty(target)
	}
	fn slot_new(&self, _owner: TypeId, _slot: &Ident, value: Tokens) -> Tokens {
		value
	}
	fn scalar(&self, _id: TypeId) -> Option<Scalar> {
		None
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		text(format!("{}.{name}", self.0[&id]))
	}
	fn runtime(&self, _item: &str) -> Tokens {
		Tokens::new()
	}
}

fn declare(
	types: &TypeMap,
	reg: &Registry,
	elab: &Elaborator,
	names: &LeanNames,
	derived: &str,
	id: TypeId,
	nominal_adts: &mut BTreeSet<TypeId>,
	out: &mut Tokens,
) -> Result<()> {
	let def = &types[id];
	let name = names.ty(id);
	let native = match &def.kind {
		TypeKind::Alias(t) => {
			if nominal_adts.contains(&elab.resolve(t.target)) {
				nominal_adts.insert(id);
			}
			quote_in!(*out => abbrev $name := $(names.ty(t.target))$['\n']);
			return Ok(());
		}
		TypeKind::Native(n) if n.is_void => return Ok(()),
		TypeKind::Native(n) => n,
	};
	let Some(codegen) = reg.codegen_as::<LeanModel>(native) else {
		match native.scalar.as_ref().and_then(|s| Scalar::parse(s.as_str())) {
			Some(Scalar::Bool) => quote_in!(*out => abbrev $name := Bool$['\n']),
			Some(Scalar::U8) => quote_in!(*out => abbrev $name := UInt8$['\n']),
			Some(Scalar::U16) => quote_in!(*out => abbrev $name := UInt16$['\n']),
			Some(Scalar::U32) => quote_in!(*out => abbrev $name := UInt32$['\n']),
			Some(Scalar::U64) => quote_in!(*out => abbrev $name := UInt64$['\n']),
			Some(Scalar::I8) => quote_in!(*out => abbrev $name := Int8$['\n']),
			Some(Scalar::I16) => quote_in!(*out => abbrev $name := Int16$['\n']),
			Some(Scalar::I32) => quote_in!(*out => abbrev $name := Int32$['\n']),
			Some(Scalar::I64) => quote_in!(*out => abbrev $name := Int64$['\n']),
			Some(Scalar::F32) => quote_in!(*out => abbrev $name := Float32$['\n']),
			Some(Scalar::F64) => quote_in!(*out => abbrev $name := Float$['\n']),
			Some(Scalar::Bytes) => quote_in!(*out => abbrev $name := List UInt8$['\n']),
			Some(Scalar::String) => quote_in!(*out => abbrev $name := String$['\n']),
			None => quote_in!(*out => opaque $name : Type$['\n']),
		}
		return Ok(());
	};
	let lower = |_e: &Expr, _: bool| anyhow::bail!("expression lowering is handled by CodecIr");
	let match_branch = |_s: Tokens, _p: &mir::Pattern, _b: Tokens| {
		anyhow::bail!("pattern lowering is handled by CodecIr")
	};
	let match_test = |_s: Tokens, _p: &mir::Pattern| {
		anyhow::bail!("pattern lowering is handled by CodecIr")
	};
	let (_, variant) = native
		.specializer
		.as_ref()
		.expect("a native with a codegen has a specializer");
	let ctx = NativeCx {
		id,
		variant,
		native,
		params: &def.params,
		names,
		types,
		elab,
		lower: &lower,
		match_branch: &match_branch,
		match_test: &match_test,
	};
	let decl = codegen.declare(&ctx)?;
	let is_nominal = {
		let fmt = gfmt::Config::from_lang::<Lean>();
		let mut w = gfmt::FmtWriter::new(String::new());
		decl.format(&mut w.as_formatter(&fmt), &Default::default(), &Default::default())?;
		let s = w.into_inner();
		s.trim_start().starts_with("structure ") || s.trim_start().starts_with("inductive ")
	};
	if is_nominal {
		nominal_adts.insert(id);
	} else if let Some(inner) = reg
		.value_model_of(native)
		.and_then(|m| m.unwrap_type(elab, id, native))
		.or_else(|| {
			crate::specializer::specialization_use(native, crate::specializer::VALUE)
				.map(|t| t.target)
		})
	{
		// Transparent wrapper (e.g. `bits_to`, `padded`, `const`) inherits ADT-ness from its wrapped type.
		let is_wrapper_abbrev = {
			let fmt = gfmt::Config::from_lang::<Lean>();
			let mut w = gfmt::FmtWriter::new(String::new());
			decl.format(&mut w.as_formatter(&fmt), &Default::default(), &Default::default())?;
			let s = w.into_inner();
			let inner_name = &names.0[&inner];
			s.trim_end().ends_with(&format!(":= {inner_name}"))
		};
		if is_wrapper_abbrev && nominal_adts.contains(&elab.resolve(inner)) {
			nominal_adts.insert(id);
		}
	}
	out.append(decl);
	out.line();
	if !derived.is_empty() && is_nominal {
		quote_in!(*out => deriving instance $derived for $name$['\n']);
	}
	Ok(())
}

fn dependencies(types: &TypeMap, reg: &Registry, id: TypeId) -> Vec<TypeId> {
	let def = &types[id];
	let mut out: Vec<TypeId> = def.params.iter().map(|(_, t)| *t).collect();
	match &def.kind {
		TypeKind::Alias(t) => out.push(t.target),
		TypeKind::Native(n) => {
			out.extend(
				n.fields
					.iter()
					.map(|(_, t)| t.target)
					.filter(|t| !reg.is_never(types, *t)),
			);
			out.extend(n.specialization.iter().map(|(_, t)| t.target));
			for (_, e) in &n.ref_args {
				out.extend(e.ty());
			}
			for item in &n.body {
				for (_, e) in &item.args {
					e.walk(&mut |e| {
						if let Expr::Construct(t, _) = e {
							out.push(*t);
						}
					});
				}
			}
		}
	}
	out
}

fn order(
	types: &TypeMap,
	reg: &Registry,
	id: TypeId,
	allow_cycles: bool,
	done: &mut Vec<TypeId>,
	open: &mut Vec<TypeId>,
	recursive: &mut BTreeSet<TypeId>,
) -> Result<()> {
	if done.contains(&id) {
		return Ok(());
	}
	if let Some(pos) = open.iter().position(|x| *x == id) {
		ensure!(
			allow_cycles,
			"{} is recursive, which is not modelled",
			types[id].name.readable_name()
		);
		for &cycle_id in &open[pos..] {
			recursive.insert(cycle_id);
		}
		return Ok(());
	}
	open.push(id);
	for dependency in dependencies(types, reg, id) {
		order(types, reg, dependency, allow_cycles, done, open, recursive)?;
	}
	open.pop();
	done.push(id);
	Ok(())
}

fn modelled(codec: &Ident) -> bool {
	!matches!(codec.as_str(), "work" | "memory")
}

fn free_name(types: &TypeMap, id: TypeId, taken: &mut BTreeSet<String>) -> String {
	let base = work::lean_name(&types[id].name.readable_name());
	let name = (1..)
		.map(|i| match i {
			1 => base.clone(),
			i => format!("{base}{i}"),
		})
		.find(|name| !taken.contains(name) && !RESERVED.contains(&name.as_str()))
		.expect("a free name");
	taken.insert(name.clone());
	name
}

pub fn generate(types: &TypeMap, output: &mut GeneratorOutput, reg: &Registry) -> Result<()> {
	let name = repr_name::<LeanModel>();
	let repr = Ident::new(&name);
	let mut codecs = BTreeSet::new();
	let mut roots = Vec::new();
	let mut wire_roots: Vec<(TypeId, &'static str)> = Vec::new();
	let mut work_roots = Vec::new();
	let mut memory_roots = Vec::new();
	for (id, def) in &types.0 {
		if let Some(listed) = def.reprs.get(&repr) {
			if listed.iter().any(|c| c.as_str() == "work") {
				work_roots.push(*id);
			}
			if listed.iter().any(|c| c.as_str() == "memory") {
				memory_roots.push(*id);
			}
			if !listed.iter().any(modelled) {
				continue;
			}
			roots.push(*id);
			for c in listed.iter().filter(|c| modelled(c)) {
				codecs.insert(c.clone());
				if let Some(wire_codec) = reg.codec_name(c.as_str()) {
					wire_roots.push((*id, wire_codec));
				}
			}
		}
	}
	ensure!(
		!roots.is_empty() || !work_roots.is_empty() || !memory_roots.is_empty(),
		"no type is a root of `repr({name})`, name them in an output block"
	);

	let has_wire_codecs = !wire_roots.is_empty();
	let emit_selection = codecs.iter().any(|c| c.as_str() == "selection");
	let emit_totality = codecs.iter().any(|c| c.as_str() == "totality");
	let has_proof_codecs = emit_selection || emit_totality;
	let elab = Elaborator::new(types, reg);

	let (lowered_irs, extra_types) = if has_wire_codecs {
		collect_reachable(&elab, &wire_roots)?
	} else {
		(BTreeMap::new(), BTreeSet::new())
	};

	let codec_irs = (lowered_irs.iter())
		.map(|(at, ir)| Ok((*at, fail_in_place(&elab, ir)?)))
		.collect::<Result<BTreeMap<_, _>>>()?;
	let mut errors = LeanErrors::collect(codec_irs.values())?;
	let mut shown = Vec::new();
	for id in errors.carried(types) {
		order(
			types,
			reg,
			id,
			true,
			&mut shown,
			&mut Vec::new(),
			&mut BTreeSet::new(),
		)?;
	}

	let mut ordered = Vec::new();
	let mut recursive = BTreeSet::new();
	let allow_cycles = has_wire_codecs && !has_proof_codecs;
	for &root in &roots {
		order(
			types,
			reg,
			root,
			allow_cycles,
			&mut ordered,
			&mut Vec::new(),
			&mut recursive,
		)?;
	}
	for extra in extra_types.into_iter().chain(errors.carried(types)) {
		order(
			types,
			reg,
			extra,
			allow_cycles,
			&mut ordered,
			&mut Vec::new(),
			&mut recursive,
		)?;
	}

	let mut names = BTreeMap::new();
	let mut taken = BTreeSet::new();
	for id in &ordered {
		let readable = types[*id].name.readable_name();
		let mut lean_name = readable
			.split(|c: char| !c.is_alphanumeric())
			.filter(|part| !part.is_empty())
			.map(|part| part.to_upper_camel_case())
			.collect::<String>();
		if RESERVED.contains(&lean_name.as_str()) {
			lean_name = format!("Pds{lean_name}");
		}
		if taken.contains(&lean_name) {
			if let TypeKind::Native(n) = &types[*id].kind
				&& let Some(lib) = &n.library
			{
				let candidate = format!("{}{lean_name}", lib.as_str().to_upper_camel_case());
				if !taken.contains(&candidate) {
					lean_name = candidate;
				}
			}
			let base = lean_name.clone();
			let mut suffix = 2usize;
			while taken.contains(&lean_name) {
				lean_name = format!("{base}{suffix}");
				suffix += 1;
			}
		}
		taken.insert(lean_name.clone());
		names.insert(*id, lean_name);
	}

	errors.name_thrown(types, &names);

	let mut named: BTreeMap<TypeId, String> = BTreeMap::new();
	for id in work_roots.iter().chain(&memory_roots) {
		named.entry(*id).or_insert_with(|| {
			names
				.get(id)
				.cloned()
				.unwrap_or_else(|| free_name(types, *id, &mut taken))
		});
	}
	let named = |roots: &[TypeId]| -> Vec<(TypeId, String)> {
		roots.iter().map(|id| (*id, named[id].clone())).collect()
	};
	let mut work = Tokens::new();
	if !work_roots.is_empty() || !memory_roots.is_empty() {
		work.append(text(work::LEAN_WORK_PRELUDE.trim_end()));
		work.line();
	}
	if !work_roots.is_empty() {
		work.append(work::generate(&elab, &named(&work_roots))?);
		work.line();
	}
	let mut factors = None;
	if !memory_roots.is_empty() {
		let (model, table) = memory::generate(&elab, &named(&memory_roots))?;
		work.append(model);
		factors = Some(table);
	}

	let lean_names = LeanNames(&names);
	let mut decl_blocks: BTreeMap<TypeId, Tokens> = BTreeMap::new();
	let mut nominal_adts = BTreeSet::new();
	for &id in &ordered {
		let mut block = Tokens::new();
		let derived = match (has_wire_codecs, shown.contains(&id)) {
			(false, _) => "",
			(true, false) => "BEq",
			(true, true) => "BEq, Repr",
		};
		declare(
			types,
			reg,
			&elab,
			&lean_names,
			derived,
			id,
			&mut nominal_adts,
			&mut block,
		)
		.with_context(|| format!("modelling {}", types[id].name.readable_name()))?;
		decl_blocks.insert(id, block);
	}

	let env = LeanEnv {
		types,
		elab: &elab,
		names: &names,
	};

	let mut proof_blocks = if has_proof_codecs {
		let proof_irs = collect_for_proofs(&elab, &roots, &lowered_irs)?;
		let proof_emitter = LeanProofEmitter {
			env,
			reg,
			irs: &proof_irs,
			nominal_adts: &nominal_adts,
			emit_selection,
			emit_totality,
		};
		proof_emitter.emit_all(&ordered)?
	} else {
		BTreeMap::new()
	};

	let mut body = Tokens::new();
	for &id in &ordered {
		if let Some(decl) = decl_blocks.remove(&id) {
			body.append(decl);
		}
		if let Some(proof) = proof_blocks.remove(&id) {
			body.append(proof);
			body.line();
		}
	}

	let mut codec_items: Vec<Tokens> = Vec::new();
	if has_wire_codecs {
		let emitter = LeanCodecEmitter {
			env,
			errors: &errors,
		};
		for &id in &ordered {
			let is_rec = recursive.contains(&id);
			let resolved = elab.resolve(id);
			if id != resolved {
				if let TypeKind::Alias(t) = &types[id].kind
					&& t.args.is_empty()
				{
					let alias_name = text(names[&id].clone());
					let target_name = text(names[&resolved].clone());
					for &(_, codec) in wire_roots.iter().filter(|(r, _)| *r == id) {
						if let Some(ir) = codec_irs.get(&(resolved, codec)) {
							let (out_ty, dec_m) = match ir.wire {
								Wire::Bytes => ("List UInt8", "Codec.BytesM"),
								Wire::Bits => ("List Bool", "Codec.BitsM"),
							};
							codec_items.push(quote! {
								def $(&alias_name).encode_$(codec) (self : $(&alias_name)) : Except Codec.Error ($out_ty) :=
									$(&target_name).encode_$(codec) self
								$['\n']
								def $(&alias_name).decode_$(codec) : $dec_m $(&alias_name) :=
									$(&target_name).decode_$(codec)
							});
						}
					}
				}
				continue;
			}
			for (&(ir_id, codec), ir) in &codec_irs {
				if ir_id != id {
					continue;
				}
				let emitted = emitter
					.emit_codec_ir(id, codec, ir, is_rec)
					.with_context(|| {
						format!(
							"emitting Lean {codec} codec for {}",
							types[id].name.readable_name()
						)
					})?;
				codec_items.push(emitted);
			}
		}
	}

	let runtime = match has_wire_codecs {
		true => quote! {
			namespace Codec
			$['\n']
			$(errors.declare(&env)?)
			$['\n']
			$(text(LEAN_CODEC_PRELUDE.trim_end()))
		},
		false => quote!(),
	};
	let file: Tokens = quote! {
		set_option linter.unusedVariables false
		$['\n']
		namespace Pds
		$['\n']
		$body
		$(if has_wire_codecs => $runtime$['\n'])
		$(if !work.is_empty() => $work$['\n'])
		$(if !codec_items.is_empty() => $(for item in codec_items join($['\n']) => $item)$['\n'])
		$['\n']
		end Pds
	};
	let fmt = gfmt::Config::from_lang::<Lean>()
		.with_indentation(gfmt::Indentation::Space(2));
	let mut writer = gfmt::FmtWriter::new(String::new());
	file.format_file(&mut writer.as_formatter(&fmt), &Default::default())?;
	let out = writer.into_inner();
	if !has_wire_codecs && !roots.is_empty() {
		ensure!(
			out.contains("\ntheorem "),
			"the roots of `repr({name})` hold no virtual field that feeds a tag, so nothing would be proved"
		);
	}
	let dir = types.2.get(&repr).map_or(".", String::as_str);
	if let Some(table) = factors {
		output.insert(PathBuf::from(dir).join("Memory.txt"), table);
	}
	output.insert(PathBuf::from(dir).join("Model.lean"), out);
	Ok(())
}
