use std::any::{self, Any};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use genco::Tokens;
use genco::lang::Rust;

use super::expr::{self, ValueModel};
use super::repr::{
	Codec, LeanModel, Repr, RustDefault, RustIo, RustRepr, RustShared, RustView, RustWireCodec,
	TsDefault, TsIo, TsWireCodec, Wire, WireCodec, repr_name,
};
use super::traits::{
	AstHir, CodecFunctions, CodecList, Direction, Function, FunctionCodegen, Names, NativeLayout,
	OfCodec, Parser, Requirement, StructCodegen,
};
use super::work::WorkModel;
use crate::ast::Ident;
use crate::codec::CodecLowering;
use crate::definition::{BUILTIN_STATEMENTS, Definition};
use crate::hir::TypeId;
use crate::mir;
use crate::struct_ir::{StructEnv, StructIrAdapter, StructLowering};

#[derive(Default)]
pub struct Facets {
	transparent: HashSet<String>,
	never: HashSet<String>,
	repr_codecs: BTreeSet<(String, &'static str)>,
	crossings: HashMap<String, &'static str>,
	asthir: HashMap<String, Box<dyn AstHir>>,
	layout: HashMap<String, Box<dyn NativeLayout>>,
	codegens: HashMap<(any::TypeId, String), Box<dyn Any>>,
	default_codegens: HashMap<(any::TypeId, String), Box<dyn Any>>,
	functions: HashMap<(any::TypeId, String), Box<dyn Any>>,
	requirements: HashMap<(any::TypeId, String, Direction, String), Box<dyn Any>>,
	value: HashMap<String, Box<dyn ValueModel>>,
	default_value: HashMap<String, Box<dyn ValueModel>>,
	work_models: HashMap<String, Box<dyn WorkModel>>,
	codec_lowerings: HashMap<String, Vec<(&'static str, Box<dyn CodecLowering>)>>,
	struct_lowerings: HashMap<String, Arc<dyn StructLowering>>,
}

fn insert<T: ?Sized>(map: &mut HashMap<String, Box<T>>, facet: &str, name: &str, item: Box<T>) {
	assert!(
		map.insert(name.to_owned(), item).is_none(),
		"{facet} {name:?} is registered twice"
	);
}

impl Facets {
	pub fn encoder_codecs(&self, name: &str) -> impl Iterator<Item = &'static str> + '_ {
		self.codec_lowerings
			.get(name)
			.into_iter()
			.flatten()
			.map(|(codec, _)| *codec)
	}
	pub fn has_encoder(&self, name: &str) -> bool {
		self.codec_lowerings.contains_key(name)
	}
	pub fn register_work_model(&mut self, name: &str, model: impl WorkModel + 'static) {
		insert(&mut self.work_models, "work model", name, Box::new(model));
	}
	pub fn work_model(&self, name: &str) -> Option<&dyn WorkModel> {
		self.work_models.get(name).map(|m| m.as_ref())
	}
	pub fn register_codec_lowering(
		&mut self,
		name: &str,
		codec: &'static str,
		lowering: impl crate::codec::CodecLowering + 'static,
	) {
		let list = self.codec_lowerings.entry(name.to_owned()).or_default();
		assert!(
			list.iter().all(|(c, _)| *c != codec),
			"codec lowering {name:?} is registered twice for {codec}"
		);
		list.push((codec, Box::new(lowering)));
	}
	pub fn codec_lowering(
		&self,
		name: &str,
		codec: &str,
	) -> Option<&dyn crate::codec::CodecLowering> {
		self.codec_lowerings
			.get(name)?
			.iter()
			.find(|(c, _)| *c == codec)
			.map(|(_, l)| l.as_ref())
	}
	pub fn set_never(&mut self, name: &str) {
		self.never.insert(name.to_owned());
	}
	pub fn is_never(&self, name: &str) -> bool {
		self.never.contains(name)
	}
	pub fn set_transparent(&mut self, name: &str) {
		self.transparent.insert(name.to_owned());
	}
	pub fn is_transparent(&self, name: &str) -> bool {
		self.transparent.contains(name)
	}
	pub fn set_crossing(&mut self, name: &str, inner: &'static str) {
		self.crossings.insert(name.to_owned(), inner);
	}
	pub fn crossing(&self, name: &str) -> Option<&'static str> {
		self.crossings.get(name).copied()
	}
	pub fn register_value(&mut self, name: &str, model: impl ValueModel + 'static) {
		insert(&mut self.value, "value model", name, Box::new(model));
	}
	pub fn value_model(&self, name: &str) -> Option<&dyn ValueModel> {
		self.value
			.get(name)
			.or_else(|| self.default_value.get(name))
			.map(|b| b.as_ref())
	}
	pub fn register_asthir(&mut self, name: &str, specializer: impl AstHir + 'static) {
		insert(&mut self.asthir, "specializer", name, Box::new(specializer));
	}
	pub fn asthir(&self, name: &str) -> Option<&dyn AstHir> {
		self.asthir.get(name).map(|b| b.as_ref())
	}
	pub fn register_layout(&mut self, name: &str, layout: impl NativeLayout + 'static) {
		insert(&mut self.layout, "layout", name, Box::new(layout));
	}
	pub fn layout(&self, name: &str) -> Option<&dyn NativeLayout> {
		self.layout.get(name).map(|b| b.as_ref())
	}
	fn insert_default_codegen<R: Repr>(
		&mut self,
		name: &str,
		codegen: impl StructCodegen<R::Lang, R> + 'static,
	) {
		let codegen: Box<dyn StructCodegen<R::Lang, R>> = Box::new(codegen);
		self.default_codegens
			.insert((any::TypeId::of::<R>(), name.to_owned()), Box::new(codegen));
	}
	pub fn register_struct_lowering(
		&mut self,
		name: &str,
		lowering: impl StructLowering + 'static,
	) {
		let arc: Arc<dyn StructLowering> = Arc::new(lowering);
		assert!(
			self.struct_lowerings
				.insert(name.to_owned(), Arc::clone(&arc))
				.is_none(),
			"struct lowering {name:?} is registered twice"
		);
		self.insert_default_codegen::<LeanModel>(name, StructIrAdapter(Arc::clone(&arc)));
		self.insert_default_codegen::<RustDefault>(name, StructIrAdapter(Arc::clone(&arc)));
		self.insert_default_codegen::<RustShared>(name, StructIrAdapter(Arc::clone(&arc)));
		self.insert_default_codegen::<RustView>(name, StructIrAdapter(Arc::clone(&arc)));
		self.insert_default_codegen::<TsDefault>(name, StructIrAdapter(Arc::clone(&arc)));
		self.default_value
			.insert(name.to_owned(), Box::new(StructIrAdapter(arc)));
	}
	pub fn struct_lowering(&self, name: &str) -> Option<&dyn StructLowering> {
		self.struct_lowerings.get(name).map(|b| b.as_ref())
	}
	pub fn register_codegen<R: Repr>(
		&mut self,
		name: &str,
		codegen: impl StructCodegen<R::Lang, R> + 'static,
	) {
		let codegen: Box<dyn StructCodegen<R::Lang, R>> = Box::new(codegen);
		let key = (any::TypeId::of::<R>(), name.to_owned());
		assert!(
			self.codegens.insert(key, Box::new(codegen)).is_none(),
			"codegen {name:?} is registered twice for {}",
			R::NAME
		);
	}
	pub fn register_rust_codegen(
		&mut self,
		name: &str,
		codegen: impl StructCodegen<Rust, RustDefault>
		+ StructCodegen<Rust, RustShared>
		+ StructCodegen<Rust, RustView>
		+ Clone
		+ 'static,
	) {
		self.register_codegen::<RustDefault>(name, codegen.clone());
		self.register_codegen::<RustShared>(name, codegen.clone());
		self.register_codegen::<RustView>(name, codegen);
	}
	pub fn codegen<R: Repr>(&self, name: &str) -> Option<&dyn StructCodegen<R::Lang, R>> {
		let key = (any::TypeId::of::<R>(), name.to_owned());
		self.codegens
			.get(&key)
			.or_else(|| self.default_codegens.get(&key))?
			.downcast_ref::<Box<dyn StructCodegen<R::Lang, R>>>()
			.map(|b| b.as_ref())
	}
	pub fn register_repr_codec<R: Repr>(&mut self, codec: &'static str) {
		self.repr_codecs.insert((repr_name::<R>(), codec));
	}
	pub fn register_functions<C: Codec<R>, R: Repr>(
		&mut self,
		name: &str,
		functions: impl FunctionCodegen<R::Lang, C, R> + 'static,
	) {
		let list = self
			.functions
			.entry((any::TypeId::of::<R>(), name.to_owned()))
			.or_insert_with(|| Box::new(CodecList::<R>::new()))
			.downcast_mut::<CodecList<R>>()
			.expect("the list is keyed by its repr");
		assert!(
			list.iter().all(|(codec, _)| *codec != C::NAME),
			"functions of {name:?} are registered twice for {}",
			C::NAME
		);
		self.repr_codecs.insert((repr_name::<R>(), C::NAME));
		list.push((
			C::NAME,
			Box::new(OfCodec(functions, std::marker::PhantomData::<(C, R)>)),
		));
	}
	pub fn register_rust_functions<C>(
		&mut self,
		name: &str,
		functions: impl FunctionCodegen<Rust, C, RustDefault>
		+ FunctionCodegen<Rust, C, RustShared>
		+ FunctionCodegen<Rust, C, RustView>
		+ Clone
		+ 'static,
	) where
		C: Codec<RustDefault> + Codec<RustShared> + Codec<RustView>,
	{
		self.register_functions::<C, RustDefault>(name, functions.clone());
		self.register_functions::<C, RustShared>(name, functions.clone());
		self.register_functions::<C, RustView>(name, functions);
	}
	pub fn register_requirement<C: Codec<R>, R: Repr>(
		&mut self,
		name: &str,
		direction: Direction,
		bound: impl Fn(&dyn Names<R::Lang>) -> Tokens<R::Lang> + 'static,
	) {
		self.requirements
			.entry((
				any::TypeId::of::<R>(),
				C::NAME.to_owned(),
				direction,
				name.to_owned(),
			))
			.or_insert_with(|| Box::new(Vec::<Requirement<R::Lang>>::new()))
			.downcast_mut::<Vec<Requirement<R::Lang>>>()
			.expect("the list is keyed by its repr")
			.push(Box::new(bound));
	}
	pub fn requirements<R: Repr>(
		&self,
		name: &str,
		codec: &str,
		direction: Direction,
	) -> &[Requirement<R::Lang>] {
		self.requirements
			.get(&(
				any::TypeId::of::<R>(),
				codec.to_owned(),
				direction,
				name.to_owned(),
			))
			.and_then(|list| list.downcast_ref::<Vec<Requirement<R::Lang>>>())
			.map_or(&[], Vec::as_slice)
	}
	pub fn functions<R: Repr>(&self, name: &str) -> &[(&'static str, Box<dyn CodecFunctions<R>>)] {
		self.functions
			.get(&(any::TypeId::of::<R>(), name.to_owned()))
			.and_then(|list| list.downcast_ref::<CodecList<R>>())
			.map_or(&[], Vec::as_slice)
	}
	pub fn specializers(&self) -> BTreeSet<&str> {
		self.asthir
			.keys()
			.chain(self.layout.keys())
			.chain(self.struct_lowerings.keys())
			.chain(self.codegens.keys().map(|(_, name)| name))
			.chain(self.value.keys())
			.map(String::as_str)
			.collect()
	}
}

/// A specializer library: facets that natives declared by its prelude (imported as
/// `specializer:<name>`) or naming it (`@specializer <name>::<specializer>`) use,
/// and the native type names its specializers look up.
#[derive(Default)]
pub struct Library {
	facets: Facets,
	prelude: Option<&'static str>,
	functions: BTreeMap<String, Box<dyn Function>>,
	wire: Option<Wire>,
}

impl Library {
	pub fn set_prelude(&mut self, prelude: &'static str) -> &mut Self {
		assert!(self.prelude.is_none(), "the library prelude is set twice");
		self.prelude = Some(prelude);
		self
	}
	pub fn set_wire(&mut self, wire: Wire) -> &mut Self {
		self.wire = Some(wire);
		self
	}
	pub fn register_function(
		&mut self,
		name: &str,
		function: impl Function + 'static,
	) -> &mut Self {
		assert!(
			self.functions
				.insert(name.to_owned(), Box::new(function))
				.is_none(),
			"function {name:?} is registered twice"
		);
		self
	}
}

impl std::ops::Deref for Library {
	type Target = Facets;
	fn deref(&self) -> &Facets {
		&self.facets
	}
}

impl std::ops::DerefMut for Library {
	fn deref_mut(&mut self) -> &mut Facets {
		&mut self.facets
	}
}

#[derive(Default)]
pub struct Registry {
	wire_codecs: Vec<(std::any::TypeId, Wire, &'static str)>,
	codec_wires: HashMap<&'static str, Wire>,
	rust_ios: HashMap<(String, Wire), (&'static str, RustIo)>,
	ts_ios: HashMap<Wire, TsIo>,
	libraries: BTreeMap<String, Library>,
	parsers: HashMap<String, Box<dyn Parser>>,
	definitions: HashMap<String, Box<dyn Definition>>,
}

impl Registry {
	fn register_wire_codec<C: Codec<R> + WireCodec, R: Repr>(&mut self) {
		let entry = (
			any::TypeId::of::<R>(),
			C::WIRE,
			<C as WireCodec>::NAME,
		);
		if !self.wire_codecs.contains(&entry) {
			self.wire_codecs.push(entry);
		}
	}
	pub fn register_rust_wire_codec<C: RustWireCodec<R>, R: RustRepr>(&mut self) {
		self.register_wire_codec::<C, R>();
		self.rust_ios.insert(
			(repr_name::<R>(), C::WIRE),
			(<C as WireCodec>::NAME, C::IO),
		);
	}
	pub fn register_ts_wire_codec<C: TsWireCodec>(&mut self) {
		self.register_wire_codec::<C, TsDefault>();
		self.ts_ios.insert(C::WIRE, C::IO);
	}
	pub fn rust_io(&self, repr: &str, wire: Wire) -> Option<RustIo> {
		let (_, io) = self.rust_ios.get(&(repr.to_owned(), wire))?;
		Some(*io)
	}
	pub fn rust_codec_io(&self, repr: &str, codec: &str) -> Option<RustIo> {
		let (name, io) = self.rust_ios.get(&(repr.to_owned(), self.codec_wire(codec)))?;
		(*name == codec).then_some(*io)
	}
	pub fn ts_io(&self, wire: Wire) -> Option<TsIo> {
		self.ts_ios.get(&wire).copied()
	}
	pub fn wire_codecs<R: Repr>(&self, wire: Wire) -> Vec<&'static str> {
		self.wire_codecs
			.iter()
			.filter(|(r, w, _)| *r == any::TypeId::of::<R>() && *w == wire)
			.map(|(_, _, c)| *c)
			.collect()
	}
	pub fn repr_codecs(&self, repr: &str) -> Vec<&'static str> {
		let mut out: Vec<&'static str> = self
			.libraries
			.values()
			.flat_map(|l| l.facets.repr_codecs.iter())
			.filter(|(r, _)| *r == repr)
			.map(|(_, c)| *c)
			.collect();
		if repr == repr_name::<LeanModel>() {
			out.extend(["selection", "totality", "work", "memory"]);
		}
		out.sort_unstable();
		out.dedup();
		out
	}
	pub fn knows_codec(&self, codec: &str) -> bool {
		self.codec_wires.contains_key(codec) || self.wire_codecs.iter().any(|(_, _, c)| *c == codec)
	}
	pub fn all_wire_codecs<R: Repr>(&self) -> Vec<&'static str> {
		self.wire_codecs
			.iter()
			.filter(|(r, _, _)| *r == any::TypeId::of::<R>())
			.map(|(_, _, c)| *c)
			.collect()
	}
	pub fn library(&mut self, name: &str) -> &mut Library {
		self.libraries.entry(name.to_owned()).or_default()
	}
	pub fn libraries(&self) -> impl Iterator<Item = &str> {
		self.libraries.keys().map(String::as_str)
	}
	pub fn prelude(&self, library: &str) -> Option<&'static str> {
		self.libraries.get(library)?.prelude
	}
	fn facets(&self, library: Option<&str>) -> Option<&Facets> {
		self.libraries.get(library?).map(|l| &l.facets)
	}
	pub fn has_specializer_in(&self, library: &str, name: &str) -> bool {
		self.facets(Some(library))
			.is_some_and(|f| f.specializers().contains(name) || f.has_encoder(name))
	}
	pub fn is_never(&self, types: &mir::TypeMap, id: TypeId) -> bool {
		match &types[id].kind {
			mir::TypeKind::Native(native) => native.specializer.as_ref().is_some_and(|(name, _)| {
				self.facets(library(native)).is_some_and(|f| {
					f.is_never(name.as_str())
						|| f.struct_lowering(name.as_str()).is_some_and(|l| {
							l.lower_struct(&StructEnv::native_only(id, native))
								.is_ok_and(|ir| ir.is_never())
						})
				})
			}),
			mir::TypeKind::Alias(_) => false,
		}
	}
	pub fn asthir_in(&self, library: Option<&str>, name: &str) -> Option<&dyn AstHir> {
		self.facets(library)?.asthir(name)
	}
	pub fn layout_in(&self, library: Option<&str>, name: &str) -> Option<&dyn NativeLayout> {
		self.facets(library)?.layout(name)
	}
	pub fn has_encoder_in(&self, library: Option<&str>, name: &str) -> bool {
		self.facets(library).is_some_and(|f| f.has_encoder(name))
	}
	pub fn function(&self, library: Option<&str>, name: &str) -> Option<&dyn Function> {
		match library {
			None => (name == expr::CONCAT).then_some(&expr::Concat as &dyn Function),
			Some(library) => self
				.libraries
				.get(library)?
				.functions
				.get(name)
				.map(|b| b.as_ref()),
		}
	}
	pub fn wire_library(&self, wire: Wire) -> Option<&str> {
		self.libraries
			.iter()
			.find(|(_, l)| l.wire == Some(wire))
			.map(|(n, _)| n.as_str())
	}
	pub fn functions_in(&self, library: &str) -> impl Iterator<Item = &str> {
		self.libraries
			.get(library)
			.into_iter()
			.flat_map(|l| l.functions.keys().map(String::as_str))
	}
	pub fn register_parser(&mut self, name: &str, parser: impl Parser + 'static) {
		insert(&mut self.parsers, "parser", name, Box::new(parser));
	}
	pub fn parser(&self, name: &str) -> Option<&dyn Parser> {
		self.parsers.get(name).map(|b| b.as_ref())
	}
	pub fn parser_names(&self) -> impl Iterator<Item = &str> {
		self.parsers.keys().map(String::as_str)
	}
	pub fn register_definition(&mut self, name: &str, definition: impl Definition + 'static) {
		assert!(
			!BUILTIN_STATEMENTS.contains(&name),
			"definition {name:?} would shadow a builtin statement"
		);
		insert(
			&mut self.definitions,
			"definition",
			name,
			Box::new(definition),
		);
	}
	/// replaces a definition another library registered, to add to what it does
	pub fn override_definition(&mut self, name: &str, definition: impl Definition + 'static) {
		assert!(
			self.definitions
				.insert(name.to_owned(), Box::new(definition))
				.is_some(),
			"definition {name:?} is not registered"
		);
	}
	pub fn definition(&self, name: &str) -> Option<&dyn Definition> {
		self.definitions.get(name).map(|b| b.as_ref())
	}
	pub fn definition_names(&self) -> impl Iterator<Item = &str> {
		self.definitions.keys().map(String::as_str)
	}
	pub fn layout_of(&self, native: &mir::NativeType) -> Option<&dyn NativeLayout> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.layout(name.as_str())
	}
	pub fn struct_lowering_in(
		&self,
		library: Option<&str>,
		name: &str,
	) -> Option<&dyn crate::struct_ir::StructLowering> {
		self.facets(library)?.struct_lowering(name)
	}
	pub fn struct_lowering_of(
		&self,
		native: &mir::NativeType,
	) -> Option<&dyn crate::struct_ir::StructLowering> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.struct_lowering(name.as_str())
	}
	pub fn visit_layout(
		&self,
		native: &mir::NativeType,
		v: &mut dyn super::traits::SlotVisitor,
	) -> bool {
		if let Some(layout) = self.layout_of(native) {
			layout.visit(native, v);
			return true;
		}
		if let Some(lowering) = self.struct_lowering_of(native) {
			crate::struct_ir::layout::visit_with(lowering, native, v);
			return true;
		}
		false
	}
	pub fn members_of(
		&self,
		_types: &mir::TypeMap,
		_id: TypeId,
		native: &mir::NativeType,
	) -> super::traits::Members {
		if let Some(layout) = self.layout_of(native) {
			return layout.members(native);
		}
		if let Some(lowering) = self.struct_lowering_of(native) {
			return crate::struct_ir::layout::members_with(lowering, native);
		}
		super::traits::Members::default()
	}
	pub fn codegen_as<R: Repr>(
		&self,
		native: &mir::NativeType,
	) -> Option<&dyn StructCodegen<R::Lang, R>> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.codegen::<R>(name.as_str())
	}
	pub fn any_functions(&self, native: &mir::NativeType) -> bool {
		let Some((name, _)) = native.specializer.as_ref() else {
			return false;
		};
		self.facets(library(native))
			.is_some_and(|f| f.functions.keys().any(|(_, n)| n == name.as_str()))
	}
	pub fn functions_as<R: Repr>(
		&self,
		native: &mir::NativeType,
	) -> &[(&'static str, Box<dyn CodecFunctions<R>>)] {
		let Some((name, _)) = native.specializer.as_ref() else {
			return &[];
		};
		self.facets(library(native))
			.map_or(&[], |f| f.functions::<R>(name.as_str()))
	}
	pub fn requirements_as<R: Repr>(
		&self,
		native: &mir::NativeType,
		codec: &str,
		direction: Direction,
	) -> &[Requirement<R::Lang>] {
		let Some((name, _)) = native.specializer.as_ref() else {
			return &[];
		};
		self.facets(library(native))
			.map_or(&[], |f| f.requirements::<R>(name.as_str(), codec, direction))
	}
	pub fn value_model_of(&self, native: &mir::NativeType) -> Option<&dyn ValueModel> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.value_model(name.as_str())
	}
	pub fn encoder_codecs_of(&self, native: &mir::NativeType, name: &str) -> Vec<&'static str> {
		self.facets(library(native))
			.map(|f| f.encoder_codecs(name).collect())
			.unwrap_or_default()
	}
	pub fn has_encoder_of(&self, native: &mir::NativeType, name: &str) -> bool {
		self.has_encoder_in(library(native), name)
	}
	pub fn codec_lowering_in(
		&self,
		library: Option<&str>,
		name: &str,
		codec: &str,
	) -> Option<&dyn crate::codec::CodecLowering> {
		self.facets(library)?.codec_lowering(name, codec)
	}
	pub fn codec_lowering_of(
		&self,
		native: &mir::NativeType,
		name: &str,
		codec: &str,
	) -> Option<&dyn crate::codec::CodecLowering> {
		self.codec_lowering_in(library(native), name, codec)
	}
	pub fn work_model_of(&self, native: &mir::NativeType) -> Option<&dyn WorkModel> {
		let (name, _) = native.specializer.as_ref()?;
		self.facets(library(native))?.work_model(name.as_str())
	}
	pub fn codec_names_of(&self, native: &mir::NativeType) -> Vec<&'static str> {
		let Some(facets) = self.facets(library(native)) else {
			return Vec::new();
		};
		let mut out = Vec::new();
		if let Some(enc) = native.attr("encoding").and_then(|a| a.first()) {
			out.extend(facets.encoder_codecs(enc.as_str()));
		}
		if let Some((spec, _)) = &native.specializer {
			out.extend(facets.encoder_codecs(spec.as_str()));
		}
		out
	}
	pub fn is_transparent_of(&self, native: &mir::NativeType, name: &str) -> bool {
		self.facets(library(native))
			.is_some_and(|f| f.is_transparent(name))
	}
	pub fn crossing_codec_of(&self, native: &mir::NativeType, name: &str) -> Option<&'static str> {
		self.facets(library(native))?.crossing(name)
	}
	pub fn crossing_of(&self, native: &mir::NativeType, name: &str) -> Option<Wire> {
		Some(self.codec_wire(self.crossing_codec_of(native, name)?))
	}
	pub fn crossing_between(&self, outer: Wire, inner: Wire) -> Option<&str> {
		self.libraries.values().find_map(|l| {
			l.facets.crossings.iter().find_map(|(name, codec)| {
				let own = l.facets.encoder_codecs(name).next()?;
				(self.codec_wire(own) == outer && self.codec_wire(codec) == inner)
					.then_some(name.as_str())
			})
		})
	}
	pub fn register_codec_wire<C: WireCodec>(&mut self) {
		self.codec_wires.insert(C::NAME, C::WIRE);
	}
	pub fn codec_wire(&self, codec: &str) -> Wire {
		*self
			.codec_wires
			.get(codec)
			.unwrap_or_else(|| panic!("codec {codec:?} has no registered wire"))
	}
	pub fn codec_name(&self, codec: &str) -> Option<&'static str> {
		self.codec_wires.get_key_value(codec).map(|(k, _)| *k)
	}
	pub fn all_specializers(&self) -> Vec<(&str, &str)> {
		self.libraries
			.iter()
			.flat_map(|(l, lib)| lib.specializers().into_iter().map(move |n| (l.as_str(), n)))
			.collect()
	}
}

fn library(native: &mir::NativeType) -> Option<&str> {
	native.library.as_ref().map(Ident::as_str)
}
