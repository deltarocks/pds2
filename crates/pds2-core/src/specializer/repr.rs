use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use super::context::{NativeCx, RustCx, TsCx};
use super::traits::IoRequirements;
use crate::lang::JavaScript;

/// A token type a generator produces, tied to its dedicated codegen storage in
/// [`Registry`](super::Registry) (one field per language: trait objects of different `T`
/// can't share a map).
pub trait Codec<R: Repr>: 'static {
	const NAME: &'static str;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Wire {
	Bytes,
	Bits,
}

impl Wire {
	pub const fn name(self) -> &'static str {
		match self {
			Self::Bytes => "bytes",
			Self::Bits => "bits",
		}
	}
	pub const fn bit_sized(self) -> bool {
		matches!(self, Self::Bits)
	}
}

pub trait WireCodec: 'static {
	const NAME: &'static str;
	const WIRE: Wire;
}

#[derive(Debug, Clone, Copy)]
pub struct RustBacking {
	pub bound: (&'static str, &'static str),
	pub over_slice: (&'static str, &'static str),
}

#[derive(Debug, Clone, Copy)]
pub struct RustIo {
	pub input: (&'static str, &'static str),
	pub output: (&'static str, &'static str),
	pub from_slice: &'static str,
	pub backing: Option<RustBacking>,
}

pub struct RustSignature {
	pub input: rust::Tokens,
	pub output: rust::Tokens,
	pub result: rust::Tokens,
	pub de_generics: rust::Tokens,
	pub de_where: rust::Tokens,
	pub ser_generics: rust::Tokens,
	pub ser_where: rust::Tokens,
	pub size_generics: rust::Tokens,
	pub size_context: rust::Tokens,
	pub size_where: rust::Tokens,
}

fn rust_where(param: &str, bounds: Vec<rust::Tokens>) -> rust::Tokens {
	if bounds.is_empty() {
		return quote!();
	}
	quote!($[' ']where $param: $(for b in bounds join ( + ) => $b))
}

pub fn ts_narrowed(
	base: Tokens<JavaScript>,
	requirements: &[Tokens<JavaScript>],
) -> Tokens<JavaScript> {
	quote!($base$(for r in requirements => $[' ']& $r))
}

pub fn ts_size_context(requirements: &[Tokens<JavaScript>]) -> Tokens<JavaScript> {
	if requirements.is_empty() {
		return quote!();
	}
	quote!(, context: $(for r in requirements join ( & ) => $r))
}

impl RustIo {
	pub fn input(&self) -> rust::Import {
		rust::import(self.input.0, self.input.1)
	}
	pub fn output(&self) -> rust::Import {
		rust::import(self.output.0, self.output.1)
	}
	pub fn over_slice(&self) -> rust::Import {
		let (module, name) = self.backing.map_or(self.input, |b| b.over_slice);
		rust::import(module, name)
	}
	pub fn signature(
		&self,
		requirements: IoRequirements<Rust>,
		result: rust::Tokens,
	) -> RustSignature {
		let Some(backing) = self.backing else {
			return RustSignature {
				input: quote!($(self.input())),
				output: quote!($(self.output())),
				result,
				de_generics: quote!(),
				de_where: quote!(),
				ser_generics: quote!(),
				ser_where: quote!(),
				size_generics: quote!(),
				size_context: quote!(),
				size_where: quote!(),
			};
		};
		let sized = !requirements.size.is_empty();
		let backing = rust::import(backing.bound.0, backing.bound.1);
		RustSignature {
			input: quote!($(self.input())<'static, B>),
			output: quote!($(self.output())<S>),
			result,
			de_generics: quote!(<B>),
			de_where: rust_where(
				"B",
				std::iter::once(quote!($backing<'static>))
					.chain(requirements.input.iter().cloned())
					.collect(),
			),
			ser_generics: quote!(<S>),
			ser_where: rust_where("S", requirements.output.to_vec()),
			size_generics: if sized { quote!(<S>) } else { quote!() },
			size_context: if sized { quote!(, context: &mut S) } else { quote!() },
			size_where: rust_where("S", requirements.size.to_vec()),
		}
	}
}

pub trait RustWireCodec<R: RustRepr>: Codec<R> + WireCodec {
	const IO: RustIo;
}

#[derive(Debug, Clone, Copy)]
pub struct TsIo {
	pub namespace: Option<&'static str>,
}

pub trait TsWireCodec: Codec<TsDefault> + WireCodec {
	const IO: TsIo;
}

pub trait Repr: 'static {
	type Lang: LanguageTokens;
	const NAME: &'static str;
	const TEST_ROOTS: bool;
	type Cx<'a>: AsRef<NativeCx<'a, Self::Lang>>;
}

pub trait RustRepr: for<'a> Repr<Lang = Rust, Cx<'a> = RustCx<'a>> {}

pub struct RustDefault;

impl Repr for RustDefault {
	type Lang = Rust;
	const NAME: &'static str = "default";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustDefault {}

pub struct RustShared;

impl Repr for RustShared {
	type Lang = Rust;
	const NAME: &'static str = "shared";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustShared {}

pub struct RustView;

impl Repr for RustView {
	type Lang = Rust;
	const NAME: &'static str = "view";
	const TEST_ROOTS: bool = false;
	type Cx<'a> = RustCx<'a>;
}

impl RustRepr for RustView {}

pub struct TsDefault;

impl Repr for TsDefault {
	type Lang = JavaScript;
	const NAME: &'static str = "default";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = TsCx<'a>;
}

pub struct LeanModel;

impl Repr for LeanModel {
	type Lang = crate::lang::Lean;
	const NAME: &'static str = "model";
	const TEST_ROOTS: bool = true;
	type Cx<'a> = NativeCx<'a, crate::lang::Lean>;
}

pub trait LanguageTokens: Lang + Sized + 'static {
	const NAME: &'static str;
}

impl LanguageTokens for Rust {
	const NAME: &'static str = "rust";
}

impl LanguageTokens for crate::lang::Lean {
	const NAME: &'static str = "lean";
}

impl LanguageTokens for JavaScript {
	const NAME: &'static str = "ts";
}

pub fn output_root<C: Codec<R>, R: Repr>() -> (&'static str, &'static str, &'static str) {
	(R::Lang::NAME, R::NAME, C::NAME)
}

pub fn repr_name<R: Repr>() -> String {
	format!("{}::{}", R::Lang::NAME, R::NAME)
}
