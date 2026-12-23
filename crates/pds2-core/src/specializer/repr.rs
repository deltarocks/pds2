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
pub enum RustBacking {
	Shared {
		bound: (&'static str, &'static str),
		over_slice: (&'static str, &'static str),
	},
	Borrowed {
		bound: (&'static str, &'static str),
	},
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

fn rust_generics(params: &[&str]) -> rust::Tokens {
	if params.is_empty() {
		return quote!();
	}
	quote!(<$(for p in params join(, ) => $(*p))>)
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
		let (module, name) = match self.backing {
			Some(RustBacking::Shared { over_slice, .. }) => over_slice,
			_ => self.input,
		};
		rust::import(module, name)
	}
	pub fn signature(
		&self,
		requirements: IoRequirements<Rust>,
		result: rust::Tokens,
		borrows: bool,
	) -> RustSignature {
		let life: &[&str] = if borrows { &["'i"] } else { &[] };
		let (input, de_params, backing) = match self.backing {
			Some(RustBacking::Shared { bound, .. }) => {
				let bound = rust::import(bound.0, bound.1);
				(
					quote!($(self.input())<'static, B>),
					vec!["B"],
					vec![quote!($bound<'static>)],
				)
			}
			Some(RustBacking::Borrowed { bound }) if !requirements.input.is_empty() => {
				let bound = rust::import(bound.0, bound.1);
				(
					quote!($(self.input())<'i, B>),
					vec!["'i", "B"],
					vec![quote!($bound<'i, Slice = &'i [u8]>)],
				)
			}
			_ => (
				quote!($(self.input())$(rust_generics(life))),
				life.to_vec(),
				vec![],
			),
		};
		let sinks = match self.backing {
			Some(RustBacking::Shared { .. }) => true,
			_ => !requirements.output.is_empty(),
		};
		let with_sink = |used: bool| {
			let sink: &[&str] = if used { &["S"] } else { &[] };
			rust_generics(&[life, sink].concat())
		};
		let sized = !requirements.size.is_empty();
		RustSignature {
			input,
			output: if sinks {
				quote!($(self.output())<S>)
			} else {
				quote!($(self.output()))
			},
			result,
			de_generics: rust_generics(&de_params),
			de_where: rust_where(
				"B",
				backing
					.into_iter()
					.chain(requirements.input.iter().cloned())
					.collect(),
			),
			ser_generics: with_sink(sinks),
			ser_where: rust_where("S", requirements.output.to_vec()),
			size_generics: with_sink(sized),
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
