use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, ensure};
use genco::prelude::*;
use heck::ToUpperCamelCase as _;
use rust::Tokens;

use super::Dir;
use super::meta::{Loc, RustMeta};
use crate::ast::Ident;
use crate::hir::TypeId;
use crate::mir::{TypeKind, TypeMap};
use crate::specializer::Registry;

pub(super) fn codec_item_name(codec: &str, item: &str) -> String {
	format!("{}{item}", codec.to_upper_camel_case())
}

/// the variant of a codec error holding the errors of the runtime code
const RUNTIME_ERROR: &str = "Error";

fn codec_error(codec: &str, thrown: &[(String, Tokens)], leaves: &[String]) -> Tokens {
	let error = &codec_item_name(codec, "Error");
	let result = &codec_item_name(codec, "Result");
	let runtime: &Tokens = &quote!(crate::pds::Error);
	let too_deep: &Tokens = &quote!(crate::pds::stack::TooDeep);
	let codec_error: &Tokens = &quote!(crate::pds::CodecError);
	let all: Vec<(String, Tokens)> = std::iter::once((RUNTIME_ERROR.to_owned(), runtime.clone()))
		.chain(thrown.iter().cloned())
		.collect();
	let all = &all;
	quote! {
		#[derive(Debug)]
		pub enum $error {
			$(for (v, ty) in all join ($['\r']) => $v($ty),)
		}

		$(for (v, ty) in all join ($['\n']) =>
			impl ::core::convert::From<$ty> for $error {
				fn from(e: $ty) -> Self {
					Self::$v(e)
				}
			}
		)

		$(for leaf in leaves join ($['\n']) =>
			impl ::core::convert::From<crate::pds::$leaf> for $error {
				fn from(e: crate::pds::$leaf) -> Self {
					Self::$RUNTIME_ERROR($runtime::from(e))
				}
			}
		)

		impl ::core::convert::From<$too_deep> for $error {
			fn from(_: $too_deep) -> Self {
				Self::$RUNTIME_ERROR($runtime::from(crate::pds::TooDeep {}))
			}
		}

		impl ::core::fmt::Display for $error {
			fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
				match self {
					$(for (v, _) in all join ($['\r']) => Self::$v(e) => ::core::fmt::Display::fmt(e, f),)
				}
			}
		}

		impl ::core::error::Error for $error {}

		impl $codec_error for $error {
			fn is_not_enough_data(&self) -> bool {
				matches!(self, Self::$RUNTIME_ERROR(e) if $codec_error::is_not_enough_data(e))
			}
		}

		pub type $result<T, E = $error> = ::core::result::Result<T, E>;
	}
}

fn codec_error_crossing(outer: &str, inner: &str, thrown: &[(String, Tokens)]) -> Tokens {
	let outer = &codec_item_name(outer, "Error");
	let inner = &codec_item_name(inner, "Error");
	quote! {
		impl ::core::convert::From<$inner> for $outer {
			fn from(e: $inner) -> Self {
				match e {
					$inner::$RUNTIME_ERROR(e) => Self::$RUNTIME_ERROR(e),
					$(for (v, _) in thrown join ($['\r']) => $inner::$v(e) => Self::$v(e),)
				}
			}
		}
	}
}

pub(super) fn collect_codec_errors(
	owned: &RustMeta,
	metas: &[&RustMeta],
	input: &TypeMap,
	reg: &Registry,
	root: &Dir,
) -> Result<Vec<Tokens>> {
	let codecs: BTreeSet<&str> = metas
		.iter()
		.flat_map(|m| m.codecs.values())
		.flatten()
		.map(Ident::as_str)
		.collect();
	let mut crossings: BTreeSet<(&str, &str)> = BTreeSet::new();
	for meta in metas {
		for (id, set) in meta.codecs.iter() {
			let TypeKind::Native(native) = &input[*id].kind else {
				continue;
			};
			let Some(inner) = native
				.specializer
				.as_ref()
				.and_then(|(s, _)| reg.crossing_codec_of(native, s.as_str()))
			else {
				continue;
			};
			crossings.extend(
				set.iter()
					.map(|outer| (outer.as_str(), inner))
					.filter(|(outer, inner)| outer != inner),
			);
		}
	}
	let mut thrown: BTreeMap<&str, BTreeSet<TypeId>> = BTreeMap::new();
	let mut throwing: Vec<(TypeId, &str)> = Vec::new();
	for meta in metas {
		let repr = meta.repr();
		for (id, set) in meta.codecs.iter() {
			let TypeKind::Native(native) = &input[*id].kind else {
				continue;
			};
			for codec in set {
				if reg.is_never(input, *id) {
					let error = crate::specializer::specialization_use(native, "Error")
						.ok_or_else(|| {
							anyhow!("{} throws no error", input[*id].name.readable_name())
						})?
						.target;
					throwing.push((error, codec.as_str()));
				}
				for (scope, error) in &native.throws {
					if scope
						.as_ref()
						.is_none_or(|(r, c)| r.as_str() == repr && c == codec)
					{
						throwing.push((*error, codec.as_str()));
					}
				}
			}
		}
	}
	for (error, codec) in throwing {
		ensure!(
			input[error].error || matches!(&input[error].kind, TypeKind::Native(n) if n.is_error),
			"{} is thrown, declare it with `error(...)`",
			input[error].name.readable_name()
		);
		ensure!(
			owned.located(error).0 == root.0,
			"{} is thrown, declare it outside packages: the codec errors are in the root crate",
			input[error].name.readable_name()
		);
		thrown.entry(codec).or_default().insert(error);
	}
	loop {
		let mut grown = false;
		for (outer, inner) in &crossings {
			let from: Vec<TypeId> = thrown.get(inner).into_iter().flatten().copied().collect();
			let to = thrown.entry(outer).or_default();
			let before = to.len();
			to.extend(from);
			grown |= to.len() != before;
		}
		if !grown {
			break;
		}
	}
	let at_root = owned.at(Loc {
		krate: root.0,
		path: vec![],
	});
	let variants = |codec: &str| -> Result<Vec<(String, Tokens)>> {
		let mut out: Vec<(String, Tokens)> = Vec::new();
		for id in thrown.get(codec).into_iter().flatten() {
			let name = input[*id].name.item.as_str().to_upper_camel_case();
			if name == RUNTIME_ERROR
				&& matches!(&input[*id].kind, TypeKind::Native(n) if n.is_error && !n.error_generated)
			{
				continue;
			}
			ensure!(
				name != RUNTIME_ERROR && out.iter().all(|(n, _)| *n != name),
				"two errors of codec {codec} are named {name}"
			);
			out.push((name, at_root.ty(*id)));
		}
		Ok(out)
	};
	let leaves = |codec: &str| -> Vec<String> {
		thrown
			.get(codec)
			.into_iter()
			.flatten()
			.filter_map(|id| match &input[*id].kind {
				TypeKind::Native(n)
					if n.is_error
						&& !n.error_generated && input[*id].name.item.as_str() == RUNTIME_ERROR =>
				{
					Some(
						n.nested
							.iter()
							.map(|leaf| input[*leaf].name.item.as_str().to_owned()),
					)
				}
				_ => None,
			})
			.flatten()
			.collect()
	};
	let mut root_extras = Vec::new();
	for codec in codecs {
		root_extras.push(codec_error(codec, &variants(codec)?, &leaves(codec)));
	}
	for (outer, inner) in crossings {
		root_extras.push(codec_error_crossing(outer, inner, &variants(inner)?));
	}
	Ok(root_extras)
}
