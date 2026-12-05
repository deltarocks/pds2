use anyhow::{Result, anyhow, bail};
use pds_bytes_runtime::asn1::{Class, Kind, Tag};
use pds2_core::ast::Ident;
use pds2_core::hir::{self, TypeId};
use pds2_core::mir::{self, TypeKind, TypeMap};
use pds2_core::specializer::{VALUE, specialization_use};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Own {
	pub tag: Tag,
	pub constructed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tags {
	Any,
	Of(Vec<Tag>),
}

impl Tags {
	pub fn overlaps(&self, other: &Tags) -> bool {
		match (self, other) {
			(Tags::Of(a), Tags::Of(b)) => a.iter().any(|t| b.contains(t)),
			_ => true,
		}
	}
}

pub fn show(tag: Tag) -> String {
	match tag.class {
		Class::Universal => format!("[UNIVERSAL {}]", tag.number),
		Class::Application => format!("[APPLICATION {}]", tag.number),
		Class::Context => format!("[{}]", tag.number),
		Class::Private => format!("[PRIVATE {}]", tag.number),
	}
}

pub fn show_tags(tags: &Tags) -> String {
	match tags {
		Tags::Any => "any tag".to_owned(),
		Tags::Of(t) => t.iter().map(|t| show(*t)).collect::<Vec<_>>().join(" | "),
	}
}

pub fn native_of(types: &TypeMap, mut id: TypeId) -> &mir::NativeType {
	loop {
		match &types[id].kind {
			TypeKind::Alias(t) => id = t.target,
			TypeKind::Native(n) => return n,
		}
	}
}

fn specializer<'n>(types: &TypeMap, id: TypeId, native: &'n mir::NativeType) -> Result<&'n str> {
	match &native.specializer {
		Some((s, _)) if s.as_str().starts_with("asn1_") => Ok(s.as_str()),
		_ => bail!("{} is not an ASN.1 type", types[id].name.readable_name()),
	}
}

pub struct StringKind {
	pub number: u32,
	pub kind: Option<Kind>,
}

pub fn string_kind(native: &mir::NativeType) -> Result<StringKind> {
	let name = native.attr("asn1").and_then(|a| a.first()).ok_or_else(|| {
		anyhow!("asn1_string needs `@asn1 <string type>`, e.g. `@asn1 UTF8String`")
	})?;
	let (number, kind) = match name.as_str() {
		"UTF8String" => (12, Some(Kind::Utf8)),
		"NumericString" => (18, Some(Kind::Numeric)),
		"PrintableString" => (19, Some(Kind::Printable)),
		"TeletexString" => (20, None),
		"VideotexString" => (21, None),
		"IA5String" => (22, Some(Kind::Ia5)),
		"UTCTime" => (23, Some(Kind::UtcTime)),
		"GeneralizedTime" => (24, Some(Kind::GeneralizedTime)),
		"GraphicString" => (25, None),
		"VisibleString" => (26, Some(Kind::Visible)),
		"GeneralString" => (27, None),
		"UniversalString" => (28, Some(Kind::Universal)),
		"BMPString" => (30, Some(Kind::Bmp)),
		"ObjectDescriptor" => (7, None),
		other => bail!("`@asn1 {other}` is not an ASN.1 string type"),
	};
	Ok(StringKind { number, kind })
}

fn const_arg<'n>(native: &'n mir::NativeType, name: &str) -> Option<&'n hir::Value> {
	native
		.const_args
		.iter()
		.find(|(n, _)| n.as_str() == name)
		.map(|(_, v)| v)
}

pub fn tag_arg(native: &mir::NativeType) -> Result<Tag> {
	let number = match const_arg(native, "number") {
		Some(hir::Value::Number(n)) => {
			u32::try_from(*n).map_err(|_| anyhow!("tag number {n} is out of range"))?
		}
		Some(v) => bail!("tag `number` should be a number, got {v:?}"),
		None => bail!("a tag needs a constant `number`"),
	};
	let class = match const_arg(native, "class") {
		None => Class::Context,
		Some(hir::Value::UnionDescriminator(c)) => match c.as_str() {
			"universal" => Class::Universal,
			"application" => Class::Application,
			"context" => Class::Context,
			"private" => Class::Private,
			other => bail!("tag class {other:?} is not universal, application, context or private"),
		},
		Some(v) => {
			bail!("tag `class` should be universal, application, context or private, got {v:?}")
		}
	};
	Ok(Tag { class, number })
}

pub fn value(native: &mir::NativeType) -> Result<&mir::Type> {
	specialization_use(native, VALUE).ok_or_else(|| anyhow!("generic {VALUE:?} is not bound"))
}

pub fn own(types: &TypeMap, id: TypeId) -> Result<Option<Own>> {
	let native = native_of(types, id);
	let universal = |number, constructed| {
		Ok(Some(Own {
			tag: Tag::universal(number),
			constructed,
		}))
	};
	match specializer(types, id, native)? {
		"asn1_boolean" => universal(1, false),
		"asn1_integer" => universal(2, false),
		"asn1_bit_string" => universal(3, false),
		"asn1_octet_string" => universal(4, false),
		"asn1_null" => universal(5, false),
		"asn1_object_identifier" => universal(6, false),
		"asn1_enumerated" => universal(10, false),
		"asn1_relative_oid" => universal(13, false),
		"asn1_string" => universal(string_kind(native)?.number, false),
		"asn1_sequence" | "asn1_sequence_of" => universal(16, true),
		"asn1_set" | "asn1_set_of" => universal(17, true),
		"asn1_explicit" => Ok(Some(Own {
			tag: tag_arg(native)?,
			constructed: true,
		})),
		"asn1_implicit" => {
			let inner = value(native)?.target;
			let Some(inner) = own(types, inner)? else {
				bail!(
					"{} has no tag of its own to replace, tag it `explicit`",
					types[inner].name.readable_name()
				);
			};
			Ok(Some(Own {
				tag: tag_arg(native)?,
				constructed: inner.constructed,
			}))
		}
		"asn1_choice" | "asn1_any" => Ok(None),
		other => bail!("unknown ASN.1 specializer {other:?}"),
	}
}

pub fn tags(types: &TypeMap, id: TypeId) -> Result<Tags> {
	tags_within(types, id, 0)
}

fn tags_within(types: &TypeMap, id: TypeId, depth: usize) -> Result<Tags> {
	if let Some(own) = own(types, id)? {
		return Ok(Tags::Of(vec![own.tag]));
	}
	let native = native_of(types, id);
	if specializer(types, id, native)? == "asn1_any" {
		return Ok(Tags::Any);
	}
	if depth > 64 {
		bail!(
			"{} is an untagged CHOICE nested in itself",
			types[id].name.readable_name()
		);
	}
	let mut out = Vec::new();
	for (_, arm) in &native.fields {
		match tags_within(types, arm.target, depth + 1)? {
			Tags::Any => return Ok(Tags::Any),
			Tags::Of(t) => out.extend(t),
		}
	}
	Ok(Tags::Of(out))
}

pub fn distinct<'a>(
	types: &TypeMap,
	arms: impl IntoIterator<Item = (&'a Ident, TypeId)>,
) -> Result<Vec<(&'a Ident, Tags)>> {
	let arms = arms
		.into_iter()
		.map(|(name, ty)| Ok((name, tags(types, ty)?)))
		.collect::<Result<Vec<_>>>()?;
	for (i, (a, at)) in arms.iter().enumerate() {
		for (b, bt) in &arms[i + 1..] {
			if at.overlaps(bt) {
				bail!(
					"{a:?} ({}) and {b:?} ({}) can't be told apart by their tags",
					show_tags(at),
					show_tags(bt)
				);
			}
		}
	}
	Ok(arms)
}
