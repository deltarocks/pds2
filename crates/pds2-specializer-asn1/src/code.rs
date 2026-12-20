use anyhow::{Result, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds_bytes_runtime::asn1::{Class, Tag, identifier};
use pds2_core::ast::Ident;
use pds2_core::specializer::{CodecCx, RustCodecCx, RustCx};

use crate::Rules;
use crate::tags::Own;

pub fn asn1() -> rust::Tokens {
	quote!($(rust::import("crate::pds", "asn1")))
}

pub fn rules(r: Rules) -> rust::Tokens {
	quote!($(rust::import("crate::pds::asn1", r.module())))
}

pub fn error(variant: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", variant)) {}))
}

pub fn tag(t: Tag) -> rust::Tokens {
	let class = match t.class {
		Class::Universal => "Universal",
		Class::Application => "Application",
		Class::Context => "Context",
		Class::Private => "Private",
	};
	let a = &asn1();
	quote!($a::Tag { class: $a::Class::$class, number: $(t.number.to_string()) })
}

pub fn tag_list(tags: &[Tag]) -> rust::Tokens {
	quote!(&[$(for t in tags join (, ) => $(tag(*t)))])
}

pub fn tag_pattern(tags: &[Tag]) -> rust::Tokens {
	quote!($(for t in tags join ( | ) => $(tag(*t))))
}

pub fn bytes(b: &[u8]) -> String {
	let items: Vec<String> = b.iter().map(|b| format!("{b:#04x}")).collect();
	format!("&[{}]", items.join(", "))
}

pub fn check(ctx: &RustCx) -> Result<()> {
	ensure!(!ctx.view, "ASN.1 types have no views");
	ensure!(ctx.core.params.is_empty(), "ASN.1 types take no arguments");
	Ok(())
}

pub fn deref_slot(ctx: &RustCx, slot: &Ident, value: rust::Tokens) -> rust::Tokens {
	if ctx.core.boxed(slot) {
		quote!((*$value))
	} else {
		value
	}
}

pub struct Body {
	pub ser: rust::Tokens,
	pub de: rust::Tokens,
	pub size: rust::Tokens,
}

pub fn tlv_functions(ctx: &RustCodecCx, rules_of: Rules, own: Own, body: Body) -> rust::Tokens {
	let content_size = &ctx.func("content_size");
	let serialize_content = &ctx.func("serialize_content");
	let deserialize_content = &ctx.func("deserialize_content");
	let (pinput, poutput, presult) = ctx.io();
	let (pinput, poutput, presult) = (&pinput, &poutput, &presult);
	let a = &asn1();
	let id = identifier(own.tag, own.constructed);
	let ser_out = if body
		.ser
		.to_string()
		.is_ok_and(|s| s.contains("output"))
	{
		"output"
	} else {
		"_output"
	};
	quote! {
		pub fn $(ctx.func("serialize"))(_0: &Ty, output: &mut $poutput) -> $presult<()> {
			$a::write_header(output, $(bytes(&id)), $content_size(_0));
			$serialize_content(_0, output)
		}

		pub fn $(ctx.func("deserialize"))(input: &mut $pinput) -> $presult<Ty> {
			let (constructed, mut content) = $(rules(rules_of))::tlv(input, $(tag(own.tag)))?;
			let v = $deserialize_content(&mut content, constructed)?;
			$a::done(&content)?;
			Ok(v)
		}

		pub fn $(ctx.func("size_of"))(_0: &Ty) -> usize {
			$a::tlv_size($(id.len().to_string()), $content_size(_0))
		}

		pub fn $serialize_content(_0: &Ty, $ser_out: &mut $poutput) -> $presult<()> {
			$(body.ser)
		}

		pub fn $deserialize_content(input: &mut $pinput, constructed: bool) -> $presult<Ty> {
			$(body.de)
		}

		pub fn $content_size(_0: &Ty) -> usize {
			$(body.size)
		}
	}
}
