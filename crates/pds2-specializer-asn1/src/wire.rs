use anyhow::{Result, ensure};
use pds_bytes_runtime::asn1::{self, Tag};
use pds_bytes_runtime::{Input as Rt, Output};
use pds2_specializer_bytes::Input;

use crate::tags::{Own, Tags, show};

pub fn rt<T>(at: usize, r: pds_bytes_runtime::Result<T>) -> Result<T> {
	r.map_err(|e| {
		let text = format!("byte {at}: {e}");
		anyhow::Error::new(e).context(text)
	})
}

pub fn written(f: impl FnOnce(&mut Output) -> pds_bytes_runtime::Result<()>) -> Result<Vec<u8>> {
	asn1::encoded(f).map_err(anyhow::Error::new)
}

pub fn put(out: &mut Vec<u8>, own: Own, content: &[u8]) {
	let mut header = Output::new();
	asn1::write_header(
		&mut header,
		&asn1::identifier(own.tag, own.constructed),
		content.len(),
	);
	out.extend(header.into_inner());
	out.extend_from_slice(content);
}

pub struct Element<'b> {
	pub tag: Tag,
	pub constructed: bool,
	pub raw: &'b [u8],
	content: &'b [u8],
	content_at: usize,
}

impl<'b> Element<'b> {
	pub fn content(&self) -> Input<'b> {
		Input::at(self.content, self.content_at)
	}
	pub fn read<T>(
		&self,
		f: impl FnOnce(&Rt<'b>, bool) -> pds_bytes_runtime::Result<T>,
	) -> Result<T> {
		let input = Rt::new(self.content);
		let v = rt(self.content_at, f(&input, self.constructed))?;
		rt(self.content_at, asn1::done(&input))?;
		Ok(v)
	}
}

pub fn element<'b>(input: &mut Input<'b>, der: bool) -> Result<Element<'b>> {
	let at = input.position();
	let raw = rt(at, asn1::raw_with(&Rt::new(input.peek()), der))?;
	let whole = Rt::new(raw);
	let (tag, constructed) = rt(at, asn1::read_identifier(&whole))?;
	whole.rewind(0);
	let (_, content) = rt(at, asn1::tlv_with(&whole, tag, der))?;
	let content = content.rest();
	let content_at = at + (content.as_ptr() as usize - raw.as_ptr() as usize);
	input.take(raw.len())?;
	Ok(Element {
		tag,
		constructed,
		raw,
		content,
		content_at,
	})
}

pub fn expect<'b>(input: &mut Input<'b>, own: Own, der: bool, name: &str) -> Result<Element<'b>> {
	let at = input.position();
	let el = element(input, der)?;
	ensure!(
		el.tag == own.tag,
		"byte {at}: {name} starts with {}, got {}",
		show(own.tag),
		show(el.tag)
	);
	Ok(el)
}

pub fn peek(input: &Input) -> Result<Option<Tag>> {
	rt(input.position(), asn1::peek(&Rt::new(input.peek())))
}

pub fn starts(input: &Input, tags: &Tags) -> Result<bool> {
	Ok(match (peek(input)?, tags) {
		(None, _) => false,
		(Some(_), Tags::Any) => true,
		(Some(t), Tags::Of(of)) => of.contains(&t),
	})
}

pub fn done(input: &Input, name: &str) -> Result<()> {
	if input.remaining() != 0 {
		let trailing = pds_bytes_runtime::Error::from(pds_bytes_runtime::TrailingData {
			remaining: input.remaining() as u64,
		});
		return Err(anyhow::Error::new(trailing).context(format!(
			"byte {}: {} bytes are left in {name}",
			input.position(),
			input.remaining()
		)));
	}
	Ok(())
}
