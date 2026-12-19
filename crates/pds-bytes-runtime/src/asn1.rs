use crate::bitstring::low;
use crate::{BitVec, Error, Input, Output, Result};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
	Universal,
	Application,
	Context,
	Private,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tag {
	pub class: Class,
	pub number: u32,
}

impl Tag {
	pub const fn new(class: Class, number: u32) -> Self {
		Tag { class, number }
	}
	pub const fn universal(number: u32) -> Self {
		Tag::new(Class::Universal, number)
	}
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
	Utf8,
	Numeric,
	Printable,
	Ia5,
	Visible,
	Universal,
	Bmp,
}

const EOC: Tag = Tag::universal(0);
const MAX_DEPTH: usize = 64;
const OCTET_STRING: Tag = Tag::universal(4);
const BIT_STRING: Tag = Tag::universal(3);

pub fn identifier(tag: Tag, constructed: bool) -> Vec<u8> {
	let class = match tag.class {
		Class::Universal => 0x00,
		Class::Application => 0x40,
		Class::Context => 0x80,
		Class::Private => 0xc0,
	} | if constructed { 0x20 } else { 0 };
	if tag.number < 31 {
		return vec![class | tag.number as u8];
	}
	let mut out = vec![class | 0x1f];
	let groups = (32 - tag.number.leading_zeros()).div_ceil(7);
	for i in (0..groups).rev() {
		let more = if i == 0 { 0 } else { 0x80 };
		out.push(((tag.number >> (7 * i)) & 0x7f) as u8 | more);
	}
	out
}

pub fn read_identifier(input: &Input) -> Result<(Tag, bool)> {
	let first = input.read()?;
	let class = match first >> 6 {
		0 => Class::Universal,
		1 => Class::Application,
		2 => Class::Context,
		_ => Class::Private,
	};
	let constructed = first & 0x20 != 0;
	let mut number = u32::from(first & 0x1f);
	if number == 0x1f {
		if input.peek()? == 0x80 {
			return Err(Error::NonMinimalTag(crate::NonMinimalTag {}));
		}
		number = 0;
		loop {
			let b = input.read()?;
			if number > u32::MAX >> 7 {
				return Err(Error::IntegerOverflow(crate::IntegerOverflow {}));
			}
			number = (number << 7) | u32::from(b & 0x7f);
			if b & 0x80 == 0 {
				break;
			}
		}
		if number < 31 {
			return Err(Error::NonMinimalTag(crate::NonMinimalTag {}));
		}
	}
	Ok((Tag { class, number }, constructed))
}

fn read_len(input: &Input, der: bool) -> Result<Option<usize>> {
	let first = input.read()?;
	match first {
		0..0x80 => return Ok(Some(usize::from(first))),
		0x80 if der => return Err(Error::IndefiniteLength(crate::IndefiniteLength {})),
		0x80 => return Ok(None),
		0xff => return Err(Error::ReservedLength(crate::ReservedLength {})),
		_ => {}
	}
	let mut len = 0usize;
	for i in 0..first & 0x7f {
		let b = input.read()?;
		if der && i == 0 && b == 0 {
			return Err(Error::NonMinimalLength(crate::NonMinimalLength {}));
		}
		if len > usize::MAX >> 8 {
			return Err(Error::InvalidLength(crate::InvalidLength {}));
		}
		len = (len << 8) | usize::from(b);
	}
	if der && len < 0x80 {
		return Err(Error::NonMinimalLength(crate::NonMinimalLength {}));
	}
	Ok(Some(len))
}

fn indefinite_len(input: &Input) -> Result<usize> {
	let start = input.offset();
	let mut depth = 0usize;
	loop {
		let at = input.offset();
		let (tag, constructed) = read_identifier(input)?;
		let len = read_len(input, false)?;
		if tag == EOC {
			if constructed || len != Some(0) {
				return Err(Error::MalformedEndOfContents(crate::MalformedEndOfContents {}));
			}
			if depth == 0 {
				input.rewind(start);
				return Ok(at - start);
			}
			depth -= 1;
			continue;
		}
		match len {
			Some(n) => {
				input.u8_slice(n)?;
			}
			None if constructed => {
				depth += 1;
				if depth > MAX_DEPTH {
					return Err(Error::TooDeep(crate::TooDeep {}));
				}
			}
			None => return Err(Error::IndefinitePrimitive(crate::IndefinitePrimitive {})),
		}
	}
}

fn content<'i>(input: &Input<'i>, constructed: bool, der: bool) -> Result<Input<'i>> {
	match read_len(input, der)? {
		Some(n) => input.take(n),
		None if constructed => {
			let n = indefinite_len(input)?;
			let content = input.take(n)?;
			input.u8_slice(2)?;
			Ok(content)
		}
		None => Err(Error::IndefinitePrimitive(crate::IndefinitePrimitive {})),
	}
}

pub fn peek(input: &Input) -> Result<Option<Tag>> {
	if input.remaining() == 0 {
		return Ok(None);
	}
	let at = input.offset();
	let tag = read_identifier(input);
	input.rewind(at);
	Ok(Some(tag?.0))
}

pub fn tag(input: &Input) -> Result<Tag> {
	peek(input)?.ok_or_else(|| input.short(1))
}

pub fn peek_in(input: &Input, tags: &[Tag]) -> Result<bool> {
	Ok(peek(input)?.is_some_and(|t| tags.contains(&t)))
}

pub fn done(input: &Input) -> Result<()> {
	match input.remaining() {
		0 => Ok(()),
		remaining => Err(Error::TrailingData(crate::TrailingData {
			remaining: remaining as u64,
		})),
	}
}

pub fn constructed(constructed: bool) -> Result<()> {
	match constructed {
		true => Ok(()),
		false => Err(Error::ExpectedConstructed(crate::ExpectedConstructed {})),
	}
}

pub fn primitive(constructed: bool) -> Result<()> {
	match constructed {
		false => Ok(()),
		true => Err(Error::ExpectedPrimitive(crate::ExpectedPrimitive {})),
	}
}

pub fn tlv_with<'i>(input: &Input<'i>, tag: Tag, der: bool) -> Result<(bool, Input<'i>)> {
	let (got, constructed) = read_identifier(input)?;
	if got != tag {
		return Err(Error::UnexpectedTag(crate::UnexpectedTag {}));
	}
	Ok((constructed, content(input, constructed, der)?))
}

pub fn raw_with<'i>(input: &Input<'i>, der: bool) -> Result<&'i [u8]> {
	let start = input.offset();
	let (_, constructed) = read_identifier(input)?;
	content(input, constructed, der)?;
	let end = input.offset();
	input.rewind(start);
	input.u8_slice(end - start)
}

fn validate(input: &Input, der: bool, depth: usize) -> Result<()> {
	if depth > MAX_DEPTH {
		return Err(Error::TooDeep(crate::TooDeep {}));
	}
	while input.remaining() > 0 {
		let (_, constructed) = read_identifier(input)?;
		let inner = content(input, constructed, der)?;
		if constructed {
			validate(&inner, der, depth + 1)?;
		}
	}
	Ok(())
}

pub fn any_with(input: &Input, der: bool) -> Result<Vec<u8>> {
	let raw = raw_with(input, der)?;
	validate(&Input::new(raw), der, 0)?;
	Ok(raw.to_vec())
}

pub fn write_any_with<S>(output: &mut Output<S>, v: &[u8], der: bool) -> Result<()> {
	let input = Input::new(v);
	raw_with(&input, der)?;
	done(&input)?;
	validate(&Input::new(v), der, 0)?;
	output.write(v);
	Ok(())
}

pub fn len_size(len: usize) -> usize {
	match len {
		0..0x80 => 1,
		_ => 1 + (usize::BITS - len.leading_zeros()).div_ceil(8) as usize,
	}
}

pub fn tlv_size(identifier: usize, len: usize) -> usize {
	identifier + len_size(len) + len
}

pub fn write_header<S>(output: &mut Output<S>, identifier: &[u8], len: usize) {
	output.write(identifier);
	if len < 0x80 {
		output.write(&[len as u8]);
		return;
	}
	let bytes = len.to_be_bytes();
	let skip = (len.leading_zeros() / 8) as usize;
	output.write(&[0x80 | (bytes.len() - skip) as u8]);
	output.write(&bytes[skip..]);
}

pub fn encoded<E>(f: impl FnOnce(&mut Output) -> Result<(), E>) -> Result<Vec<u8>, E> {
	let mut out = Output::new();
	f(&mut out)?;
	Ok(out.into_inner())
}

pub fn boolean_with(input: &Input, constructed: bool, der: bool) -> Result<bool> {
	primitive(constructed)?;
	let [b] = input.exact::<1>()?;
	done(input)?;
	if der && b != 0 && b != 0xff {
		return Err(Error::NonCanonicalBool(crate::NonCanonicalBool {}));
	}
	Ok(b != 0)
}

pub fn write_boolean<S>(output: &mut Output<S>, v: bool) {
	output.write(&[if v { 0xff } else { 0 }]);
}

fn minimal(bytes: &[u8]) -> Result<()> {
	match bytes {
		[] => Err(Error::EmptyInteger(crate::EmptyInteger {})),
		[0, b, ..] if b & 0x80 == 0 => Err(Error::NonMinimalInteger(crate::NonMinimalInteger {})),
		[0xff, b, ..] if b & 0x80 != 0 => Err(Error::NonMinimalInteger(crate::NonMinimalInteger {})),
		_ => Ok(()),
	}
}

pub fn integer(input: &Input, constructed: bool) -> Result<i128> {
	primitive(constructed)?;
	let bytes = input.rest();
	minimal(bytes)?;
	if bytes.len() > 16 {
		return Err(Error::IntegerOverflow(crate::IntegerOverflow {}));
	}
	let fill = if bytes[0] & 0x80 != 0 { 0xff } else { 0 };
	let mut buf = [fill; 16];
	buf[16 - bytes.len()..].copy_from_slice(bytes);
	Ok(i128::from_be_bytes(buf))
}

pub fn integer_size(v: i128) -> usize {
	let sign = if v < 0 { !v } else { v };
	(128 - sign.leading_zeros() as usize) / 8 + 1
}

pub fn write_integer<S>(output: &mut Output<S>, v: i128) {
	let bytes = v.to_be_bytes();
	output.write(&bytes[16 - integer_size(v)..]);
}

pub fn big_integer(input: &Input, constructed: bool) -> Result<Vec<u8>> {
	primitive(constructed)?;
	let bytes = input.rest();
	minimal(bytes)?;
	Ok(bytes.to_vec())
}

pub fn write_big_integer<S>(output: &mut Output<S>, v: &[u8]) -> Result<()> {
	minimal(v)?;
	output.write(v);
	Ok(())
}

pub fn null(input: &Input, constructed: bool) -> Result<()> {
	primitive(constructed)?;
	done(input)
}

fn segments(
	input: &Input,
	tag: Tag,
	depth: usize,
	each: &mut dyn FnMut(&[u8]) -> Result<()>,
) -> Result<()> {
	if depth > MAX_DEPTH {
		return Err(Error::TooDeep(crate::TooDeep {}));
	}
	while input.remaining() > 0 {
		let (constructed, segment) = tlv_with(input, tag, false)?;
		match constructed {
			true => segments(&segment, tag, depth + 1, each)?,
			false => each(segment.rest())?,
		}
	}
	Ok(())
}

pub fn octets_with(input: &Input, constructed: bool, der: bool) -> Result<Vec<u8>> {
	if !constructed {
		return Ok(input.rest().to_vec());
	}
	if der {
		return Err(Error::ConstructedInDer(crate::ConstructedInDer {}));
	}
	let mut out = Vec::new();
	segments(input, OCTET_STRING, 0, &mut |s| {
		out.extend_from_slice(s);
		Ok(())
	})?;
	Ok(out)
}

fn bit_segment(content: &[u8], der: bool) -> Result<BitVec> {
	let (&unused, bytes) = content.split_first().ok_or(Error::InvalidUnusedBits(crate::InvalidUnusedBits {}))?;
	if unused > 7 || (bytes.is_empty() && unused != 0) {
		return Err(Error::InvalidUnusedBits(crate::InvalidUnusedBits {}));
	}
	let mut bytes = bytes.to_vec();
	if let Some(last) = bytes.last_mut()
		&& *last & low(unused) != 0
	{
		if der {
			return Err(Error::NonZeroPaddingBits(crate::NonZeroPaddingBits {}));
		}
		*last &= !low(unused);
	}
	Ok(BitVec { bytes, unused })
}

pub fn bit_string_with(input: &Input, constructed: bool, der: bool) -> Result<BitVec> {
	if !constructed {
		return bit_segment(input.rest(), der);
	}
	if der {
		return Err(Error::ConstructedInDer(crate::ConstructedInDer {}));
	}
	let mut out = BitVec::default();
	segments(input, BIT_STRING, 0, &mut |s| {
		if out.unused != 0 {
			return Err(Error::InvalidUnusedBits(crate::InvalidUnusedBits {}));
		}
		let s = bit_segment(s, false)?;
		out.bytes.extend_from_slice(&s.bytes);
		out.unused = s.unused;
		Ok(())
	})?;
	Ok(out)
}

pub fn bit_string_size(v: &BitVec) -> usize {
	1 + v.bytes.len()
}

pub fn write_bit_string<S>(output: &mut Output<S>, v: &BitVec) {
	output.write(&[v.unused]);
	output.write(&v.bytes);
}

fn subidentifiers(bytes: &[u8]) -> Result<Vec<u128>> {
	if bytes.is_empty() {
		return Err(Error::EmptyOid(crate::EmptyOid {}));
	}
	let mut out = Vec::new();
	let mut acc = 0u128;
	let mut fresh = true;
	for &b in bytes {
		if fresh && b == 0x80 {
			return Err(Error::NonMinimalSubidentifier(crate::NonMinimalSubidentifier {}));
		}
		if acc >> 121 != 0 {
			return Err(Error::IntegerOverflow(crate::IntegerOverflow {}));
		}
		acc = (acc << 7) | u128::from(b & 0x7f);
		fresh = b & 0x80 == 0;
		if fresh {
			out.push(acc);
			acc = 0;
		}
	}
	match fresh {
		true => Ok(out),
		false => Err(Error::TruncatedSubidentifier(crate::TruncatedSubidentifier {})),
	}
}

fn dotted(f: &mut std::fmt::Formatter<'_>, arcs: &[u128]) -> std::fmt::Result {
	for (i, arc) in arcs.iter().enumerate() {
		if i > 0 {
			f.write_str(".")?;
		}
		write!(f, "{arc}")?;
	}
	Ok(())
}

fn arcs(s: &str) -> Result<Vec<u128>> {
	s.split('.')
		.map(|a| {
			let canonical = a == "0" || (!a.is_empty() && !a.starts_with('0'));
			let digits = a.bytes().all(|b| b.is_ascii_digit());
			match canonical && digits {
				true => a.parse().map_err(|_| Error::IntegerOverflow(crate::IntegerOverflow {})),
				false => Err(Error::InvalidOidText(crate::InvalidOidText {})),
			}
		})
		.collect()
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Oid(Vec<u128>);

impl Oid {
	pub fn new(arcs: Vec<u128>) -> Result<Oid> {
		match arcs.as_slice() {
			[0 | 1, 0..40, ..] => Ok(Oid(arcs)),
			[2, b, ..] if b.checked_add(80).is_some() => Ok(Oid(arcs)),
			_ => Err(Error::InvalidOid(crate::InvalidOid {})),
		}
	}
	pub fn arcs(&self) -> &[u128] {
		&self.0
	}
	fn subidentifiers(&self) -> Vec<u128> {
		let mut ids = self.0[1..].to_vec();
		ids[0] += self.0[0] * 40;
		ids
	}
}

impl std::fmt::Display for Oid {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		dotted(f, &self.0)
	}
}

impl std::str::FromStr for Oid {
	type Err = Error;
	fn from_str(s: &str) -> Result<Oid> {
		Oid::new(arcs(s)?)
	}
}

impl TryFrom<&str> for Oid {
	type Error = Error;
	fn try_from(s: &str) -> Result<Oid> {
		s.parse()
	}
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelativeOid(Vec<u128>);

impl RelativeOid {
	pub fn new(arcs: Vec<u128>) -> Result<RelativeOid> {
		match arcs.is_empty() {
			true => Err(Error::EmptyOid(crate::EmptyOid {})),
			false => Ok(RelativeOid(arcs)),
		}
	}
	pub fn arcs(&self) -> &[u128] {
		&self.0
	}
}

impl std::fmt::Display for RelativeOid {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		dotted(f, &self.0)
	}
}

impl std::str::FromStr for RelativeOid {
	type Err = Error;
	fn from_str(s: &str) -> Result<RelativeOid> {
		RelativeOid::new(arcs(s)?)
	}
}

impl TryFrom<&str> for RelativeOid {
	type Error = Error;
	fn try_from(s: &str) -> Result<RelativeOid> {
		s.parse()
	}
}

pub fn oid(input: &Input, constructed: bool) -> Result<Oid> {
	primitive(constructed)?;
	let ids = subidentifiers(input.rest())?;
	let (first, rest) = ids.split_first().expect("subidentifiers are not empty");
	let (a, b) = match *first {
		n @ 0..40 => (0, n),
		n @ 40..80 => (1, n - 40),
		n => (2, n - 80),
	};
	Ok(Oid([a, b]
		.into_iter()
		.chain(rest.iter().copied())
		.collect()))
}

pub fn relative_oid(input: &Input, constructed: bool) -> Result<RelativeOid> {
	primitive(constructed)?;
	Ok(RelativeOid(subidentifiers(input.rest())?))
}

fn subidentifier_size(n: u128) -> usize {
	(128 - (n | 1).leading_zeros() as usize).div_ceil(7)
}

fn write_subidentifiers<S>(output: &mut Output<S>, ids: &[u128]) {
	for &n in ids {
		let size = subidentifier_size(n);
		for i in (0..size).rev() {
			let more = if i == 0 { 0 } else { 0x80 };
			output.write(&[((n >> (7 * i)) & 0x7f) as u8 | more]);
		}
	}
}

pub fn oid_size(v: &Oid) -> usize {
	v.subidentifiers().into_iter().map(subidentifier_size).sum()
}

pub fn write_oid<S>(output: &mut Output<S>, v: &Oid) {
	write_subidentifiers(output, &v.subidentifiers());
}

pub fn relative_oid_size(v: &RelativeOid) -> usize {
	v.0.iter().copied().map(subidentifier_size).sum()
}

pub fn write_relative_oid<S>(output: &mut Output<S>, v: &RelativeOid) {
	write_subidentifiers(output, &v.0);
}

fn digits(b: &[u8]) -> Option<u32> {
	b.iter().try_fold(0u32, |acc, d| {
		d.is_ascii_digit().then(|| acc * 10 + u32::from(d - b'0'))
	})
}

fn clock(b: &[u8]) -> bool {
	let field = |i: usize, max: u32| digits(&b[i..i + 2]).is_some_and(|n| n <= max);
	let date = digits(&b[0..2]).is_some_and(|m| (1..=12).contains(&m))
		&& digits(&b[2..4]).is_some_and(|d| (1..=31).contains(&d));
	date && field(4, 23) && (b.len() < 8 || field(6, 59)) && (b.len() < 10 || field(8, 60))
}

fn offset(b: &[u8], minutes: bool) -> bool {
	match b.len() {
		2 => !minutes && digits(b).is_some_and(|h| h <= 23),
		4 => digits(&b[..2]).is_some_and(|h| h <= 23) && digits(&b[2..]).is_some_and(|m| m <= 59),
		_ => false,
	}
}

fn is_utc_time(s: &str, der: bool) -> bool {
	let b = s.as_bytes();
	let (body, zone) = match b.iter().position(|c| matches!(c, b'+' | b'-')) {
		Some(at) => (&b[..at], offset(&b[at + 1..], true)),
		None => match b.strip_suffix(b"Z") {
			Some(body) => (body, true),
			None => return false,
		},
	};
	let sized = match der {
		true => b.last() == Some(&b'Z') && body.len() == 12,
		false => matches!(body.len(), 10 | 12),
	};
	sized && zone && digits(&body[..2]).is_some() && clock(&body[2..])
}

fn is_generalized_time(s: &str, der: bool) -> bool {
	let b = s.as_bytes();
	let (body, zone) = match b.iter().position(|c| matches!(c, b'+' | b'-')) {
		Some(at) => (&b[..at], !der && offset(&b[at + 1..], false)),
		None => match b.strip_suffix(b"Z") {
			Some(body) => (body, true),
			None => (b, !der),
		},
	};
	let (main, fraction) = match body.iter().position(|c| matches!(c, b'.' | b',')) {
		Some(at) => (&body[..at], Some((body[at], &body[at + 1..]))),
		None => (body, None),
	};
	let fraction = match fraction {
		None => true,
		Some((sep, f)) => {
			!f.is_empty()
				&& f.iter().all(u8::is_ascii_digit)
				&& (!der || (sep == b'.' && f.last() != Some(&b'0')))
		}
	};
	let sized = match der {
		true => main.len() == 14,
		false => matches!(main.len(), 10 | 12 | 14),
	};
	sized && zone && fraction && digits(&main[..4]).is_some() && clock(&main[4..])
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Zone {
	Local,
	Utc,
	Offset(i16),
}

fn split_zone(b: &[u8]) -> Option<(&[u8], Zone)> {
	if let Some(body) = b.strip_suffix(b"Z") {
		return Some((body, Zone::Utc));
	}
	let Some(at) = b.iter().position(|c| matches!(c, b'+' | b'-')) else {
		return Some((b, Zone::Local));
	};
	let o = &b[at + 1..];
	let hours = digits(o.get(..2)?)?;
	let minutes = match o.len() {
		2 => 0,
		_ => digits(o.get(2..4)?)?,
	};
	let minutes = i16::try_from(hours * 60 + minutes).ok()?;
	let minutes = if b[at] == b'-' { -minutes } else { minutes };
	Some((&b[..at], Zone::Offset(minutes)))
}

fn write_zone(f: &mut std::fmt::Formatter<'_>, zone: Zone) -> std::fmt::Result {
	match zone {
		Zone::Local => Ok(()),
		Zone::Utc => f.write_str("Z"),
		Zone::Offset(m) => {
			let sign = if m < 0 { '-' } else { '+' };
			let m = m.unsigned_abs();
			write!(f, "{sign}{:02}{:02}", m / 60, m % 60)
		}
	}
}

fn two(b: &[u8], at: usize) -> Option<u8> {
	u8::try_from(digits(b.get(at..at + 2)?)?).ok()
}

fn checked<T: std::fmt::Display>(v: T, valid: fn(&str, bool) -> bool) -> Result<T> {
	match valid(&v.to_string(), true) {
		true => Ok(v),
		false => Err(Error::InvalidTime(crate::InvalidTime {})),
	}
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UtcTime {
	year: u8,
	month: u8,
	day: u8,
	hour: u8,
	minute: u8,
	second: Option<u8>,
	zone: Zone,
}

impl UtcTime {
	pub fn new(year: u8, month: u8, day: u8, hour: u8, minute: u8, second: u8) -> Result<UtcTime> {
		let v = UtcTime {
			year,
			month,
			day,
			hour,
			minute,
			second: Some(second),
			zone: Zone::Utc,
		};
		checked(v, is_utc_time)
	}
	fn read(s: &str, der: bool) -> Result<UtcTime> {
		if !is_utc_time(s, der) {
			return Err(Error::InvalidTime(crate::InvalidTime {}));
		}
		let (body, zone) = split_zone(s.as_bytes()).ok_or(Error::InvalidTime(crate::InvalidTime {}))?;
		let n = |at| two(body, at).ok_or(Error::InvalidTime(crate::InvalidTime {}));
		Ok(UtcTime {
			year: n(0)?,
			month: n(2)?,
			day: n(4)?,
			hour: n(6)?,
			minute: n(8)?,
			second: if body.len() == 12 { Some(n(10)?) } else { None },
			zone,
		})
	}
	pub fn year(&self) -> u8 {
		self.year
	}
	pub fn month(&self) -> u8 {
		self.month
	}
	pub fn day(&self) -> u8 {
		self.day
	}
	pub fn hour(&self) -> u8 {
		self.hour
	}
	pub fn minute(&self) -> u8 {
		self.minute
	}
	pub fn second(&self) -> Option<u8> {
		self.second
	}
	pub fn zone(&self) -> Zone {
		self.zone
	}
}

impl std::fmt::Display for UtcTime {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(
			f,
			"{:02}{:02}{:02}{:02}{:02}",
			self.year, self.month, self.day, self.hour, self.minute
		)?;
		if let Some(s) = self.second {
			write!(f, "{s:02}")?;
		}
		write_zone(f, self.zone)
	}
}

impl std::str::FromStr for UtcTime {
	type Err = Error;
	fn from_str(s: &str) -> Result<UtcTime> {
		UtcTime::read(s, false)
	}
}

impl TryFrom<&str> for UtcTime {
	type Error = Error;
	fn try_from(s: &str) -> Result<UtcTime> {
		s.parse()
	}
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GeneralizedTime {
	year: u16,
	month: u8,
	day: u8,
	hour: u8,
	minute: Option<u8>,
	second: Option<u8>,
	fraction: Option<String>,
	zone: Zone,
}

impl GeneralizedTime {
	pub fn new(
		year: u16,
		month: u8,
		day: u8,
		hour: u8,
		minute: u8,
		second: u8,
	) -> Result<GeneralizedTime> {
		let v = GeneralizedTime {
			year,
			month,
			day,
			hour,
			minute: Some(minute),
			second: Some(second),
			fraction: None,
			zone: Zone::Utc,
		};
		checked(v, is_generalized_time)
	}
	fn read(s: &str, der: bool) -> Result<GeneralizedTime> {
		if !is_generalized_time(s, der) {
			return Err(Error::InvalidTime(crate::InvalidTime {}));
		}
		let (body, zone) = split_zone(s.as_bytes()).ok_or(Error::InvalidTime(crate::InvalidTime {}))?;
		let (main, fraction) = match body.iter().position(|c| matches!(c, b'.' | b',')) {
			Some(at) => (&body[..at], Some(&s[at + 1..body.len()])),
			None => (body, None),
		};
		let n = |at| two(main, at).ok_or(Error::InvalidTime(crate::InvalidTime {}));
		let part = |at| match main.len() > at {
			true => n(at).map(Some),
			false => Ok(None),
		};
		Ok(GeneralizedTime {
			year: digits(&main[..4])
				.and_then(|y| u16::try_from(y).ok())
				.ok_or(Error::InvalidTime(crate::InvalidTime {}))?,
			month: n(4)?,
			day: n(6)?,
			hour: n(8)?,
			minute: part(10)?,
			second: part(12)?,
			fraction: fraction.map(str::to_owned),
			zone,
		})
	}
	pub fn year(&self) -> u16 {
		self.year
	}
	pub fn month(&self) -> u8 {
		self.month
	}
	pub fn day(&self) -> u8 {
		self.day
	}
	pub fn hour(&self) -> u8 {
		self.hour
	}
	pub fn minute(&self) -> Option<u8> {
		self.minute
	}
	pub fn second(&self) -> Option<u8> {
		self.second
	}
	pub fn fraction(&self) -> Option<&str> {
		self.fraction.as_deref()
	}
	pub fn zone(&self) -> Zone {
		self.zone
	}
}

impl std::fmt::Display for GeneralizedTime {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(
			f,
			"{:04}{:02}{:02}{:02}",
			self.year, self.month, self.day, self.hour
		)?;
		for part in [self.minute, self.second].into_iter().flatten() {
			write!(f, "{part:02}")?;
		}
		if let Some(fraction) = &self.fraction {
			write!(f, ".{fraction}")?;
		}
		write_zone(f, self.zone)
	}
}

impl std::str::FromStr for GeneralizedTime {
	type Err = Error;
	fn from_str(s: &str) -> Result<GeneralizedTime> {
		GeneralizedTime::read(s, false)
	}
}

impl TryFrom<&str> for GeneralizedTime {
	type Error = Error;
	fn try_from(s: &str) -> Result<GeneralizedTime> {
		s.parse()
	}
}

fn time_text(input: &Input, constructed: bool, der: bool) -> Result<String> {
	String::from_utf8(octets_with(input, constructed, der)?).map_err(|_| Error::InvalidUtf8(crate::InvalidUtf8 {}))
}

fn write_time<S>(output: &mut Output<S>, s: &str, valid: bool) -> Result<()> {
	if !valid {
		return Err(Error::InvalidTime(crate::InvalidTime {}));
	}
	output.write(s.as_bytes());
	Ok(())
}

pub fn utc_time_with(input: &Input, constructed: bool, der: bool) -> Result<UtcTime> {
	UtcTime::read(&time_text(input, constructed, der)?, der)
}

pub fn utc_time_size(v: &UtcTime) -> usize {
	v.to_string().len()
}

pub fn write_utc_time_with<S>(output: &mut Output<S>, v: &UtcTime, der: bool) -> Result<()> {
	let s = v.to_string();
	write_time(output, &s, is_utc_time(&s, der))
}

pub fn generalized_time_with(
	input: &Input,
	constructed: bool,
	der: bool,
) -> Result<GeneralizedTime> {
	GeneralizedTime::read(&time_text(input, constructed, der)?, der)
}

pub fn generalized_time_size(v: &GeneralizedTime) -> usize {
	v.to_string().len()
}

pub fn write_generalized_time_with<S>(
	output: &mut Output<S>,
	v: &GeneralizedTime,
	der: bool,
) -> Result<()> {
	let s = v.to_string();
	write_time(output, &s, is_generalized_time(&s, der))
}

fn allowed(kind: Kind, c: char) -> bool {
	match kind {
		Kind::Numeric => c.is_ascii_digit() || c == ' ',
		Kind::Printable => c.is_ascii_alphanumeric() || " '()+,-./:=?".contains(c),
		Kind::Ia5 => c.is_ascii(),
		Kind::Visible => (' '..='~').contains(&c),
		Kind::Bmp => u32::from(c) <= 0xffff,
		Kind::Utf8 | Kind::Universal => true,
	}
}

fn valid(s: &str, kind: Kind) -> bool {
	s.chars().all(|c| allowed(kind, c))
}

fn units(bytes: &[u8], width: usize) -> Option<String> {
	if !bytes.len().is_multiple_of(width) {
		return None;
	}
	bytes
		.chunks(width)
		.map(|c| char::from_u32(c.iter().fold(0u32, |acc, b| (acc << 8) | u32::from(*b))))
		.collect()
}

pub fn string_with(input: &Input, constructed: bool, kind: Kind, der: bool) -> Result<String> {
	let bytes = octets_with(input, constructed, der)?;
	let s = match kind {
		Kind::Bmp => units(&bytes, 2),
		Kind::Universal => units(&bytes, 4),
		_ => String::from_utf8(bytes).ok(),
	};
	s.filter(|s| valid(s, kind)).ok_or(Error::InvalidCharacter(crate::InvalidCharacter {}))
}

pub fn string_size(v: &str, kind: Kind) -> usize {
	match kind {
		Kind::Bmp => v.chars().count() * 2,
		Kind::Universal => v.chars().count() * 4,
		_ => v.len(),
	}
}

pub fn write_string<S>(output: &mut Output<S>, v: &str, kind: Kind) -> Result<()> {
	if !valid(v, kind) {
		return Err(Error::InvalidCharacter(crate::InvalidCharacter {}));
	}
	match kind {
		Kind::Bmp => v
			.chars()
			.for_each(|c| output.write(&(c as u16).to_be_bytes())),
		Kind::Universal => v
			.chars()
			.for_each(|c| output.write(&u32::from(c).to_be_bytes())),
		_ => output.write(v.as_bytes()),
	}
	Ok(())
}

pub fn write_set_of_with<S>(output: &mut Output<S>, mut parts: Vec<Vec<u8>>, der: bool) {
	if der {
		parts.sort();
	}
	parts.iter().for_each(|p| output.write(p));
}

pub fn write_set_with<S>(output: &mut Output<S>, mut parts: Vec<Vec<u8>>, der: bool) {
	if der {
		parts.sort_by_key(|p| read_identifier(&Input::new(p)).ok().map(|(t, _)| t));
	}
	parts.iter().for_each(|p| output.write(p));
}

pub fn set_order_with(last: &mut Option<Tag>, tag: Tag, der: bool) -> Result<()> {
	if der && last.is_some_and(|l| l >= tag) {
		return Err(Error::UnsortedSet(crate::UnsortedSet {}));
	}
	*last = Some(tag);
	Ok(())
}

pub fn set_of_item_with<'i>(
	input: &Input<'i>,
	prev: &mut Option<&'i [u8]>,
	der: bool,
) -> Result<&'i [u8]> {
	let item = raw_with(input, der)?;
	if der && prev.is_some_and(|p| p > item) {
		return Err(Error::UnsortedSet(crate::UnsortedSet {}));
	}
	*prev = Some(item);
	Ok(item)
}

pub fn default_encoded_with(der: bool) -> Result<()> {
	match der {
		true => Err(Error::DefaultEncoded(crate::DefaultEncoded {})),
		false => Ok(()),
	}
}

macro_rules! rules {
	($name:ident, $der:literal) => {
		pub mod $name {
			use super::{BitVec, GeneralizedTime, Kind, Tag, UtcTime};
			use crate::{Input, Output, Result};

			pub fn tlv<'i>(input: &Input<'i>, tag: Tag) -> Result<(bool, Input<'i>)> {
				super::tlv_with(input, tag, $der)
			}
			pub fn any(input: &Input) -> Result<Vec<u8>> {
				super::any_with(input, $der)
			}
			pub fn write_any<S>(output: &mut Output<S>, v: &[u8]) -> Result<()> {
				super::write_any_with(output, v, $der)
			}
			pub fn boolean(input: &Input, constructed: bool) -> Result<bool> {
				super::boolean_with(input, constructed, $der)
			}
			pub fn octets(input: &Input, constructed: bool) -> Result<Vec<u8>> {
				super::octets_with(input, constructed, $der)
			}
			pub fn bit_string(input: &Input, constructed: bool) -> Result<BitVec> {
				super::bit_string_with(input, constructed, $der)
			}
			pub fn string(input: &Input, constructed: bool, kind: Kind) -> Result<String> {
				super::string_with(input, constructed, kind, $der)
			}
			pub fn utc_time(input: &Input, constructed: bool) -> Result<UtcTime> {
				super::utc_time_with(input, constructed, $der)
			}
			pub fn write_utc_time<S>(output: &mut Output<S>, v: &UtcTime) -> Result<()> {
				super::write_utc_time_with(output, v, $der)
			}
			pub fn generalized_time(input: &Input, constructed: bool) -> Result<GeneralizedTime> {
				super::generalized_time_with(input, constructed, $der)
			}
			pub fn write_generalized_time<S>(output: &mut Output<S>, v: &GeneralizedTime) -> Result<()> {
				super::write_generalized_time_with(output, v, $der)
			}
			pub fn write_set<S>(output: &mut Output<S>, parts: Vec<Vec<u8>>) {
				super::write_set_with(output, parts, $der)
			}
			pub fn write_set_of<S>(output: &mut Output<S>, parts: Vec<Vec<u8>>) {
				super::write_set_of_with(output, parts, $der)
			}
			pub fn set_order(last: &mut Option<Tag>, tag: Tag) -> Result<()> {
				super::set_order_with(last, tag, $der)
			}
			pub fn set_of_item<'i>(
				input: &Input<'i>,
				prev: &mut Option<&'i [u8]>,
			) -> Result<&'i [u8]> {
				super::set_of_item_with(input, prev, $der)
			}
			pub fn default_encoded() -> Result<()> {
				super::default_encoded_with($der)
			}
		}
	};
}

rules!(ber, false);
rules!(der, true);

#[cfg(test)]
mod tests {
	use super::*;

	fn written(f: impl FnOnce(&mut Output)) -> Vec<u8> {
		let mut out = Output::new();
		f(&mut out);
		out.into_inner()
	}

	#[test]
	fn identifiers_use_the_high_tag_form_from_31() {
		assert_eq!(identifier(Tag::universal(16), true), [0x30]);
		assert_eq!(identifier(Tag::new(Class::Context, 3), true), [0xa3]);
		assert_eq!(
			identifier(Tag::new(Class::Application, 31), false),
			[0x5f, 0x1f]
		);
		assert_eq!(
			identifier(Tag::new(Class::Private, 201), false),
			[0xdf, 0x81, 0x49]
		);
		let input = Input::new(&[0xdf, 0x81, 0x49]);
		assert_eq!(
			read_identifier(&input).unwrap(),
			(Tag::new(Class::Private, 201), false)
		);
		assert!(read_identifier(&Input::new(&[0x1f, 0x80, 0x49])).is_err());
		assert!(read_identifier(&Input::new(&[0x1f, 0x1e])).is_err());
	}

	#[test]
	fn lengths_are_minimal_under_der_only() {
		assert_eq!(written(|o| write_header(o, &[4], 0x7f)), [4, 0x7f]);
		assert_eq!(written(|o| write_header(o, &[4], 0x80)), [4, 0x81, 0x80]);
		assert_eq!(
			written(|o| write_header(o, &[4], 0x1234)),
			[4, 0x82, 0x12, 0x34]
		);
		assert_eq!(len_size(0x80), 2);
		assert_eq!(len_size(0x1234), 3);
		let long = [0x04, 0x81, 0x01, 0xaa];
		assert_eq!(
			tlv_with(&Input::new(&long), Tag::universal(4), false)
				.unwrap()
				.1
				.rest(),
			[0xaa]
		);
		assert!(tlv_with(&Input::new(&long), Tag::universal(4), true).is_err());
		let padded = [0x04, 0x82, 0x00, 0x81, 0xaa];
		assert!(tlv_with(&Input::new(&padded), Tag::universal(4), false).is_err());
	}

	#[test]
	fn indefinite_lengths_are_ber_only_and_nest() {
		let bytes = [
			0x30, 0x80, 0x30, 0x80, 0x02, 0x01, 0x05, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0xff,
		];
		let input = Input::new(&bytes);
		let (constructed, content) = tlv_with(&input, Tag::universal(16), false).unwrap();
		assert!(constructed);
		assert_eq!(content.rest(), &bytes[2..11]);
		assert_eq!(input.rest(), [0xff]);
		assert!(tlv_with(&Input::new(&bytes), Tag::universal(16), true).is_err());
		assert!(
			tlv_with(
				&Input::new(&[0x04, 0x80, 0x00, 0x00]),
				Tag::universal(4),
				false
			)
			.is_err()
		);
	}

	#[test]
	fn integers_are_minimal_twos_complement() {
		for (v, bytes) in [
			(0i128, &[0x00][..]),
			(127, &[0x7f]),
			(128, &[0x00, 0x80]),
			(-128, &[0x80]),
			(-129, &[0xff, 0x7f]),
			(
				u64::MAX as i128,
				&[0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
			),
		] {
			assert_eq!(written(|o| write_integer(o, v)), bytes, "{v}");
			assert_eq!(integer_size(v), bytes.len(), "{v}");
			assert_eq!(integer(&Input::new(bytes), false).unwrap(), v);
		}
		assert!(integer(&Input::new(&[0x00, 0x7f]), false).is_err());
		assert!(integer(&Input::new(&[0xff, 0x80]), false).is_err());
		assert!(integer(&Input::new(&[]), false).is_err());
	}

	#[test]
	fn constructed_strings_are_ber_only() {
		let bytes = [
			0x04, 0x02, 0x61, 0x62, 0x24, 0x80, 0x04, 0x01, 0x63, 0x00, 0x00,
		];
		assert_eq!(
			octets_with(&Input::new(&bytes), true, false).unwrap(),
			b"abc"
		);
		assert!(octets_with(&Input::new(&bytes), true, true).is_err());
		let bits = [0x03, 0x02, 0x00, 0xf0, 0x03, 0x02, 0x04, 0xa0];
		let v = bit_string_with(&Input::new(&bits), true, false).unwrap();
		assert_eq!((v.bytes(), v.unused(), v.len()), (&[0xf0, 0xa0][..], 4, 12));
		let early = [0x03, 0x02, 0x04, 0xf0, 0x03, 0x02, 0x00, 0xa0];
		assert!(bit_string_with(&Input::new(&early), true, false).is_err());
	}

	#[test]
	fn unused_bits_are_zero_under_der() {
		assert!(bit_string_with(&Input::new(&[0x04, 0xf1]), false, true).is_err());
		let v = bit_string_with(&Input::new(&[0x04, 0xf1]), false, false).unwrap();
		assert_eq!(v, BitVec::new(vec![0xf0], 4).unwrap());
		assert!(bit_string_with(&Input::new(&[0x01]), false, false).is_err());
		assert_eq!(
			BitVec::from_bits(&[true, false, true]),
			BitVec::new(vec![0xa0], 5).unwrap()
		);
	}

	#[test]
	fn object_identifiers_are_dotted() {
		let rsa = [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
		let rsa_oid: Oid = "1.2.840.113549.1.1.11".parse().unwrap();
		assert_eq!(oid(&Input::new(&rsa), false).unwrap(), rsa_oid);
		assert_eq!(written(|o| write_oid(o, &rsa_oid)), rsa);
		assert_eq!(oid_size(&rsa_oid), rsa.len());
		let example = Oid::try_from("2.999.3").unwrap();
		assert_eq!(
			oid(&Input::new(&[0x88, 0x37, 0x03]), false).unwrap(),
			example
		);
		assert_eq!(example.to_string(), "2.999.3");
		assert_eq!(written(|o| write_oid(o, &example)), [0x88, 0x37, 0x03]);
		let arc = |n: u128| Oid::new(vec![1, 2, n]).unwrap();
		assert_eq!(written(|o| write_oid(o, &arc(128))), [0x2a, 0x81, 0x00]);
		assert_eq!(
			written(|o| write_oid(o, &arc(16384))),
			[0x2a, 0x81, 0x80, 0x00]
		);
		let uuid = arc(u128::MAX);
		let mut bytes = written(|o| write_oid(o, &uuid));
		assert_eq!(bytes.len(), oid_size(&uuid));
		assert_eq!(oid(&Input::new(&bytes), false).unwrap(), uuid);
		bytes[1] = 0x80;
		assert!(oid(&Input::new(&bytes), false).is_err());
		for bad in ["1", "3.1", "1.40", "1.02", "1..2", "1.2.x", ""] {
			assert!(bad.parse::<Oid>().is_err(), "{bad}");
		}
		assert!(Oid::new(vec![2, u128::MAX]).is_err());
		assert!(oid(&Input::new(&[0x2a, 0x80, 0x01]), false).is_err());
		assert!(oid(&Input::new(&[0x2a, 0x86]), false).is_err());
		let relative = relative_oid(&Input::new(&[0x08, 0x81, 0x00]), false).unwrap();
		assert_eq!(relative.to_string(), "8.128");
		assert_eq!(relative_oid_size(&relative), 3);
		assert!(RelativeOid::new(vec![]).is_err());
	}

	#[test]
	fn strings_keep_to_their_alphabets() {
		let ok = |s: &str, kind| write_string(&mut Output::new(), s, kind).is_ok();
		assert!(ok("Example Co. (1)", Kind::Printable));
		assert!(!ok("a@b", Kind::Printable));
		assert!(ok("a@b", Kind::Ia5));
		assert!(!ok("12a", Kind::Numeric));
		assert_eq!(
			written(|o| write_string(o, "hé", Kind::Bmp).unwrap()),
			[0, 0x68, 0, 0xe9]
		);
		assert_eq!(
			string_with(&Input::new(&[0, 0x68, 0, 0xe9]), false, Kind::Bmp, true).unwrap(),
			"hé"
		);
		assert_eq!(string_size("hé", Kind::Universal), 8);
		assert!(string_with(&Input::new(&[0xd8, 0x00]), false, Kind::Bmp, true).is_err());
	}

	#[test]
	fn times_are_canonical_under_der() {
		assert!(is_utc_time("250102030405Z", true));
		assert!(!is_utc_time("2501020304Z", true));
		assert!(is_utc_time("2501020304Z", false));
		assert!(is_utc_time("250102030405+0130", false));
		assert!(!is_utc_time("250102030405+0130", true));
		assert!(!is_utc_time("251302030405Z", false));
		assert!(is_generalized_time("20250102030405Z", true));
		assert!(is_generalized_time("20250102030405.25Z", true));
		assert!(!is_generalized_time("20250102030405.250Z", true));
		assert!(!is_generalized_time("20250102030405,25Z", true));
		assert!(is_generalized_time("20250102030405,250Z", false));
		assert!(is_generalized_time("2025010203", false));
		assert!(is_generalized_time("2025010203-05", false));
		assert!(!is_generalized_time("20250102030405", true));
	}

	#[test]
	fn times_keep_their_parts() {
		let t: UtcTime = "361202063248Z".parse().unwrap();
		assert_eq!(
			(
				t.year(),
				t.month(),
				t.day(),
				t.hour(),
				t.minute(),
				t.second()
			),
			(36, 12, 2, 6, 32, Some(48))
		);
		assert_eq!(t.zone(), Zone::Utc);
		assert_eq!(t, UtcTime::new(36, 12, 2, 6, 32, 48).unwrap());
		let t: UtcTime = "2501020304-0130".parse().unwrap();
		assert_eq!((t.second(), t.zone()), (None, Zone::Offset(-90)));
		assert_eq!(t.to_string(), "2501020304-0130");
		assert!(UtcTime::new(25, 13, 2, 3, 4, 5).is_err());
		assert!(UtcTime::new(100, 1, 2, 3, 4, 5).is_err());

		let t: GeneralizedTime = "2025010203,250-05".parse().unwrap();
		assert_eq!(
			(t.year(), t.hour(), t.minute(), t.second(), t.fraction()),
			(2025, 3, None, None, Some("250"))
		);
		assert_eq!(t.zone(), Zone::Offset(-300));
		assert_eq!(t.to_string(), "2025010203.250-0500");
		assert_eq!(
			"20250102030405.5Z"
				.parse::<GeneralizedTime>()
				.unwrap()
				.zone(),
			Zone::Utc
		);
		assert_eq!(
			"202501020304".parse::<GeneralizedTime>().unwrap().zone(),
			Zone::Local
		);
		assert_eq!(
			GeneralizedTime::new(2025, 1, 2, 3, 4, 5)
				.unwrap()
				.to_string(),
			"20250102030405Z"
		);
		assert!(GeneralizedTime::new(10000, 1, 2, 3, 4, 5).is_err());
		assert!("2025010203".parse::<UtcTime>().is_err());
	}

	#[test]
	fn times_read_and_write_under_rules() {
		let ber = |s: &str| GeneralizedTime::read(s, false).unwrap();
		let short = ber("20250102030405.250Z");
		assert!(write_generalized_time_with(&mut Output::new(), &short, true).is_err());
		assert_eq!(
			written(|o| write_generalized_time_with(o, &short, false).unwrap()),
			b"20250102030405.250Z"
		);
		assert_eq!(generalized_time_size(&short), 19);
		let read = |b: &[u8], der| utc_time_with(&Input::new(b), false, der);
		assert!(read(b"2501020304Z", true).is_err());
		let t = read(b"2501020304Z", false).unwrap();
		assert_eq!(
			written(|o| write_utc_time_with(o, &t, false).unwrap()),
			b"2501020304Z"
		);
		assert!(write_utc_time_with(&mut Output::new(), &t, true).is_err());
		assert_eq!(utc_time_size(&t), 11);
	}

	#[test]
	fn der_orders_sets_and_set_ofs() {
		let parts = vec![vec![0x81, 0x00], vec![0x02, 0x01, 0x05], vec![0x80, 0x00]];
		assert_eq!(
			written(|o| write_set_with(o, parts.clone(), true)),
			[0x02, 0x01, 0x05, 0x80, 0x00, 0x81, 0x00]
		);
		assert_eq!(
			written(|o| write_set_with(o, parts, false)),
			[0x81, 0x00, 0x02, 0x01, 0x05, 0x80, 0x00]
		);
		let parts = vec![vec![0x04, 0x01, 0x02], vec![0x04, 0x01, 0x01]];
		assert_eq!(
			written(|o| write_set_of_with(o, parts, true)),
			[0x04, 0x01, 0x01, 0x04, 0x01, 0x02]
		);
		let mut last = None;
		set_order_with(&mut last, Tag::universal(2), true).unwrap();
		assert!(set_order_with(&mut last, Tag::universal(2), true).is_err());
		let bytes = [0x04, 0x01, 0x02, 0x04, 0x01, 0x01];
		let input = Input::new(&bytes);
		let mut prev = None;
		set_of_item_with(&input, &mut prev, true).unwrap();
		assert!(set_of_item_with(&input, &mut prev, true).is_err());
	}

	#[test]
	fn any_keeps_one_whole_element() {
		let bytes = [0x30, 0x03, 0x02, 0x01, 0x05, 0xff];
		let input = Input::new(&bytes);
		assert_eq!(any_with(&input, true).unwrap(), &bytes[..5]);
		assert!(write_any_with(&mut Output::new(), &bytes, true).is_err());
		assert!(write_any_with(&mut Output::new(), &[0x30, 0x03, 0x02, 0x81, 0x01], true).is_err());
		assert!(write_any_with(&mut Output::new(), &bytes[..5], true).is_ok());
	}
}
