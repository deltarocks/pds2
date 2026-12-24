use std::mem::MaybeUninit;
use std::ops::Range;

use crate::{Backing, Error, FixedScalar, Input, Output, Result};

pub const VARINT: u8 = 0;
pub const I64: u8 = 1;
pub const LEN: u8 = 2;
pub const I32: u8 = 5;

#[inline]
pub fn read_varint<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<u64> {
	input.varint()
}

const VARINT_MOST: usize = 10;

#[inline(always)]
pub fn write_varint<S>(output: &mut Output<S>, v: u64) {
	let place = output.out.spare_capacity_mut();
	if place.len() < VARINT_MOST {
		return write_varint_tight(output, v);
	}
	let written = put_varint(&mut place[..VARINT_MOST], v);
	let len = output.out.len() + written;
	// SAFETY: that many bytes after the old end were just written.
	unsafe { output.out.set_len(len) };
}

/// Writes a varint where there may be no room for the longest one, so that a buffer which has
/// exactly the room needed is left as it is.
#[cold]
fn write_varint_tight<S>(output: &mut Output<S>, v: u64) {
	let mut bytes = [MaybeUninit::uninit(); VARINT_MOST];
	let written = put_varint(&mut bytes, v);
	output.reserve(written);
	output.out.extend(bytes[..written].iter().map(|b| {
		// SAFETY: `put_varint` wrote as many bytes as it returned.
		unsafe { b.assume_init() }
	}));
}

/// Writes a varint to the start of `place`, which has room for any.
#[inline(always)]
fn put_varint(place: &mut [MaybeUninit<u8>], mut v: u64) -> usize {
	let mut at = 0;
	while v >= 0x80 {
		place[at].write(v as u8 | 0x80);
		v >>= 7;
		at += 1;
	}
	place[at].write(v as u8);
	at + 1
}

/// Makes room for a repeated field, `key` being the size of its key and `size` that of an item.
pub fn reserve_all<T, S>(output: &mut Output<S>, key: usize, items: &[T], size: impl Fn(&T) -> usize) {
	output.reserve(items.iter().map(|item| key + len_size(size(item))).sum());
}

pub fn varint_size(v: u64) -> usize {
	(64 - (v | 1).leading_zeros() as usize).div_ceil(7)
}

#[inline(always)]
pub fn read_key<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<(u32, u8)> {
	let key = read_varint(input)?;
	match u32::try_from(key) {
		Ok(key) if key >> 3 != 0 => Ok((key >> 3, (key & 7) as u8)),
		_ => Err(Error::InvalidFieldNumber(crate::InvalidFieldNumber {})),
	}
}

/// Reads the key of the next field, unless nothing is left. One of `likely` is tried first.
#[inline(always)]
pub fn next_key<'i, B: Backing<'i>, const N: usize>(
	input: &Input<'i, B>,
	likely: [(u32, u8); N],
) -> Result<Option<(u32, u8)>> {
	if N > 0
		&& let Ok(byte) = input.peek()
	{
		for (number, wire) in likely {
			if u32::from(byte) == number << 3 | u32::from(wire) && byte < 0x80 {
				input.skip();
				return Ok(Some((number, wire)));
			}
		}
	}
	any_key(input)
}
fn any_key<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<Option<(u32, u8)>> {
	match input.remaining() {
		0 => Ok(None),
		_ => read_key(input).map(Some),
	}
}
/// Adds a message to a list, for its fields to be read into.
#[inline]
pub fn push_default<T: Default>(list: &mut Vec<T>) -> &mut T {
	list.push(T::default());
	list.last_mut().expect("it was just added")
}
pub fn write_key<S>(output: &mut Output<S>, number: u32, wire: u8) {
	write_varint(output, (u64::from(number) << 3) | u64::from(wire))
}

pub fn key_size(number: u32) -> usize {
	varint_size(u64::from(number) << 3)
}

pub fn expect(wire: u8, expected: u8) -> Result<()> {
	if wire == expected {
		Ok(())
	} else {
		Err(Error::WireTypeMismatch(crate::WireTypeMismatch {}))
	}
}

#[inline(always)]
pub fn len<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<Input<'i, B>> {
	let n = usize::try_from(read_varint(input)?).map_err(|_| Error::InvalidLength(crate::InvalidLength {}))?;
	input.take(n)
}

/// Which required fields a message which was read must have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Check {
	All,
	/// Its own fields may be set already, those of messages new in it may not.
	Nested,
	None,
}

impl Check {
	pub fn within(self, merged: bool) -> Self {
		match (self, merged) {
			(Check::None, _) => Check::None,
			(_, true) => Check::Nested,
			(_, false) => Check::All,
		}
	}
}

pub fn packed<'i, T: FixedScalar, B: Backing<'i>>(input: &Input<'i, B>, out: &mut Vec<T>) -> Result<()> {
	let items = input.read_le_vec(input.remaining().div_ceil(size_of::<T>()))?;
	match out.is_empty() {
		true => *out = items,
		false => out.extend_from_slice(&items),
	}
	Ok(())
}

const TOP_BITS: u64 = u64::from_le_bytes([0x80; 8]);

/// The low seven bits of every byte next to each other.
fn join_sevens(x: u64) -> u64 {
	let x = (x & 0x007f_007f_007f_007f) | ((x & 0x7f00_7f00_7f00_7f00) >> 1);
	let x = (x & 0x0000_3fff_0000_3fff) | ((x & 0x3fff_0000_3fff_0000) >> 2);
	(x & 0x0fff_ffff) | ((x & 0x0fff_ffff_0000_0000) >> 4)
}

fn count_varints(data: &[u8]) -> usize {
	let ends = |part: &[u8]| part.iter().map(|b| u8::from(*b < 0x80)).sum::<u8>();
	data.chunks(255).map(|part| usize::from(ends(part))).sum()
}

/// Reads varints up to the end of an input.
pub fn unpack_varints<'i, T, B: Backing<'i>>(
	input: &Input<'i, B>,
	out: &mut Vec<T>,
	from: impl Fn(u64) -> T,
) -> Result<()> {
	let start = input.offset();
	let rest = input.rest();
	let data = &rest[..];
	if data.last().is_some_and(|b| *b >= 0x80) {
		input.rewind(start);
		loop {
			input.varint()?;
		}
	}
	let count = count_varints(data);
	out.reserve_exact(count);
	if count == data.len() {
		out.extend(data.iter().map(|b| from(u64::from(*b))));
		return Ok(());
	}
	let place = out.spare_capacity_mut().as_mut_ptr().cast::<T>();
	// SAFETY: the last byte of `data` ends a varint, and there is room for all `count` of them.
	let written = unsafe {
		match data.len() < 4 * count {
			true => unpack_short(data, place, from)?,
			false => unpack_long(data, place, from)?,
		}
	};
	debug_assert_eq!(written, count);
	// SAFETY: each varint has one byte below 0x80, so as many values were written as were counted.
	unsafe { out.set_len(out.len() + count) };
	Ok(())
}

/// Reads a varint, moving `from` after it.
///
/// # Safety
/// `from` points into bytes the last of which ends a varint.
#[inline(always)]
unsafe fn varint_at(from: &mut *const u8) -> Result<u64> {
	let start = *from;
	let mut out = 0u64;
	macro_rules! step {
		($($i:literal)*) => {$(
			// SAFETY: no byte before this one ended the varint, so there is one more.
			let b = unsafe { *start.add($i) };
			out = out.wrapping_add(u64::from(b) << (7 * $i));
			if b < 0x80 {
				// SAFETY: at most the end of the bytes.
				*from = unsafe { start.add($i + 1) };
				return Ok(out);
			}
			out = out.wrapping_sub(0x80 << (7 * $i));
		)*};
	}
	step!(0 1 2 3 4 5 6 7 8 9);
	Err(Error::VarintTooLong(crate::VarintTooLong {}))
}

/// Reads varints one by one, which is best when their lengths are alike.
///
/// # Safety
/// The last byte of `data` ends a varint, and `out` has room for all of them.
unsafe fn unpack_long<T>(data: &[u8], out: *mut T, from: impl Fn(u64) -> T) -> Result<usize> {
	let Range { start: mut at, end } = data.as_ptr_range();
	let mut written = 0;
	while at < end {
		// SAFETY: `at` is inside of `data`, and this is one of the varints there is room for.
		unsafe { out.add(written).write(from(varint_at(&mut at)?)) };
		written += 1;
	}
	Ok(written)
}

/// Reads varints eight bytes at once, whatever their lengths are.
///
/// # Safety
/// The last byte of `data` ends a varint, and `out` has room for all of them.
unsafe fn unpack_short<T>(data: &[u8], out: *mut T, from: impl Fn(u64) -> T) -> Result<usize> {
	const PAIRS: u64 = u64::from_le_bytes([0, 0x80, 0, 0x80, 0, 0x80, 0, 0x80]);
	const TRIPLES: u64 = u64::from_le_bytes([0, 0, 0x80, 0, 0, 0x80, 0, 0]);
	let one = |at: &mut usize| {
		let mut next = data[*at..].as_ptr();
		// SAFETY: `next` is inside of `data`, as `at` is.
		let value = unsafe { varint_at(&mut next) }?;
		*at = next as usize - data.as_ptr() as usize;
		Ok::<_, Error>(value)
	};
	let mut at = 0;
	let mut written = 0;
	let mut put = |value: u64| {
		// SAFETY: called once for every varint, all of which there is room for.
		unsafe { out.add(written).write(from(value)) };
		written += 1;
	};
	while let Some(chunk) = data.get(at..).and_then(|rest| rest.first_chunk::<8>()) {
		let bytes = u64::from_le_bytes(*chunk);
		let mut ends = !bytes & TOP_BITS;
		if ends == PAIRS {
			let pairs = (bytes & 0x007f_007f_007f_007f) | ((bytes & 0x7f00_7f00_7f00_7f00) >> 1);
			for i in 0..4 {
				put((pairs >> (16 * i)) & 0xffff);
			}
			at += 8;
			continue;
		}
		if ends == TOP_BITS {
			for b in chunk {
				put(u64::from(*b));
			}
			at += 8;
			continue;
		}
		if ends == 0 {
			put(one(&mut at)?);
			continue;
		}
		if ends & (u64::MAX >> 16) == TRIPLES {
			put(join_sevens(bytes & 0xff_ffff));
			put(join_sevens((bytes >> 24) & 0xff_ffff));
			at += 6;
			continue;
		}
		let mut bit = 0;
		while ends != 0 {
			let end = ends.trailing_zeros() + 1;
			put(join_sevens((bytes >> bit) & (u64::MAX >> (64 - (end - bit)))));
			bit = end;
			ends &= ends - 1;
		}
		at += bit as usize / 8;
	}
	while at < data.len() {
		put(one(&mut at)?);
	}
	Ok(written)
}

/// Writes varints after how many bytes they take.
pub fn pack_varints<T, S>(output: &mut Output<S>, items: &[T], to: impl Fn(&T) -> u64) {
	let size = items.iter().map(|item| varint_size(to(item))).sum();
	write_len(output, size);
	output.reserve(size);
	for item in items {
		write_varint(output, to(item));
	}
}

/// Sizes of the messages nested in one, in the order in which they are written.
#[derive(Debug, Default)]
pub struct Sizes {
	list: Vec<usize>,
	at: usize,
	unrecorded: bool,
}

impl Sizes {
	pub fn unrecorded() -> Self {
		Self {
			unrecorded: true,
			..Self::default()
		}
	}
	#[inline]
	pub fn nested(&mut self, measure: impl FnOnce(&mut Self) -> usize) -> usize {
		if self.unrecorded {
			return measure(self);
		}
		let at = self.list.len();
		self.list.push(0);
		let size = measure(self);
		self.list[at] = size;
		size
	}
	#[inline]
	pub fn take(&mut self) -> usize {
		let size = self.list[self.at];
		self.at += 1;
		size
	}
}

pub fn write_len<S>(output: &mut Output<S>, n: usize) {
	write_varint(output, n as u64)
}

pub fn len_size(n: usize) -> usize {
	varint_size(n as u64) + n
}

pub fn skip<'i, B: Backing<'i>>(input: &Input<'i, B>, wire: u8) -> Result<()> {
	match wire {
		VARINT => {
			read_varint(input)?;
		}
		I64 => {
			input.take(8)?;
		}
		LEN => {
			len(input)?;
		}
		I32 => {
			input.take(4)?;
		}
		_ => return Err(Error::InvalidWireType(crate::InvalidWireType {})),
	}
	Ok(())
}

pub mod natives {
	use super::*;

	macro_rules! varint_native {
		($name:ident, $ty:ty, $decode:expr, $encode:expr) => {
			pub mod $name {
				use super::*;
				pub type Ty = $ty;
				pub fn deserialize<'i, B: Backing<'i>>(input: &mut Input<'i, B>) -> Result<Ty> {
					Ok(from_varint(read_varint(input)?))
				}
				#[inline]
				pub fn from_varint(v: u64) -> Ty {
					let decode: fn(u64) -> Ty = $decode;
					decode(v)
				}
				#[inline]
				pub fn to_varint(v: &Ty) -> u64 {
					let encode: fn(Ty) -> u64 = $encode;
					encode(*v)
				}
				pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
					write_varint(output, to_varint(_0));
					Ok(())
				}
				pub fn size_of(_0: &Ty) -> usize {
					varint_size(to_varint(_0))
				}
			}
		};
	}

	varint_native!(pds_int32, i32, |v| v as i32, |v| v as i64 as u64);
	varint_native!(pds_int64, i64, |v| v as i64, |v| v as u64);
	varint_native!(pds_uint32, u32, |v| v as u32, u64::from);
	varint_native!(pds_uint64, u64, |v| v, |v| v);
	varint_native!(
		pds_sint32,
		i32,
		|v| ((v >> 1) as u32 as i32) ^ -((v & 1) as i32),
		|v| ((v << 1) ^ (v >> 31)) as u32 as u64
	);
	varint_native!(
		pds_sint64,
		i64,
		|v| ((v >> 1) as i64) ^ -((v & 1) as i64),
		|v| ((v << 1) ^ (v >> 63)) as u64
	);
	varint_native!(pds_bool, bool, |v| v != 0, |v| v as u64);

	macro_rules! fixed_native {
		($name:ident, $ty:ty) => {
			pub mod $name {
				use super::*;
				pub type Ty = $ty;
				pub fn deserialize<'i, B: Backing<'i>>(input: &mut Input<'i, B>) -> Result<Ty> {
					Ok(<$ty>::from_le_bytes(input.exact()?))
				}
				pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
					output.write(&_0.to_le_bytes());
					Ok(())
				}
				pub fn size_of(_0: &Ty) -> usize {
					std::mem::size_of::<$ty>()
				}
			}
		};
	}

	fixed_native!(pds_fixed32, u32);
	fixed_native!(pds_fixed64, u64);
	fixed_native!(pds_sfixed32, i32);
	fixed_native!(pds_sfixed64, i64);
	fixed_native!(pds_float, f32);
	fixed_native!(pds_double, f64);

	fn rest<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<Vec<u8>> {
		Ok(input.rest().to_vec())
	}

	pub mod pds_string {
		use super::*;
		pub type Ty = String;
		pub fn deserialize<'i, B: Backing<'i>>(input: &mut Input<'i, B>) -> Result<Ty> {
			String::from_utf8(rest(input)?).map_err(|_| Error::InvalidUtf8(crate::InvalidUtf8 {}))
		}
		pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
			output.write(_0.as_bytes());
			Ok(())
		}
		pub fn size_of(_0: &Ty) -> usize {
			_0.len()
		}
	}

	pub mod pds_bytes {
		use super::*;
		pub type Ty = Vec<u8>;
		pub fn deserialize<'i, B: Backing<'i>>(input: &mut Input<'i, B>) -> Result<Ty> {
			rest(input)
		}
		pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
			output.write(_0);
			Ok(())
		}
		pub fn size_of(_0: &Ty) -> usize {
			_0.len()
		}
	}

	pub mod view {
		pub mod pds_string {
			use crate::{Error, Input, Output, Result};
			pub type Ty<'i> = &'i str;
			pub fn deserialize<'i>(input: &mut Input<'i>) -> Result<Ty<'i>> {
				std::str::from_utf8(input.rest()).map_err(|_| Error::InvalidUtf8(crate::InvalidUtf8 {}))
			}
			pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
				output.write(_0.as_bytes());
				Ok(())
			}
			pub fn size_of(_0: &Ty) -> usize {
				_0.len()
			}
			pub fn view(_0: &String) -> Ty<'_> {
				_0
			}
		}

		pub mod pds_bytes {
			use crate::{Input, Output, Result};
			pub type Ty<'i> = &'i [u8];
			pub fn deserialize<'i>(input: &mut Input<'i>) -> Result<Ty<'i>> {
				Ok(input.rest())
			}
			pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
				output.write(_0);
				Ok(())
			}
			pub fn size_of(_0: &Ty) -> usize {
				_0.len()
			}
			pub fn view(_0: &Vec<u8>) -> Ty<'_> {
				_0
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn buffers_of_the_right_size_are_not_grown() {
		for v in [0, 127, 128, 300, 1 << 35, u64::MAX] {
			let mut roomy = Output::new();
			roomy.reserve(64);
			write_varint(&mut roomy, v);
			let mut tight = Output::from_vec(Vec::with_capacity(varint_size(v)));
			let room = tight.out.capacity();
			write_varint(&mut tight, v);
			assert_eq!(tight.out, roomy.out);
			assert_eq!(tight.out.capacity(), room);
			assert_eq!(Input::new(&tight.out).varint().unwrap(), v);
		}
	}

	#[test]
	fn unpacked_varints_are_those_read_one_by_one() {
		let mut seed = 0x2545_f491_4f6c_dd1d_u64;
		let mut next = |below: u64| {
			seed ^= seed << 13;
			seed ^= seed >> 7;
			seed ^= seed << 17;
			(seed >> 11) % below
		};
		for round in 0..if cfg!(miri) { 600 } else { 30_000 } {
			let mut data = Vec::new();
			match round % 3 {
				0 => data.extend((0..next(40)).map(|_| next(256) as u8)),
				1 => data.extend((0..next(40)).map(|_| next(256) as u8 & next(256) as u8)),
				_ => {
					let mut output = Output::new();
					for _ in 0..next(30) {
						let bits = next(64);
						write_varint(&mut output, next(u64::MAX) >> bits);
					}
					data = output.into_inner();
				}
			}
			let slow = Input::new(&data);
			let mut want = vec![7];
			let end = loop {
				if slow.remaining() == 0 {
					break Ok(());
				}
				match slow.varint() {
					Ok(v) => want.push(v),
					Err(e) => break Err(e),
				}
			};
			let mut got = vec![7];
			let read = unpack_varints(&Input::new(&data), &mut got, |v| v);
			assert_eq!(format!("{read:?}"), format!("{end:?}"), "{data:x?}");
			if read.is_ok() {
				assert_eq!(got, want, "{data:x?}");
				let (mut packed, mut each) = (Output::new(), Output::new());
				pack_varints(&mut packed, &got, |v| *v);
				write_len(&mut each, got.iter().map(|v| varint_size(*v)).sum());
				got.iter().for_each(|v| write_varint(&mut each, *v));
				assert_eq!(packed.into_inner(), each.into_inner());
			}
		}
	}
}
