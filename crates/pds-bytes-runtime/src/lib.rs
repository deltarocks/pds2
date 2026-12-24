//! pds runtime: byte-level input/output the generated code is built against.

use std::cell::Cell;
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, MaybeUninit, align_of, size_of};
use std::ops::Deref;
use std::ptr::{self, copy_nonoverlapping};
use std::{result, slice};

pub mod asn1;
pub mod bitstring;
pub mod convert;
pub mod natives;
pub mod protobuf;
pub mod stack;

pub use bitstring::{BitSlice, BitVec, NibbleVec};

pub trait Backing<'i>: Sized {
	type Slice: Deref<Target = [u8]>;
	fn bytes(&self) -> &[u8];
	fn slice(&self, start: usize, end: usize) -> Self::Slice;
	fn of(&self, slice: Self::Slice) -> Self;
}

impl<'i> Backing<'i> for &'i [u8] {
	type Slice = &'i [u8];
	fn bytes(&self) -> &[u8] {
		self
	}
	fn slice(&self, start: usize, end: usize) -> &'i [u8] {
		let data: &'i [u8] = self;
		&data[start..end]
	}
	fn of(&self, slice: &'i [u8]) -> Self {
		slice
	}
}

#[cfg(feature = "bytes")]
impl Backing<'static> for bytes::Bytes {
	type Slice = bytes::Bytes;
	fn bytes(&self) -> &[u8] {
		self
	}
	fn slice(&self, start: usize, end: usize) -> bytes::Bytes {
		bytes::Bytes::slice(self, start..end)
	}
	fn of(&self, slice: bytes::Bytes) -> Self {
		slice
	}
}

#[cfg(feature = "bytes")]
pub type BytesInput = Input<'static, bytes::Bytes>;

#[cfg(feature = "bytes")]
impl BytesInput {
	pub fn copy_from_slice(data: &[u8]) -> Self {
		Self::over(bytes::Bytes::copy_from_slice(data))
	}
}

pub struct Input<'i, B: Backing<'i> = &'i [u8]> {
	data: B,
	offset: Cell<usize>,
	mask: Cell<Option<(usize, u8)>>,
	needed: Cell<usize>,
	reserved: usize,
	backed: PhantomData<&'i [u8]>,
}
impl<'i> Input<'i> {
	pub fn new(data: &'i [u8]) -> Self {
		Self::over(data)
	}
}
impl<'i, B: Backing<'i, Slice = &'i [u8]>> Input<'i, B> {
	pub fn plain<T>(&self, read: impl FnOnce(&mut Input<'i>) -> T) -> T {
		let mut input = Input {
			data: self.data.slice(0, self.data.bytes().len()),
			offset: self.offset.clone(),
			mask: self.mask.clone(),
			needed: self.needed.clone(),
			reserved: self.reserved,
			backed: PhantomData,
		};
		let out = read(&mut input);
		self.offset.set(input.offset.get());
		self.mask.set(input.mask.get());
		self.needed.set(input.needed.get());
		out
	}
	pub fn i8_slice(&self, n: usize) -> Result<&'i [i8]> {
		let b = self.u8_slice(n)?;
		// SAFETY: `i8` has the same size, alignment, and validity invariants as `u8`.
		Ok(unsafe { slice::from_raw_parts(b.as_ptr().cast(), b.len()) })
	}
	pub fn u8_array<const N: usize>(&self) -> Result<&'i [u8; N]> {
		Ok(self
			.u8_slice(N)?
			.try_into()
			.expect("u8_slice returns N bytes"))
	}
	pub fn i8_array<const N: usize>(&self) -> Result<&'i [i8; N]> {
		Ok(self
			.i8_slice(N)?
			.try_into()
			.expect("i8_slice returns N bytes"))
	}
}

pub fn plain<'i, B: Backing<'i, Slice = &'i [u8]>, T>(
	read: impl FnOnce(&mut Input<'i>) -> T,
) -> impl FnOnce(&mut Input<'i, B>) -> T {
	|input| input.plain(read)
}

pub fn plain_with<'i, B: Backing<'i, Slice = &'i [u8]>, A, T>(
	read: impl FnOnce(&mut Input<'i>, A) -> T,
) -> impl FnOnce(&mut Input<'i, B>, A) -> T {
	|input, args| input.plain(|input| read(input, args))
}

pub fn plain_output<T, S, R>(
	write: impl FnOnce(&T, &mut Output) -> R,
) -> impl FnOnce(&T, &mut Output<S>) -> R {
	|value, output| output.plain(|output| write(value, output))
}

pub struct Offset(usize);

impl<'i, B: Backing<'i>> Input<'i, B> {
	#[inline(always)]
	pub fn over(data: B) -> Self {
		Self {
			data,
			offset: Cell::new(0),
			mask: Cell::new(None),
			needed: Cell::new(0),
			reserved: 0,
			backed: PhantomData,
		}
	}
	pub fn backing(&self) -> &B {
		&self.data
	}
	pub fn offset(&self) -> usize {
		self.offset.get()
	}
	pub fn remaining(&self) -> usize {
		self.data.bytes().len().saturating_sub(self.offset())
	}
	pub fn needed(&self) -> usize {
		self.needed.get()
	}
	pub fn short(&self, n: usize) -> Error {
		self.needed.set(self.offset().saturating_add(n));
		Error::NotEnoughData(crate::NotEnoughData {})
	}
	pub fn expect(&self, n: usize) -> Result<()> {
		let n = n.saturating_add(self.reserved);
		if n > self.remaining() {
			return Err(self.short(n));
		}
		Ok(())
	}
	/// Reads `count` items which take at least `least` bytes each. While one of
	/// them is read, the least bytes of the items after it are reserved: a list
	/// inside of it can't allocate for them once more.
	pub fn list<T, E: From<Error>>(
		&mut self,
		count: usize,
		least: usize,
		mut item: impl FnMut(&mut Self) -> result::Result<T, E>,
	) -> result::Result<Vec<T>, E> {
		self.expect(count.saturating_mul(least))?;
		let outer = self.reserved;
		let mut out = Vec::with_capacity(count.min(self.remaining()));
		for left in (0..count).rev() {
			self.reserved = outer + left * least;
			match item(self) {
				Ok(value) => out.push(value),
				Err(e) => {
					self.reserved = outer;
					return Err(e);
				}
			}
		}
		Ok(out)
	}
	/// Reads `count` items of N bytes each.
	pub fn fixed_list<const N: usize, T, E: From<Error>>(
		&mut self,
		count: usize,
		item: impl Fn(&mut FixedInput) -> result::Result<T, E>,
	) -> result::Result<Vec<T>, E> {
		let size = count.saturating_mul(N);
		self.expect(size)?;
		let start = self.offset();
		if self.masked(start).is_some() {
			return self.list(count, N, |input| item(&mut input.fixed::<N>()?));
		}
		self.offset.set(start + size);
		let (items, _) = self.data.bytes()[start..start + size].as_chunks::<N>();
		let mut out: Vec<T> = Vec::with_capacity(count);
		for (i, data) in items.iter().enumerate() {
			match item(&mut FixedInput { data, mask: 0xff }) {
				// SAFETY: there is room for `count` items, of which this is one, and those before
				// it were written.
				Ok(value) => unsafe {
					out.as_mut_ptr().add(i).write(value);
					out.set_len(i + 1);
				},
				Err(e) => return Err(e),
			}
		}
		Ok(out)
	}
	fn masked(&self, start: usize) -> Option<u8> {
		self.mask.get().filter(|(at, _)| *at == start).map(|(_, and)| and)
	}
	pub fn mask_next(&self, and: u8) {
		self.mask.set(Some((self.offset(), and)));
	}
	pub fn peek(&self) -> Result<u8> {
		let offset = self.offset();
		let bytes = self.data.bytes();
		if offset + self.reserved >= bytes.len() {
			return Err(self.short(1 + self.reserved));
		}
		let byte = bytes[offset];
		Ok(match self.mask.get() {
			Some((at, and)) if at == offset => byte & and,
			_ => byte,
		})
	}
	#[inline]
	pub fn varint(&self) -> Result<u64> {
		let start = self.offset();
		let data = self.data.bytes();
		let end = data.len().saturating_sub(self.reserved);
		if self.mask.get().is_none_or(|(at, _)| at < start)
			&& let Some(bytes) = data.get(start..end)
		{
			let mut out = 0u64;
			for (i, b) in bytes.iter().take(10).enumerate() {
				out |= u64::from(b & 0x7f) << (7 * i);
				if b & 0x80 == 0 {
					self.offset.set(start + i + 1);
					return Ok(out);
				}
			}
		}
		self.varint_slow()
	}
	#[cold]
	fn varint_slow(&self) -> Result<u64> {
		let mut out = 0u64;
		for i in 0..10 {
			let b = self.read()?;
			out |= u64::from(b & 0x7f) << (7 * i);
			if b & 0x80 == 0 {
				return Ok(out);
			}
		}
		Err(Error::VarintTooLong(VarintTooLong {}))
	}
	pub fn read(&self) -> Result<u8> {
		let value = self.peek()?;
		self.skip();
		Ok(value)
	}
	pub fn skip(&self) {
		self.offset.set(self.offset.get() + 1)
	}
	pub fn rewind(&self, offset: usize) {
		self.offset.set(offset)
	}
	pub fn exact<const N: usize>(&self) -> Result<[u8; N]> {
		let start = self.offset();
		let mut out: [u8; N] = self.u8_slice(N)?[..]
			.try_into()
			.expect("u8_slice returns N bytes");
		if let Some((at, and)) = self.mask.get()
			&& let Some(b) = at.checked_sub(start).and_then(|i| out.get_mut(i))
		{
			*b &= and;
		}
		Ok(out)
	}
	#[inline]
	pub fn fixed<const N: usize>(&self) -> Result<FixedInput<'_>> {
		self.expect(N)?;
		let start = self.offset();
		self.offset.set(start + N);
		Ok(FixedInput {
			data: &self.data.bytes()[start..start + N],
			mask: self.masked(start).unwrap_or(0xff),
		})
	}
	#[inline(always)]
	pub fn take(&self, n: usize) -> Result<Input<'i, B>> {
		Ok(Input::over(self.data.of(self.u8_slice(n)?)))
	}
	#[inline(always)]
	pub fn u8_slice(&self, n: usize) -> Result<B::Slice> {
		self.expect(n)?;
		let start = self.offset();
		self.offset.set(start + n);
		Ok(self.data.slice(start, start + n))
	}
	pub fn rest(&self) -> B::Slice {
		let end = self.data.bytes().len();
		let start = self.offset().min(end);
		self.offset.set(end);
		self.data.slice(start, end)
	}
	#[inline]
	unsafe fn copy_and_swap<T: FixedScalar, const SWAP: bool>(
		&self,
		src: &[u8],
		start: usize,
		dst: *mut T,
		count: usize,
	) {
		if src.is_empty() {
			return;
		}
		// SAFETY: caller guarantees `dst` is valid for writes of `count` elements
		// of `T`, non-overlapping with `src`, and `src.len() == count * size_of::<T>()`.
		// `T` is a `FixedScalar` (POD with matching `T::Bits` layout).
		unsafe {
			let dst_bytes = dst.cast::<u8>();
			copy_nonoverlapping(src.as_ptr(), dst_bytes, src.len());
			if let Some((at, and)) = self.mask.get()
				&& let Some(i) = at.checked_sub(start)
				&& i < src.len()
			{
				*dst_bytes.add(i) &= and;
			}
			if T::SWAPS && SWAP {
				const {
					assert!(size_of::<T>() == size_of::<T::Bits>());
					assert!(align_of::<T>() == align_of::<T::Bits>());
				}
				let bits = slice::from_raw_parts_mut(dst.cast::<T::Bits>(), count);
				for elem in bits {
					*elem = T::swap_bits(*elem);
				}
			}
		}
	}
	fn read_vec_raw<T: FixedScalar, const SWAP: bool>(&self, count: usize) -> Result<Vec<T>> {
		let byte_len = count.saturating_mul(size_of::<T>());
		let start = self.offset();
		let src = self.u8_slice(byte_len)?;
		let mut out = Vec::<T>::with_capacity(count);
		// SAFETY: `out` has capacity `count` (fresh non-overlapping buffer) and
		// `src.len() == count * size_of::<T>()`. `copy_and_swap` initializes all
		// `count` elements before `set_len(count)`.
		unsafe {
			self.copy_and_swap::<T, SWAP>(&src, start, out.as_mut_ptr(), count);
			out.set_len(count);
		}
		Ok(out)
	}
	fn read_array_raw<T: FixedScalar, const N: usize, const SWAP: bool>(&self) -> Result<[T; N]> {
		let byte_len = const {
			N.checked_mul(size_of::<T>())
				.expect("array byte length overflows usize")
		};
		let start = self.offset();
		let src = self.u8_slice(byte_len)?;
		let mut out = MaybeUninit::<[T; N]>::uninit();
		// SAFETY: `out` is stack-allocated for `N` elements of `T` (non-overlapping
		// with `src`) and `src.len() == N * size_of::<T>()`. `copy_and_swap`
		// initializes all `N` elements before `assume_init`.
		unsafe {
			self.copy_and_swap::<T, SWAP>(&src, start, out.as_mut_ptr().cast::<T>(), N);
			Ok(out.assume_init())
		}
	}
	pub fn read_be_vec<T: FixedScalar>(&self, count: usize) -> Result<Vec<T>> {
		self.read_vec_raw::<T, { cfg!(target_endian = "little") }>(count)
	}
	pub fn read_le_vec<T: FixedScalar>(&self, count: usize) -> Result<Vec<T>> {
		self.read_vec_raw::<T, { cfg!(target_endian = "big") }>(count)
	}
	pub fn read_be_array<T: FixedScalar, const N: usize>(&self) -> Result<[T; N]> {
		self.read_array_raw::<T, N, { cfg!(target_endian = "little") }>()
	}
	pub fn read_le_array<T: FixedScalar, const N: usize>(&self) -> Result<[T; N]> {
		self.read_array_raw::<T, N, { cfg!(target_endian = "big") }>()
	}
	pub fn read_be_boxed_array<T: FixedScalar, const N: usize>(&self) -> Result<Box<[T; N]>> {
		Ok(self
			.read_be_vec(N)?
			.into_boxed_slice()
			.try_into()
			.ok()
			.expect("read_be_vec returns N elements"))
	}
	pub fn read_le_boxed_array<T: FixedScalar, const N: usize>(&self) -> Result<Box<[T; N]>> {
		Ok(self
			.read_le_vec(N)?
			.into_boxed_slice()
			.try_into()
			.ok()
			.expect("read_le_vec returns N elements"))
	}
}

pub fn try_array<T, E, const N: usize>(
	mut f: impl FnMut() -> result::Result<T, E>,
) -> result::Result<[T; N], E> {
	struct Guard<T, const N: usize> {
		buf: [MaybeUninit<T>; N],
		init: usize,
	}
	impl<T, const N: usize> Drop for Guard<T, N> {
		fn drop(&mut self) {
			for elem in &mut self.buf[..self.init] {
				// SAFETY: elements `0..self.init` were initialized.
				unsafe { elem.assume_init_drop() };
			}
		}
	}
	let mut guard = Guard {
		buf: [const { MaybeUninit::uninit() }; N],
		init: 0,
	};
	while guard.init < N {
		guard.buf[guard.init].write(f()?);
		guard.init += 1;
	}
	let guard = ManuallyDrop::new(guard);
	// SAFETY: all `N` elements are initialized, and `ManuallyDrop` prevents
	// `Guard::drop` from double-dropping them.
	Ok(unsafe { ptr::read(guard.buf.as_ptr().cast::<[T; N]>()) })
}

/// Fixed-width numeric primitives that can be bulk-copied from wire bytes.
///
/// # Safety
///
/// Implementors must guarantee that:
/// - `Self` and `Self::Bits` have no uninitialized padding bytes and every bit
///   pattern is valid for both types.
/// - `Self` and `Self::Bits` have identical size and alignment.
pub unsafe trait FixedScalar: Copy {
	type Bits: Copy;
	const SWAPS: bool = size_of::<Self>() > 1;
	fn swap_bits(bits: Self::Bits) -> Self::Bits;
}

macro_rules! impl_fixed_scalar {
	($ty:ty, $bits:ty, $swap:expr) => {
		// SAFETY: `$ty` and `$bits` are fixed-width numeric primitives with no
		// padding, all bit patterns valid, and identical size and alignment.
		unsafe impl FixedScalar for $ty {
			type Bits = $bits;
			#[inline(always)]
			fn swap_bits(bits: Self::Bits) -> Self::Bits {
				$swap(bits)
			}
		}
	};
}

impl_fixed_scalar!(u8, u8, |b| b);
impl_fixed_scalar!(i8, u8, |b| b);
impl_fixed_scalar!(u16, u16, u16::swap_bytes);
impl_fixed_scalar!(i16, u16, u16::swap_bytes);
impl_fixed_scalar!(u32, u32, u32::swap_bytes);
impl_fixed_scalar!(i32, u32, u32::swap_bytes);
impl_fixed_scalar!(u64, u64, u64::swap_bytes);
impl_fixed_scalar!(i64, u64, u64::swap_bytes);
impl_fixed_scalar!(f32, u32, u32::swap_bytes);
impl_fixed_scalar!(f64, u64, u64::swap_bytes);

pub trait WireScalar: Copy {
	type Bytes: IntoIterator<Item = u8>;
	fn be_bytes(self) -> Self::Bytes;
	fn le_bytes(self) -> Self::Bytes;
	fn take_be(input: &mut FixedInput) -> Self;
	fn take_le(input: &mut FixedInput) -> Self;
}

/// Values written together, as they take the same bytes whatever they are.
pub struct FixedOutput<'a> {
	left: &'a mut [u8],
}
impl<'a> FixedOutput<'a> {
	pub fn over(data: &'a mut [u8]) -> Self {
		Self { left: data }
	}
	#[inline(always)]
	pub fn write(&mut self, v: &[u8]) {
		let (place, left) = std::mem::take(&mut self.left).split_at_mut(v.len());
		place.copy_from_slice(v);
		self.left = left;
	}
	#[inline(always)]
	pub fn be<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: T) {
		self.write(&v.be_bytes());
	}
	#[inline(always)]
	pub fn le<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: T) {
		self.write(&v.le_bytes());
	}
	#[inline(always)]
	pub fn bool(&mut self, v: bool) {
		self.write(&[v as u8]);
	}
	#[inline]
	pub fn write_be_slice<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: &[T]) {
		v.iter().for_each(|v| self.be(*v));
	}
	#[inline]
	pub fn write_le_slice<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: &[T]) {
		v.iter().for_each(|v| self.le(*v));
	}
}

/// Values read together, as they take the same bytes whatever their values are.
pub struct FixedInput<'a> {
	data: &'a [u8],
	/// Which bits of the next byte belong to it.
	mask: u8,
}
impl<'a> FixedInput<'a> {
	pub fn over(data: &'a [u8]) -> Self {
		Self { data, mask: 0xff }
	}
	#[inline(always)]
	fn next<const M: usize>(&mut self) -> [u8; M] {
		let (first, rest) = (self.data.split_first_chunk()).expect("fixed values are read from bytes of their size");
		let mut out: [u8; M] = *first;
		if let Some(first) = out.first_mut() {
			*first &= self.mask;
			self.mask = 0xff;
		}
		self.data = rest;
		out
	}
	#[inline(always)]
	pub fn be<T: WireScalar>(&mut self) -> T {
		T::take_be(self)
	}
	#[inline(always)]
	pub fn le<T: WireScalar>(&mut self) -> T {
		T::take_le(self)
	}
	#[inline(always)]
	pub fn bool(&mut self) -> bool {
		self.next::<1>() != [0]
	}
	#[inline(always)]
	pub fn exact<const M: usize>(&mut self) -> Result<[u8; M]> {
		Ok(self.next())
	}
	#[inline]
	pub fn read_be_array<T: WireScalar, const M: usize>(&mut self) -> Result<[T; M]> {
		Ok(std::array::from_fn(|_| self.be()))
	}
	#[inline]
	pub fn read_le_array<T: WireScalar, const M: usize>(&mut self) -> Result<[T; M]> {
		Ok(std::array::from_fn(|_| self.le()))
	}
}

macro_rules! impl_wire_scalar {
	($($ty:ty)*) => {
		$(
			impl WireScalar for $ty {
				type Bytes = [u8; size_of::<$ty>()];
				#[inline(always)]
				fn be_bytes(self) -> Self::Bytes {
					self.to_be_bytes()
				}
				#[inline(always)]
				fn le_bytes(self) -> Self::Bytes {
					self.to_le_bytes()
				}
				#[inline(always)]
				fn take_be(input: &mut FixedInput) -> Self {
					Self::from_be_bytes(input.next())
				}
				#[inline(always)]
				fn take_le(input: &mut FixedInput) -> Self {
					Self::from_le_bytes(input.next())
				}
			}
		)*
	};
}

impl_wire_scalar!(u8 i8 u16 i16 u32 i32 u64 i64 f32 f64);

const FIRST_CAPACITY: usize = 64;

#[derive(Default)]
pub struct Output<S = ()> {
	out: Vec<u8>,
	sink: S,
}
impl Output {
	pub fn new() -> Self {
		Self::default()
	}
	pub fn with_capacity(capacity: usize) -> Self {
		Self::from_vec(Vec::with_capacity(capacity))
	}
	pub fn from_vec(out: Vec<u8>) -> Self {
		Self { out, sink: () }
	}
}
impl<S> Output<S> {
	pub fn with_sink(sink: S) -> Self {
		Self {
			out: Vec::new(),
			sink,
		}
	}
	pub fn plain<T>(&mut self, write: impl FnOnce(&mut Output) -> T) -> T {
		let mut output = Output::from_vec(std::mem::take(&mut self.out));
		let done = write(&mut output);
		self.out = output.out;
		done
	}
	pub fn sink(&self) -> &S {
		&self.sink
	}
	pub fn sink_mut(&mut self) -> &mut S {
		&mut self.sink
	}
	#[inline]
	pub fn reserve(&mut self, additional: usize) {
		self.reserve_for(additional, || additional);
	}
	#[inline]
	pub fn reserve_for(&mut self, least: usize, estimate: impl FnOnce() -> usize) {
		if self.out.capacity() - self.out.len() < least {
			self.grow(least, estimate);
		}
	}
	#[cold]
	#[inline(never)]
	fn grow(&mut self, least: usize, estimate: impl FnOnce() -> usize) {
		let first = match self.out.capacity() {
			0 => FIRST_CAPACITY,
			_ => 0,
		};
		self.out.reserve(estimate().max(least).max(first));
	}
	pub fn clear(&mut self) {
		self.out.clear();
	}
	pub fn as_slice(&self) -> &[u8] {
		&self.out
	}
	pub fn len(&self) -> usize {
		self.out.len()
	}
	pub fn is_empty(&self) -> bool {
		self.out.is_empty()
	}
	#[inline]
	pub fn write(&mut self, v: &[u8]) {
		self.reserve(v.len());
		self.out.extend_from_slice(v);
	}
	#[inline]
	pub fn fixed<const N: usize>(&mut self, write: impl FnOnce(&mut FixedOutput)) {
		let mut data = [0; N];
		let mut fixed = FixedOutput { left: &mut data };
		write(&mut fixed);
		debug_assert!(fixed.left.is_empty());
		self.write(&data);
	}
	#[inline]
	pub fn try_fixed<const N: usize, E>(
		&mut self,
		write: impl FnOnce(&mut FixedOutput) -> result::Result<(), E>,
	) -> result::Result<(), E> {
		let mut data = [0; N];
		let mut fixed = FixedOutput { left: &mut data };
		write(&mut fixed)?;
		debug_assert!(fixed.left.is_empty());
		self.write(&data);
		Ok(())
	}
	/// Writes items of N bytes each.
	pub fn fixed_list<const N: usize, T, E>(
		&mut self,
		items: &[T],
		write: impl Fn(&T, &mut FixedOutput) -> result::Result<(), E>,
	) -> result::Result<(), E> {
		self.reserve(items.len() * N);
		(items.iter()).try_for_each(|item| self.try_fixed::<N, E>(|fixed| write(item, fixed)))
	}
	pub fn write_be_slice<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: &[T]) {
		self.out.extend(v.iter().flat_map(|e| e.be_bytes()));
	}
	pub fn write_le_slice<T: WireScalar<Bytes = [u8; N]>, const N: usize>(&mut self, v: &[T]) {
		self.out.extend(v.iter().flat_map(|e| e.le_bytes()));
	}
	/// Leaves a byte for the length of what is written next, which should be below 128.
	#[inline]
	pub fn short_len(&mut self) -> usize {
		self.write(&[0]);
		self.out.len()
	}
	/// Sets the length left before `start` to that of everything after it.
	#[inline]
	pub fn end_short_len(&mut self, start: usize) {
		let len = self.out.len() - start;
		match len < 0x80 {
			true => self.out[start - 1] = len as u8,
			false => self.end_long_len(start, len),
		}
	}
	#[cold]
	fn end_long_len(&mut self, start: usize, len: usize) {
		let mut prefix = Output::new();
		protobuf::write_len(&mut prefix, len);
		self.out.splice(start - 1..start, prefix.into_inner());
	}
	pub fn insert(&mut self, at: usize, v: &[u8]) {
		self.out.splice(at..at, v.iter().copied());
	}
	pub fn into_inner(self) -> Vec<u8> {
		self.out
	}
}

mod pds_native {
	pub use crate::natives::*;
}
pub mod errors;
pub use errors::*;

/// the errors of this crate as natives, for the prelude of the bytes library
pub const ERRORS_IMPORT: &str = include_str!("../errors.import.pds");
impl From<stack::TooDeep> for Error {
	fn from(_: stack::TooDeep) -> Self {
		Error::TooDeep(crate::TooDeep {})
	}
}
pub type Result<T, E = Error> = result::Result<T, E>;

pub trait CodecError: From<Error> {
	fn is_not_enough_data(&self) -> bool;
}
impl CodecError for Error {
	fn is_not_enough_data(&self) -> bool {
		matches!(self, Error::NotEnoughData(_))
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn shortfalls_record_how_many_bytes_the_input_needs() {
		let input = Input::new(&[1, 2, 3]);
		input.read().unwrap();
		assert!(matches!(
			input.u8_slice(10),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 11);
		input.u8_slice(2).unwrap();
		assert!(matches!(
			input.peek(),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 4);
		let input = Input::new(&[0; 8]);
		input.read().unwrap();
		input.expect(7).unwrap();
		assert!(matches!(
			input.expect(3 * 4),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 13);
		assert_eq!(input.offset(), 1);
	}

	#[test]
	fn lists_reserve_what_their_items_need() {
		fn nested(input: &mut Input, depth: usize, claimed: &mut usize) -> Result<Vec<u8>> {
			let count = input.read()? as usize;
			input.expect(count)?;
			*claimed += count;
			let items = input.list(count, 1, |input| match depth {
				0 => input.read().map(|b| vec![b]),
				_ => nested(input, depth - 1, claimed),
			})?;
			Ok(items.concat())
		}
		let run = |data: &[u8], depth| {
			let mut claimed = 0;
			let input = &mut Input::new(data);
			let out = nested(input, depth, &mut claimed);
			(out.ok(), claimed, input.reserved)
		};
		let data = [2, 2, 1, 2, 1, 3];
		assert_eq!(run(&data, 1), (Some(vec![1, 2, 3]), 5, 0));
		let greedy: Vec<u8> = (0..200).rev().collect();
		let (out, claimed, reserved) = run(&greedy, 100);
		assert_eq!((out, reserved), (None, 0));
		assert_eq!(claimed, 199);
		let read_all = |input: &mut Input| {
			let n = std::iter::from_fn(|| input.read().ok()).count();
			Ok::<_, Error>(n)
		};
		let read = Input::new(&[0; 7]).list(3, 2, read_all).unwrap();
		assert_eq!(read, [3, 2, 2]);
	}

	#[test]
	fn a_part_of_the_input_has_no_reserve_of_its_own() {
		fn run<'i, B: Backing<'i>>(input: &mut Input<'i, B>) -> Vec<Result<usize>> {
			let mut seen = Vec::new();
			let _ = input.list(3, 2, |input| {
				seen.push(input.peek().map(usize::from));
				let mut part = input.take(2)?;
				seen.push(part.list(2, 1, |part| part.read()).map(|v| v.len()));
				seen.push(input.expect(2).map(|()| input.remaining()));
				Ok::<_, Error>(())
			});
			seen.push(input.expect(input.remaining()).map(|()| input.remaining()));
			seen
		}
		let data = [1, 2, 3, 4, 5, 6, 7];
		let short = |r: &Result<usize>| matches!(r, Err(Error::NotEnoughData(_)));
		#[allow(unused_mut)]
		let mut runs = vec![run(&mut Input::new(&data))];
		#[cfg(feature = "bytes")]
		runs.push(run(&mut Input::over(bytes::Bytes::copy_from_slice(&data))));
		for seen in runs {
			for (item, first) in seen.chunks(3).zip([1, 3, 5]) {
				assert!(matches!(item[0], Ok(byte) if byte == first), "{seen:?}");
				assert!(matches!(item[1], Ok(2)) && short(&item[2]), "{seen:?}");
			}
			assert!(matches!(seen[9], Ok(1)), "{seen:?}");
		}
	}

	#[test]
	fn fixed_values_are_those_read_one_by_one() {
		let mut output = Output::new();
		output.fixed::<16>(|fixed| {
			fixed.be(0x8102_u16);
			fixed.le(-2.5_f64);
			fixed.bool(true);
			fixed.be(-3_i8);
			fixed.le(0x0102_0304_u32);
		});
		let data = output.into_inner();
		for and in [0xff, 0x7f] {
			let input = Input::new(&data);
			input.mask_next(and);
			let mut fixed = input.fixed::<16>().unwrap();
			assert_eq!(fixed.be::<u16>(), u16::from_be_bytes([0x81 & and, 0x02]));
			assert_eq!(fixed.le::<f64>(), -2.5);
			assert!(fixed.bool());
			assert_eq!(fixed.be::<i8>(), -3);
			assert_eq!(fixed.le::<u32>(), 0x0102_0304);
			assert_eq!(input.remaining(), 0);
			assert!(input.fixed::<1>().is_err());
			assert_eq!(input.needed(), 17);
		}
	}

	#[test]
	fn lengths_filled_in_later_may_be_long() {
		for len in [0, 1, 127, 128, 300, 20_000] {
			let mut output = Output::new();
			output.write(b"ab");
			let start = output.short_len();
			output.write(&vec![7; len]);
			output.end_short_len(start);
			let mut want = Output::new();
			want.write(b"ab");
			protobuf::write_len(&mut want, len);
			want.write(&vec![7; len]);
			assert_eq!(output.into_inner(), want.into_inner());
		}
	}

	#[test]
	fn exact_reads_whole_arrays_and_keeps_the_mask() {
		let input = Input::new(&[0x81, 0x02, 0x03]);
		input.mask_next(0x7f);
		assert_eq!(input.exact::<2>().unwrap(), [0x01, 0x02]);
		assert!(matches!(
			input.exact::<2>(),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 4);
		assert_eq!(input.exact::<1>().unwrap(), [0x03]);
	}

	#[test]
	fn varints_read_the_same_masked_reserved_or_plain() {
		let mut seed = 0x9e37_79b9_u32;
		let mut next = || {
			seed ^= seed << 13;
			seed ^= seed >> 17;
			seed ^= seed << 5;
			seed
		};
		for _ in 0..20_000 {
			let len = next() as usize % 13;
			let data: Vec<u8> = (0..len).map(|_| next() as u8 | (next() as u8 & 0x80)).collect();
			let (fast, slow) = (Input::new(&data), Input::new(&data));
			if next() % 4 == 0 {
				fast.mask_next(0x7f);
				slow.mask_next(0x7f);
			}
			let (a, b) = (fast.varint(), slow.varint_slow());
			assert_eq!(format!("{a:?}"), format!("{b:?}"), "{data:x?}");
			assert_eq!(fast.needed(), slow.needed());
			if a.is_ok() {
				assert_eq!(fast.offset(), slow.offset());
			}
		}
	}

	#[test]
	fn output_preallocation_and_reuse() {
		let mut out = Output::with_capacity(16);
		assert!(out.is_empty());
		out.write(&[1, 2, 3]);
		assert_eq!(out.len(), 3);
		assert_eq!(out.as_slice(), &[1, 2, 3]);
		out.clear();
		assert!(out.is_empty());
		out.reserve(32);
		protobuf::write_varint(&mut out, 300);
		assert_eq!(out.as_slice(), &[0xac, 0x02]);
		assert_eq!(out.into_inner(), vec![0xac, 0x02]);
	}

	#[test]
	fn read_arrays_be_and_le_across_types_and_unaligned_offsets() {
		let mut data = vec![0xaa]; // odd offset so wire bytes are unaligned
		let u16s = [0x0102u16, 0xabcd, 0xffff, 0x0000];
		for v in u16s {
			data.extend_from_slice(&v.to_be_bytes());
		}
		for v in u16s {
			data.extend_from_slice(&v.to_le_bytes());
		}
		let i32s = [-1i32, 0x12345678, i32::MIN, i32::MAX];
		for v in i32s {
			data.extend_from_slice(&v.to_be_bytes());
		}
		for v in i32s {
			data.extend_from_slice(&v.to_le_bytes());
		}
		let u64s = [0x0102_0304_0506_0708u64, u64::MAX, 0];
		for v in u64s {
			data.extend_from_slice(&v.to_be_bytes());
		}
		for v in u64s {
			data.extend_from_slice(&v.to_le_bytes());
		}
		let f32s = [1.5f32, -0.0, f32::from_bits(0x7fc1_2345)];
		for v in f32s {
			data.extend_from_slice(&v.to_be_bytes());
		}
		for v in f32s {
			data.extend_from_slice(&v.to_le_bytes());
		}
		let f64s = [-3.25f64, -0.0, f64::from_bits(0x7ff8_1234_5678_9abc)];
		for v in f64s {
			data.extend_from_slice(&v.to_be_bytes());
		}
		for v in f64s {
			data.extend_from_slice(&v.to_le_bytes());
		}

		let input = Input::new(&data);
		assert_eq!(input.read().unwrap(), 0xaa);
		assert_eq!(input.read_be_vec::<u16>(0).unwrap(), vec![]);
		assert_eq!(input.read_le_vec::<u16>(0).unwrap(), vec![]);
		assert_eq!(input.read_be_vec::<u16>(u16s.len()).unwrap(), u16s);
		assert_eq!(input.read_le_vec::<u16>(u16s.len()).unwrap(), u16s);
		assert_eq!(input.read_be_vec::<i32>(i32s.len()).unwrap(), i32s);
		assert_eq!(input.read_le_vec::<i32>(i32s.len()).unwrap(), i32s);
		assert_eq!(input.read_be_vec::<u64>(u64s.len()).unwrap(), u64s);
		assert_eq!(input.read_le_vec::<u64>(u64s.len()).unwrap(), u64s);

		let got_f32_be = input.read_be_vec::<f32>(f32s.len()).unwrap();
		let got_f32_le = input.read_le_vec::<f32>(f32s.len()).unwrap();
		for ((a, b), expected) in got_f32_be.into_iter().zip(got_f32_le).zip(f32s) {
			assert_eq!(a.to_bits(), expected.to_bits());
			assert_eq!(b.to_bits(), expected.to_bits());
		}

		let got_f64_be = input.read_be_vec::<f64>(f64s.len()).unwrap();
		let got_f64_le = input.read_le_vec::<f64>(f64s.len()).unwrap();
		for ((a, b), expected) in got_f64_be.into_iter().zip(got_f64_le).zip(f64s) {
			assert_eq!(a.to_bits(), expected.to_bits());
			assert_eq!(b.to_bits(), expected.to_bits());
		}
		assert_eq!(input.remaining(), 0);

		let input = Input::new(&data);
		assert_eq!(input.read().unwrap(), 0xaa);
		assert_eq!(input.read_be_array::<u16, 0>().unwrap(), []);
		assert_eq!(input.read_le_array::<u16, 0>().unwrap(), []);
		assert_eq!(input.read_be_array::<u16, 4>().unwrap(), u16s);
		assert_eq!(input.read_le_array::<u16, 4>().unwrap(), u16s);
		assert_eq!(input.read_be_array::<i32, 4>().unwrap(), i32s);
		assert_eq!(input.read_le_array::<i32, 4>().unwrap(), i32s);
		assert_eq!(input.read_be_array::<u64, 3>().unwrap(), u64s);
		assert_eq!(input.read_le_array::<u64, 3>().unwrap(), u64s);
		let got_f32_be: [f32; 3] = input.read_be_array().unwrap();
		let got_f32_le: [f32; 3] = input.read_le_array().unwrap();
		for ((a, b), expected) in got_f32_be.into_iter().zip(got_f32_le).zip(f32s) {
			assert_eq!(a.to_bits(), expected.to_bits());
			assert_eq!(b.to_bits(), expected.to_bits());
		}
		let got_f64_be: [f64; 3] = input.read_be_array().unwrap();
		let got_f64_le: [f64; 3] = input.read_le_array().unwrap();
		for ((a, b), expected) in got_f64_be.into_iter().zip(got_f64_le).zip(f64s) {
			assert_eq!(a.to_bits(), expected.to_bits());
			assert_eq!(b.to_bits(), expected.to_bits());
		}
		assert_eq!(input.remaining(), 0);
	}

	#[test]
	fn read_vec_and_array_check_bounds_overflow_and_mask() {
		let input = Input::new(&[0x81, 0x02, 0x03, 0x04]);
		input.mask_next(0x7f);
		assert_eq!(input.read_be_vec::<u16>(2).unwrap(), vec![0x0102, 0x0304]);

		let input = Input::new(&[0x81, 0x02, 0x03, 0x04]);
		input.mask_next(0x7f);
		assert_eq!(input.read_le_vec::<u16>(2).unwrap(), vec![0x0201, 0x0403]);

		let input = Input::new(&[0x81, 0x02, 0x03, 0x04]);
		input.mask_next(0x7f);
		assert_eq!(input.read_be_array::<u16, 2>().unwrap(), [0x0102, 0x0304]);

		let input = Input::new(&[0x81, 0x02, 0x03, 0x04]);
		input.mask_next(0x7f);
		assert_eq!(input.read_le_array::<u16, 2>().unwrap(), [0x0201, 0x0403]);

		let input = Input::new(&[1, 2, 3]);
		assert!(matches!(
			input.read_be_vec::<u16>(2),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 4);
		assert_eq!(input.offset(), 0);

		assert!(matches!(
			input.read_be_array::<u16, 2>(),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 4);
		assert_eq!(input.offset(), 0);

		assert!(matches!(
			input.read_le_vec::<u64>(usize::MAX),
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(input.needed(), usize::MAX);
	}

	#[test]
	fn le_natives_roundtrip() {
		let mut out = Output::new();
		natives::pds_u16le::serialize(&0x1234, &mut out).unwrap();
		natives::pds_i16le::serialize(&-1234, &mut out).unwrap();
		natives::pds_u32le::serialize(&0x1234_5678, &mut out).unwrap();
		natives::pds_i32le::serialize(&-0x1234_5678, &mut out).unwrap();
		natives::pds_u64le::serialize(&0x0102_0304_0506_0708, &mut out).unwrap();
		natives::pds_i64le::serialize(&-0x0102_0304_0506_0708, &mut out).unwrap();
		natives::pds_f32le::serialize(&1.5, &mut out).unwrap();
		natives::pds_f64le::serialize(&-3.25, &mut out).unwrap();
		assert_eq!(&out.as_slice()[..2], &[0x34, 0x12]);

		let mut input = Input::new(out.as_slice());
		assert_eq!(natives::pds_u16le::deserialize(&mut input).unwrap(), 0x1234);
		assert_eq!(natives::pds_i16le::deserialize(&mut input).unwrap(), -1234);
		assert_eq!(
			natives::pds_u32le::deserialize(&mut input).unwrap(),
			0x1234_5678
		);
		assert_eq!(
			natives::pds_i32le::deserialize(&mut input).unwrap(),
			-0x1234_5678
		);
		assert_eq!(
			natives::pds_u64le::deserialize(&mut input).unwrap(),
			0x0102_0304_0506_0708
		);
		assert_eq!(
			natives::pds_i64le::deserialize(&mut input).unwrap(),
			-0x0102_0304_0506_0708
		);
		assert_eq!(natives::pds_f32le::deserialize(&mut input).unwrap(), 1.5);
		assert_eq!(natives::pds_f64le::deserialize(&mut input).unwrap(), -3.25);
		assert_eq!(input.remaining(), 0);
	}

	#[test]
	fn borrowed_byte_helpers_and_boxed_arrays() {
		let data = [0xffu8, 0x01, 0x02, 0x80, 0x00, 0x01, 0x02, 0x00];
		let input = Input::new(&data);
		assert_eq!(input.i8_slice(2).unwrap(), &[-1i8, 1]);
		assert_eq!(input.i8_array::<2>().unwrap(), &[2i8, -128]);
		assert_eq!(input.u8_array::<2>().unwrap(), &[0u8, 1]);
		let boxed: Box<[u16; 1]> = input.read_le_boxed_array().unwrap();
		assert_eq!(*boxed, [0x0002]);
		assert_eq!(input.remaining(), 0);
	}

	#[test]
	fn try_array_drops_initialized_elements_on_error() {
		use std::cell::Cell;
		let drops = Cell::new(0usize);
		struct Track<'a>(&'a Cell<usize>);
		impl Drop for Track<'_> {
			fn drop(&mut self) {
				self.0.set(self.0.get() + 1);
			}
		}
		let mut i = 0;
		let err = try_array::<Track<'_>, Error, 4>(|| {
			i += 1;
			if i == 3 {
				Err(Error::NotEnoughData(crate::NotEnoughData {}))
			} else {
				Ok(Track(&drops))
			}
		});
		assert!(matches!(
			err,
			Err(Error::NotEnoughData(crate::NotEnoughData {}))
		));
		assert_eq!(drops.get(), 2);

		let ok = try_array::<usize, Error, 3>({
			let mut n = 0;
			move || {
				n += 1;
				Ok(n)
			}
		})
		.unwrap();
		assert_eq!(ok, [1, 2, 3]);
		assert_eq!(try_array::<usize, Error, 0>(|| unreachable!()).unwrap(), []);
	}

	#[test]
	fn slices_are_written_like_their_items() {
		fn check<T: WireScalar<Bytes = [u8; N]>, const N: usize>(items: &[T]) {
			for items in [items, &items[..1], &[]] {
				let mut one = Output::new();
				one.write(&[7]);
				let mut bulk = Output::new();
				bulk.write(&[7]);
				bulk.write_be_slice(items);
				bulk.write_le_slice(items);
				items.iter().for_each(|e| one.write(&e.be_bytes()));
				items.iter().for_each(|e| one.write(&e.le_bytes()));
				assert_eq!(bulk.as_slice(), one.as_slice());
			}
		}
		check(&[0u8, 1, 0xff]);
		check(&[i8::MIN, -1, i8::MAX]);
		check(&[i16::MIN, 0x0102, -1]);
		check(&[0x0102_0304u32, u32::MAX]);
		check(&[i64::MIN, 0x0102_0304_0506_0708]);
		check(&[f32::NAN, -0.0, 1.5]);
		check(&[f64::from_bits(0x7ff0_0000_0000_0001), f64::INFINITY]);
		let mut out = Output::new();
		out.write_be_slice(&[0x0102u16, 0x0304]);
		out.write_le_slice(&[0x0102u16]);
		assert_eq!(out.into_inner(), [1, 2, 3, 4, 2, 1]);
	}

	#[test]
	fn estimates_are_asked_only_when_the_buffer_grows() {
		let mut out = Output::new();
		out.reserve_for(4, || 100);
		assert!(out.out.capacity() >= 100);
		out.write(&[0; 90]);
		out.reserve_for(4, || unreachable!());
		out.reserve_for(50, || 0);
		assert!(out.out.capacity() >= 140);
		let mut out = Output::new();
		assert_eq!(out.out.capacity(), 0);
		out.write(&[1]);
		assert!(out.out.capacity() >= FIRST_CAPACITY);
	}
}
