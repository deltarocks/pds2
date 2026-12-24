use pds_bytes_runtime as bytes;

use bytes::CodecError;

use crate::{Error, Input, Output, Result};

pub fn bits_serialize<T: ?Sized, S, I, E: From<I>>(
	v: &T,
	output: &mut bytes::Output<S>,
	ser: impl FnOnce(&T, &mut Output) -> Result<(), I>,
) -> Result<(), E> {
	let mut bits = Output::new();
	ser(v, &mut bits)?;
	output.write(&bits.into_inner());
	Ok(())
}

pub fn bits_serialize_to<T: ?Sized, S, I, E: CodecError + From<I>>(
	v: &T,
	output: &mut bytes::Output<S>,
	octets: usize,
	ser: impl FnOnce(&T, &mut Output) -> Result<(), I>,
) -> Result<(), E> {
	let mut bits = Output::new();
	ser(v, &mut bits)?;
	if bits.len() > octets * 8 {
		return Err(Error::ExceedsFixedSize(pds_bytes_runtime::ExceedsFixedSize {}).into());
	}
	let mut out = bits.into_inner();
	out.resize(octets, 0);
	output.write(&out);
	Ok(())
}

pub fn bits_deserialize<'i, B: bytes::Backing<'i>, T, I: CodecError, E: CodecError + From<I>>(
	input: &mut bytes::Input<'i, B>,
	de: impl FnOnce(&mut Input<'_>) -> Result<T, I>,
) -> Result<T, E> {
	let start = input.offset();
	let rest = input.rest();
	let mut bits = Input::new(&rest);
	let read = de(&mut bits);
	input.rewind(start);
	match read {
		Ok(v) => {
			input.u8_slice(bits.offset().div_ceil(8))?;
			Ok(v)
		}
		Err(e) if e.is_not_enough_data() => Err(input.short(bits.needed().div_ceil(8)).into()),
		Err(e) => Err(e.into()),
	}
}

pub fn bits_deserialize_to<'i, B: bytes::Backing<'i>, T, I: CodecError, E: CodecError + From<I>>(
	input: &mut bytes::Input<'i, B>,
	octets: usize,
	de: impl FnOnce(&mut Input<'_>) -> Result<T, I>,
) -> Result<T, E> {
	let octets = input.u8_slice(octets)?;
	let mut bits = Input::new(&octets);
	de(&mut bits).map_err(|e| match e.is_not_enough_data() {
		true => Error::ExceedsFixedSize(pds_bytes_runtime::ExceedsFixedSize {}).into(),
		false => e.into(),
	})
}

pub fn octets_serialize<T: ?Sized, I, E: From<I>>(
	v: &T,
	output: &mut Output,
	ser: impl FnOnce(&T, &mut bytes::Output) -> Result<(), I>,
) -> Result<(), E> {
	let mut out = bytes::Output::new();
	ser(v, &mut out)?;
	for b in out.into_inner() {
		output.write(u64::from(b), 8);
	}
	Ok(())
}

pub fn octets_deserialize<T, I: CodecError, E: CodecError + From<I>>(
	input: &mut Input<'_>,
	de: impl FnOnce(&mut bytes::Input<'_>) -> Result<T, I>,
) -> Result<T, E> {
	let start = input.offset();
	let realigned;
	let octets = match input.aligned() {
		Some(octets) => octets,
		None => {
			let whole = input.remaining() / 8;
			realigned = (0..whole)
				.map(|_| input.read(8).map(|b| b as u8))
				.collect::<Result<Vec<u8>>>()?;
			input.rewind(start);
			&realigned
		}
	};
	let mut bytes = bytes::Input::new(octets);
	let read = de(&mut bytes);
	match read {
		Ok(v) => {
			input.skip(bytes.offset() * 8)?;
			Ok(v)
		}
		Err(e) if e.is_not_enough_data() => Err(input.short(bytes.needed() * 8).into()),
		Err(e) => Err(e.into()),
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn u16_be(v: &u16, o: &mut bytes::Output) -> Result<()> {
		o.write(&v.to_be_bytes());
		Ok(())
	}

	fn u16_from(i: &mut bytes::Input) -> Result<u16> {
		Ok(u16::from_be_bytes(i.exact()?))
	}

	#[test]
	fn bits_in_bytes_take_whole_octets() {
		let mut out = bytes::Output::new();
		let wrote: Result<()> = bits_serialize(&0b101u64, &mut out, |v, o| -> Result<()> {
			o.write(*v, 3);
			Ok(())
		});
		wrote.unwrap();
		out.write(&[0xff]);
		let data = out.into_inner();
		assert_eq!(data, [0b1010_0000, 0xff]);
		let mut input = bytes::Input::new(&data);
		let v: Result<u64> = bits_deserialize(&mut input, |i| i.read(3));
		let v = v.unwrap();
		assert_eq!((v, input.offset()), (0b101, 1));
		let mut input = bytes::Input::new(&data[..1]);
		let short: Result<u64> = bits_deserialize(&mut input, |i| i.read(12));
		assert!(short.is_err());
		assert_eq!(input.needed(), 2);
		let mut out = bytes::Output::new();
		let over: Result<()> = bits_serialize_to(&0u64, &mut out, 1, |_, o| -> Result<()> {
			o.write(0, 9);
			Ok(())
		});
		assert!(over.is_err());
	}

	#[test]
	fn bytes_in_bits_realign_when_unaligned() {
		let mut out = Output::new();
		out.write(0b1, 1);
		let wrote: Result<()> = octets_serialize(&0xabcd, &mut out, u16_be);
		wrote.unwrap();
		out.write(0b1111111, 7);
		let data = out.into_inner();
		assert_eq!(data, [0b1101_0101, 0b1110_0110, 0b1111_1111]);
		let mut input = Input::new(&data);
		assert!(input.read_bit().unwrap());
		let read: Result<u16> = octets_deserialize(&mut input, u16_from);
		assert_eq!(read.unwrap(), 0xabcd);
		assert_eq!(input.offset(), 17);
		let mut aligned = Input::new(&[0x12, 0x34, 0x56]);
		let read: Result<u16> = octets_deserialize(&mut aligned, u16_from);
		assert_eq!(read.unwrap(), 0x1234);
		assert_eq!(aligned.offset(), 16);
		let mut short = Input::new(&[0x12]);
		let read: Result<u16> = octets_deserialize(&mut short, u16_from);
		assert!(read.is_err());
		assert_eq!(short.needed(), 16);
	}
}
