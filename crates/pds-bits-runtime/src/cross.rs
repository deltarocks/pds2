use pds_bytes_runtime as bytes;

use crate::{Error, Input, Output, Result};

pub fn bits_serialize<T: ?Sized, S>(
	v: &T,
	output: &mut bytes::Output<S>,
	ser: impl FnOnce(&T, &mut Output) -> Result<()>,
) -> Result<()> {
	let mut bits = Output::new();
	ser(v, &mut bits)?;
	output.write(&bits.into_inner());
	Ok(())
}

pub fn bits_serialize_to<T: ?Sized, S>(
	v: &T,
	output: &mut bytes::Output<S>,
	octets: usize,
	ser: impl FnOnce(&T, &mut Output) -> Result<()>,
) -> Result<()> {
	let mut bits = Output::new();
	ser(v, &mut bits)?;
	if bits.len() > octets * 8 {
		return Err(Error::InvalidValue);
	}
	let mut out = bits.into_inner();
	out.resize(octets, 0);
	output.write(&out);
	Ok(())
}

pub fn bits_deserialize<'i, T>(
	input: &mut bytes::Input<'i>,
	de: impl FnOnce(&mut Input<'i>) -> Result<T>,
) -> Result<T> {
	let start = input.offset();
	let mut bits = Input::new(input.rest());
	let read = de(&mut bits);
	input.rewind(start);
	match read {
		Ok(v) => {
			input.u8_slice(bits.offset().div_ceil(8))?;
			Ok(v)
		}
		Err(Error::NotEnoughData) => Err(input.short(bits.needed().div_ceil(8))),
		Err(e) => Err(e),
	}
}

pub fn bits_deserialize_to<'i, T>(
	input: &mut bytes::Input<'i>,
	octets: usize,
	de: impl FnOnce(&mut Input<'i>) -> Result<T>,
) -> Result<T> {
	let mut bits = Input::new(input.u8_slice(octets)?);
	de(&mut bits).map_err(|e| match e {
		Error::NotEnoughData => Error::InvalidValue,
		e => e,
	})
}

pub fn octets_serialize<T: ?Sized>(
	v: &T,
	output: &mut Output,
	ser: impl FnOnce(&T, &mut bytes::Output) -> Result<()>,
) -> Result<()> {
	let mut out = bytes::Output::new();
	ser(v, &mut out)?;
	for b in out.into_inner() {
		output.write(u64::from(b), 8);
	}
	Ok(())
}

pub fn octets_deserialize<T>(
	input: &mut Input<'_>,
	de: impl FnOnce(&mut bytes::Input<'_>) -> Result<T>,
) -> Result<T> {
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
		Err(Error::NotEnoughData) => Err(input.short(bytes.needed() * 8)),
		Err(e) => Err(e),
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
		bits_serialize(&0b101u64, &mut out, |v, o| {
			o.write(*v, 3);
			Ok(())
		})
		.unwrap();
		out.write(&[0xff]);
		let data = out.into_inner();
		assert_eq!(data, [0b1010_0000, 0xff]);
		let mut input = bytes::Input::new(&data);
		let v = bits_deserialize(&mut input, |i| i.read(3)).unwrap();
		assert_eq!((v, input.offset()), (0b101, 1));
		let mut input = bytes::Input::new(&data[..1]);
		assert!(bits_deserialize(&mut input, |i| i.read(12)).is_err());
		assert_eq!(input.needed(), 2);
		let mut out = bytes::Output::new();
		assert!(
			bits_serialize_to(&0u64, &mut out, 1, |_, o| {
				o.write(0, 9);
				Ok(())
			})
			.is_err()
		);
	}

	#[test]
	fn bytes_in_bits_realign_when_unaligned() {
		let mut out = Output::new();
		out.write(0b1, 1);
		octets_serialize(&0xabcd, &mut out, u16_be).unwrap();
		out.write(0b1111111, 7);
		let data = out.into_inner();
		assert_eq!(data, [0b1101_0101, 0b1110_0110, 0b1111_1111]);
		let mut input = Input::new(&data);
		assert!(input.read_bit().unwrap());
		assert_eq!(octets_deserialize(&mut input, u16_from).unwrap(), 0xabcd);
		assert_eq!(input.offset(), 17);
		let mut aligned = Input::new(&[0x12, 0x34, 0x56]);
		assert_eq!(octets_deserialize(&mut aligned, u16_from).unwrap(), 0x1234);
		assert_eq!(aligned.offset(), 16);
		let mut short = Input::new(&[0x12]);
		assert!(octets_deserialize(&mut short, u16_from).is_err());
		assert_eq!(short.needed(), 16);
	}
}
