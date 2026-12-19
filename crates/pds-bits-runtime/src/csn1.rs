use crate::{BitSlice, Error, Input, Output, Result};

pub const PAD: u8 = 0x2b;

pub fn pad_bit(position: usize) -> bool {
	(PAD >> (7 - position % 8)) & 1 == 1
}

fn symbol(position: usize, bit: bool, lh: bool) -> bool {
	bit ^ (lh && pad_bit(position))
}

fn prefix(input: &Input, pattern: BitSlice, lh: bool) -> std::result::Result<bool, usize> {
	for (i, expected) in pattern.iter().enumerate() {
		if input.remaining() == 0 {
			return Err(pattern.len() - i);
		}
		let at = input.position();
		let bit = input.read_bit().map_err(|_| pattern.len() - i)?;
		if bit != symbol(at, expected, lh) {
			return Ok(false);
		}
	}
	Ok(true)
}

fn choose_with(input: &Input, patterns: &[BitSlice], lh: bool) -> Result<usize> {
	let at = input.offset();
	let mut missing = 0;
	for (i, pattern) in patterns.iter().enumerate() {
		match prefix(input, *pattern, lh) {
			Ok(true) => return Ok(i),
			Ok(false) => {}
			Err(n) => missing = missing.max(input.offset() - at + n),
		}
		input.rewind(at);
	}
	if missing > 0 {
		Err(input.short(missing))
	} else {
		Err(Error::NoArmMatched(pds_bytes_runtime::NoArmMatched {}))
	}
}

pub fn choose(input: &Input, patterns: &[BitSlice]) -> Result<usize> {
	choose_with(input, patterns, false)
}

pub fn choose_lh(input: &Input, patterns: &[BitSlice]) -> Result<usize> {
	choose_with(input, patterns, true)
}

fn accepted(chosen: Result<usize>) -> Result<bool> {
	match chosen {
		Ok(_) => Ok(true),
		Err(Error::NoArmMatched(pds_bytes_runtime::NoArmMatched {})) => Ok(false),
		Err(e) => Err(e),
	}
}

pub fn accept(input: &Input, pattern: BitSlice) -> Result<bool> {
	accepted(choose(input, &[pattern]))
}

pub fn accept_lh(input: &Input, pattern: BitSlice) -> Result<bool> {
	accepted(choose_lh(input, &[pattern]))
}

pub fn write_bits(output: &mut Output, bits: BitSlice) {
	for bit in bits.iter() {
		output.write_bit(bit);
	}
}

pub fn write_lh(output: &mut Output, bits: BitSlice) {
	for bit in bits.iter() {
		let position = output.len();
		output.write_bit(symbol(position, bit, true));
	}
}

pub fn write_zeros(output: &mut Output, mut n: usize) {
	while n > 0 {
		let take = n.min(64);
		output.write(0, take as u32);
		n -= take;
	}
}

pub fn write_padding(output: &mut Output) {
	write_padding_to(output, output.len().next_multiple_of(8));
}

pub fn write_padding_to(output: &mut Output, end: usize) {
	while output.len() < end {
		let bit = pad_bit(output.len());
		output.write_bit(bit);
	}
}

pub fn skip_padding(input: &Input) {
	input.rest();
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn l_and_h_follow_the_padding_pattern() {
		let mut out = Output::new();
		write_lh(&mut out, crate::bits!("00000000"));
		write_lh(&mut out, crate::bits!("11111111"));
		write_bits(&mut out, crate::bits!("01"));
		write_lh(&mut out, crate::bits!("01"));
		assert_eq!(out.into_inner(), [0x2b, 0xd4, 0b0111_0000]);
		let input = Input::new(&[0x2b, 0x2b]);
		input.skip(3).unwrap();
		assert!(accept_lh(&input, crate::bits!("000")).unwrap());
		assert!(!accept_lh(&input, crate::bits!("1")).unwrap());
		assert_eq!(input.offset(), 6);
	}

	#[test]
	fn padding_fills_the_octet_with_l() {
		let mut out = Output::new();
		out.write(0b111, 3);
		write_padding(&mut out);
		write_padding(&mut out);
		assert_eq!(out.into_inner(), [0b1110_1011]);
	}

	#[test]
	fn choose_tells_mismatch_from_shortage() {
		let input = Input::new(&[0b0110_0000]);
		assert_eq!(
			choose(
				&input,
				&[crate::bits!("1"), crate::bits!("00"), crate::bits!("01")]
			)
			.unwrap(),
			2
		);
		assert_eq!(input.offset(), 2);
		assert!(matches!(
			choose(&input, &[crate::bits!("0"), crate::bits!("11")]),
			Err(Error::NoArmMatched(pds_bytes_runtime::NoArmMatched {}))
		));
		assert_eq!(input.offset(), 2);
		let input = Input::with_len(&[0b1100_0000], 2);
		assert!(matches!(
			choose(&input, &[crate::bits!("0"), crate::bits!("111")]),
			Err(Error::NotEnoughData(pds_bytes_runtime::NotEnoughData {}))
		));
		assert_eq!(input.needed(), 3);
		assert_eq!(input.offset(), 0);
	}
}
