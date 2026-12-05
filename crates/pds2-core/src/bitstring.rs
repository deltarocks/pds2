pub fn unpack(values: &[u8], width: usize) -> Vec<bool> {
	values
		.iter()
		.flat_map(|v| (0..width).rev().map(move |i| v >> i & 1 == 1))
		.collect()
}

pub fn pack(bits: &[bool], width: usize) -> Option<Vec<u8>> {
	bits.len().is_multiple_of(width).then(|| {
		bits.chunks(width)
			.map(|c| c.iter().fold(0, |acc, b| acc << 1 | u8::from(*b)))
			.collect()
	})
}

pub enum Piece {
	Text(String),
	Bits(Vec<bool>),
}

pub enum Joined {
	Text(String),
	Bytes(Vec<u8>),
	Nibbles(Vec<u8>),
	Bits(Vec<bool>),
}

pub fn join(pieces: impl IntoIterator<Item = Piece>) -> Joined {
	let mut text = Some(String::new());
	let mut bits = Vec::new();
	for piece in pieces {
		match piece {
			Piece::Text(s) => {
				bits.extend(unpack(s.as_bytes(), 8));
				if let Some(text) = &mut text {
					text.push_str(&s);
				}
			}
			Piece::Bits(b) => {
				bits.extend(b);
				text = None;
			}
		}
	}
	if let Some(text) = text {
		Joined::Text(text)
	} else if let Some(bytes) = pack(&bits, 8) {
		Joined::Bytes(bytes)
	} else if let Some(nibbles) = pack(&bits, 4) {
		Joined::Nibbles(nibbles)
	} else {
		Joined::Bits(bits)
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn aligned_strings_convert_between_widths() {
		let bits = unpack(&[0xa, 0x5], 4);
		assert_eq!(bits, [true, false, true, false, false, true, false, true]);
		assert_eq!(pack(&bits, 8), Some(vec![0xa5]));
		assert_eq!(unpack(&[0xa5], 8), bits);
		assert_eq!(pack(&unpack(&[0xa5], 8), 4), Some(vec![0xa, 0x5]));
		assert_eq!(pack(&bits[..4], 8), None);
		assert_eq!(pack(&bits[..3], 4), None);
	}

	#[test]
	fn values_view_each_other_when_aligned() {
		use crate::mir::Value;
		let byte = [true, false, true, false, false, true, false, true];
		assert_eq!(Value::Bits(byte.to_vec()).bytes(), Some(vec![0xa5]));
		assert_eq!(Value::Bits(byte.to_vec()).nibbles(), Some(vec![0xa, 0x5]));
		assert_eq!(Value::Bits(byte[..4].to_vec()).bytes(), None);
		assert_eq!(Value::Bits(byte[..3].to_vec()).nibbles(), None);
		assert_eq!(Value::Nibbles(vec![0xa, 0x5]).bytes(), Some(vec![0xa5]));
		assert_eq!(Value::Nibbles(vec![0xa]).bytes(), None);
		assert_eq!(Value::Nibbles(vec![0xa, 0x5]).bits(), Some(byte.to_vec()));
		assert_eq!(Value::Bytes(vec![0xa5]).nibbles(), Some(vec![0xa, 0x5]));
		assert_eq!(Value::Bytes(vec![0xa5]).bits(), Some(byte.to_vec()));
		assert_eq!(Value::String("a".into()).bytes(), Some(vec![b'a']));
		assert_eq!(Value::String("a".into()).bits(), None);
	}

	#[test]
	fn joins_promote_to_the_widest_aligned_string() {
		use crate::mir::Value;
		let join = |items: &[Value]| format!("{:?}", Value::concat(items));
		let bits = |n: usize| Value::Bits(vec![true; n]);
		let text = |s: &str| Value::String(s.into());
		assert_eq!(join(&[text("a"), text("b")]), "Some(String(\"ab\"))");
		assert_eq!(
			join(&[text("a"), Value::Bytes(vec![1])]),
			"Some(Bytes([97, 1]))"
		);
		assert_eq!(join(&[bits(3), bits(5)]), "Some(Bytes([255]))");
		assert_eq!(join(&[bits(2), bits(2)]), "Some(Nibbles([15]))");
		assert_eq!(join(&[bits(2), bits(1)]), "Some(Bits([true, true, true]))");
		assert_eq!(
			join(&[Value::Nibbles(vec![0xa]), Value::Nibbles(vec![0x5])]),
			"Some(Bytes([165]))"
		);
		assert_eq!(
			join(&[Value::Bytes(vec![0xff]), Value::Nibbles(vec![0])]),
			"Some(Nibbles([15, 15, 0]))"
		);
		assert_eq!(
			join(&[text("a"), bits(1)]),
			"Some(Bits([false, true, true, false, false, false, false, true, true]))"
		);
		assert_eq!(join(&[text("a"), Value::Signed(1)]), "None");
	}
}
