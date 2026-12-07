#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitSlice<'d> {
	data: &'d [u8],
	remaining: u8,
}

impl<'d> BitSlice<'d> {
	pub const fn new(data: &'d [u8], remaining: u8) -> Self {
		assert!(
			(data.is_empty() && remaining == 0)
				|| (!data.is_empty() && remaining >= 1 && remaining <= 8),
			"the last octet holds 1 to 8 bits of a non-empty bit string"
		);
		BitSlice { data, remaining }
	}

	pub const fn len(&self) -> usize {
		match self.data.len() {
			0 => 0,
			n => (n - 1) * 8 + self.remaining as usize,
		}
	}

	pub const fn is_empty(&self) -> bool {
		self.data.is_empty()
	}

	pub const fn get(&self, i: usize) -> bool {
		(self.data[i / 8] >> (7 - i % 8)) & 1 == 1
	}

	pub fn iter(&self) -> impl Iterator<Item = bool> + '_ {
		(0..self.len()).map(|i| self.get(i))
	}
}

pub const fn pack_literal<const N: usize>(s: &str) -> [u8; N] {
	let s = s.as_bytes();
	let mut out = [0u8; N];
	let mut i = 0;
	while i < s.len() {
		match s[i] {
			b'0' => {}
			b'1' => out[i / 8] |= 1 << (7 - i % 8),
			_ => panic!("a bit string holds only 0 and 1"),
		}
		i += 1;
	}
	out
}

pub const fn remaining(len: usize) -> u8 {
	match len {
		0 => 0,
		n => ((n - 1) % 8 + 1) as u8,
	}
}

#[macro_export]
macro_rules! bits {
	($s:literal) => {{
		const S: &str = $s;
		const N: usize = S.len().div_ceil(8);
		const B: [u8; N] = $crate::bitstring::pack_literal::<N>(S);
		$crate::BitSlice::new(&B, $crate::bitstring::remaining(S.len()))
	}};
}

pub(crate) fn low(bits: u8) -> u8 {
	((1u16 << bits) - 1) as u8
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct BitVec {
	pub(crate) bytes: Vec<u8>,
	pub(crate) unused: u8,
}

impl BitVec {
	pub fn new(bytes: Vec<u8>, unused: u8) -> Option<Self> {
		let fits =
			unused < 8 && (unused == 0 || bytes.last().is_some_and(|b| b & low(unused) == 0));
		fits.then_some(BitVec { bytes, unused })
	}
	pub fn from_bytes(bytes: Vec<u8>) -> Self {
		BitVec { bytes, unused: 0 }
	}
	pub fn from_bits(bits: &[bool]) -> Self {
		let mut bytes = vec![0u8; bits.len().div_ceil(8)];
		for (i, _) in bits.iter().enumerate().filter(|(_, b)| **b) {
			bytes[i / 8] |= 0x80 >> (i % 8);
		}
		BitVec {
			bytes,
			unused: ((8 - bits.len() % 8) % 8) as u8,
		}
	}
	pub fn bytes(&self) -> &[u8] {
		&self.bytes
	}
	pub fn unused(&self) -> u8 {
		self.unused
	}
	pub fn len(&self) -> usize {
		self.bytes.len() * 8 - usize::from(self.unused)
	}
	pub fn is_empty(&self) -> bool {
		self.len() == 0
	}
	pub fn get(&self, i: usize) -> Option<bool> {
		(i < self.len()).then(|| self.bytes[i / 8] & (0x80 >> (i % 8)) != 0)
	}
	pub fn iter(&self) -> impl Iterator<Item = bool> + '_ {
		(0..self.len()).filter_map(|i| self.get(i))
	}
	pub fn as_bitslice(&self) -> BitSlice<'_> {
		BitSlice::new(
			&self.bytes,
			if self.bytes.is_empty() {
				0
			} else {
				8 - self.unused
			},
		)
	}
	pub fn append(&mut self, other: &BitVec) {
		let bits: Vec<bool> = self.iter().chain(other.iter()).collect();
		*self = BitVec::from_bits(&bits);
	}
	pub fn to_bytes(&self) -> Option<Vec<u8>> {
		(self.unused == 0).then(|| self.bytes.clone())
	}
	pub fn to_nibbles(&self) -> Option<NibbleVec> {
		match self.unused {
			0 => Some(NibbleVec {
				bytes: self.bytes.clone(),
				remaining: false,
			}),
			4 => Some(NibbleVec {
				bytes: self.bytes.clone(),
				remaining: true,
			}),
			_ => None,
		}
	}
}

impl From<BitSlice<'_>> for BitVec {
	fn from(bits: BitSlice<'_>) -> Self {
		let unused = match bits.is_empty() {
			true => 0,
			false => (8 - bits.len() % 8) % 8,
		};
		BitVec {
			bytes: bits.data.to_vec(),
			unused: unused as u8,
		}
	}
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct NibbleVec {
	pub(crate) bytes: Vec<u8>,
	pub(crate) remaining: bool,
}

impl NibbleVec {
	pub fn new(bytes: Vec<u8>, remaining: bool) -> Option<Self> {
		let fits = !remaining || bytes.last().is_some_and(|b| b & 0x0f == 0);
		fits.then_some(NibbleVec { bytes, remaining })
	}
	pub fn from_nibbles(nibbles: &[u8]) -> Self {
		let bytes = nibbles
			.chunks(2)
			.map(|pair| pair[0] << 4 | pair.get(1).copied().unwrap_or(0) & 0x0f)
			.collect();
		NibbleVec {
			bytes,
			remaining: nibbles.len() % 2 == 1,
		}
	}
	pub fn bytes(&self) -> &[u8] {
		&self.bytes
	}
	pub fn remaining(&self) -> bool {
		self.remaining
	}
	pub fn len(&self) -> usize {
		self.bytes.len() * 2 - usize::from(self.remaining)
	}
	pub fn is_empty(&self) -> bool {
		self.bytes.is_empty()
	}
	pub fn get(&self, i: usize) -> Option<u8> {
		(i < self.len()).then(|| match i % 2 {
			0 => self.bytes[i / 2] >> 4,
			_ => self.bytes[i / 2] & 0x0f,
		})
	}
	pub fn iter(&self) -> impl Iterator<Item = u8> + '_ {
		(0..self.len()).filter_map(|i| self.get(i))
	}
	pub fn to_bytes(&self) -> Option<Vec<u8>> {
		(!self.remaining).then(|| self.bytes.clone())
	}
}

impl From<&NibbleVec> for BitVec {
	fn from(nibbles: &NibbleVec) -> Self {
		BitVec {
			bytes: nibbles.bytes.clone(),
			unused: if nibbles.remaining { 4 } else { 0 },
		}
	}
}

pub enum Piece {
	Text(String),
	Bits(BitVec),
}

pub enum Joined {
	Text(String),
	Bytes(Vec<u8>),
	Nibbles(NibbleVec),
	Bits(BitVec),
}

pub fn join(pieces: impl IntoIterator<Item = Piece>) -> Joined {
	let mut text = Some(String::new());
	let mut bits = BitVec::default();
	for piece in pieces {
		match piece {
			Piece::Text(s) => {
				bits.append(&BitVec::from_bytes(s.as_bytes().to_vec()));
				if let Some(text) = &mut text {
					text.push_str(&s);
				}
			}
			Piece::Bits(b) => {
				bits.append(&b);
				text = None;
			}
		}
	}
	match (text, bits.to_bytes(), bits.to_nibbles()) {
		(Some(text), _, _) => Joined::Text(text),
		(None, Some(bytes), _) => Joined::Bytes(bytes),
		(None, None, Some(nibbles)) => Joined::Nibbles(nibbles),
		(None, None, None) => Joined::Bits(bits),
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn aligned_strings_convert_between_widths() {
		let nibbles = NibbleVec::from_nibbles(&[0xa, 0x5]);
		let bits = BitVec::from(&nibbles);
		assert_eq!(
			bits,
			BitVec::from_bits(&[true, false, true, false, false, true, false, true])
		);
		assert_eq!(bits.to_bytes(), Some(vec![0xa5]));
		assert_eq!(bits.to_nibbles(), Some(nibbles));
		let half = BitVec::from(&NibbleVec::from_nibbles(&[0xa]));
		assert_eq!(half.to_bytes(), None);
		assert_eq!(BitVec::from_bits(&[true; 3]).to_nibbles(), None);
		let mut joined = BitVec::from_bits(&[true; 3]);
		joined.append(&BitVec::from_bits(&[false; 5]));
		assert_eq!(joined.to_bytes(), Some(vec![0xe0]));
	}

	#[test]
	fn bits_pack_into_octets() {
		const NINE: BitSlice<'static> = crate::bits!("101000001");
		assert_eq!(NINE.len(), 9);
		assert_eq!(
			NINE.iter().collect::<Vec<_>>(),
			[true, false, true, false, false, false, false, false, true]
		);
		assert!(crate::bits!("").is_empty());
		assert_eq!(crate::bits!("11111111").len(), 8);
		let string = BitVec::from(NINE);
		assert_eq!(string, BitVec::from_bits(&NINE.iter().collect::<Vec<_>>()));
		assert_eq!(string.as_bitslice(), NINE);
		assert_eq!(BitVec::from(crate::bits!("")), BitVec::default());
		let odd = NibbleVec::from_nibbles(&[0xa, 0x5, 0xf]);
		assert_eq!(odd.bytes(), [0xa5, 0xf0]);
		assert!(odd.remaining());
		assert_eq!(odd.iter().collect::<Vec<_>>(), [0xa, 0x5, 0xf]);
		assert_eq!(NibbleVec::new(vec![0xa5, 0xf1], true), None);
		assert_eq!(NibbleVec::from_nibbles(&[]), NibbleVec::default());
	}
}
