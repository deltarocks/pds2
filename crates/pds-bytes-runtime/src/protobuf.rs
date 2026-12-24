use crate::{Backing, Error, FixedScalar, Input, Output, Result};

pub const VARINT: u8 = 0;
pub const I64: u8 = 1;
pub const LEN: u8 = 2;
pub const I32: u8 = 5;

#[inline]
pub fn read_varint<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<u64> {
	input.varint()
}

pub fn write_varint<S>(output: &mut Output<S>, mut v: u64) {
	let mut buf = [0u8; 10];
	let mut i = 0;
	while v >= 0x80 {
		buf[i] = (v as u8) | 0x80;
		v >>= 7;
		i += 1;
	}
	buf[i] = v as u8;
	output.write(&buf[..=i]);
}

pub fn varint_size(v: u64) -> usize {
	(64 - (v | 1).leading_zeros() as usize).div_ceil(7)
}

pub fn read_key<'i, B: Backing<'i>>(input: &Input<'i, B>) -> Result<(u32, u8)> {
	let key = read_varint(input)?;
	match u32::try_from(key) {
		Ok(key) if key >> 3 != 0 => Ok((key >> 3, (key & 7) as u8)),
		_ => Err(Error::InvalidFieldNumber(crate::InvalidFieldNumber {})),
	}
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

pub fn reserve_varints<'i, T, B: Backing<'i>>(input: &Input<'i, B>, out: &mut Vec<T>) {
	let at = input.offset();
	out.reserve_exact(input.rest().iter().filter(|b| **b < 0x80).count());
	input.rewind(at);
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
					let decode: fn(u64) -> Ty = $decode;
					Ok(decode(read_varint(input)?))
				}
				fn encode(v: Ty) -> u64 {
					let encode: fn(Ty) -> u64 = $encode;
					encode(v)
				}
				pub fn serialize<S>(_0: &Ty, output: &mut Output<S>) -> Result<()> {
					write_varint(output, encode(*_0));
					Ok(())
				}
				pub fn size_of(_0: &Ty) -> usize {
					varint_size(encode(*_0))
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
