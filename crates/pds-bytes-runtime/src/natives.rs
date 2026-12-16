use crate::{Input, Output, Result};

macro_rules! int_native {
	($name:ident, $ty:ty) => {
		pub mod $name {
			use super::*;
			pub type Ty = $ty;
			pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
				output.write(&_0.to_be_bytes());
				Ok(())
			}
			pub fn deserialize(input: &mut Input) -> Result<Ty> {
				Ok(<$ty>::from_be_bytes(input.exact()?))
			}
			pub fn size_of(_0: &Ty) -> usize {
				std::mem::size_of::<$ty>()
			}
		}
	};
}

int_native!(pds_u8, u8);
int_native!(pds_u16, u16);
int_native!(pds_u32, u32);
int_native!(pds_u64, u64);
int_native!(pds_i8, i8);
int_native!(pds_i16, i16);
int_native!(pds_i32, i32);
int_native!(pds_i64, i64);
int_native!(pds_f32, f32);
int_native!(pds_f64, f64);

pub mod pds_bool {
	use super::*;
	pub type Ty = bool;
	pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
		output.write(&[*_0 as u8]);
		Ok(())
	}
	pub fn deserialize(input: &mut Input) -> Result<Ty> {
		Ok(input.read()? != 0)
	}
	pub fn size_of(_0: &Ty) -> usize {
		1
	}
}

pub mod pds_void {
	use super::*;
	pub type Ty = ();
	pub fn serialize<O>(_0: &Ty, _output: &mut O) -> Result<()> {
		Ok(())
	}
	pub fn deserialize<I>(_input: &mut I) -> Result<Ty> {
		Ok(())
	}
	pub fn size_of(_0: &Ty) -> usize {
		0
	}
}

pub mod pds_varu32 {
	use super::*;
	use crate::Error;
	use crate::protobuf::{read_varint, varint_size, write_varint};
	pub type Ty = u32;
	pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
		write_varint(output, u64::from(*_0));
		Ok(())
	}
	pub fn deserialize(input: &mut Input) -> Result<Ty> {
		u32::try_from(read_varint(input)?).map_err(|_| Error::TooLargeInteger)
	}
	pub fn size_of(_0: &Ty) -> usize {
		varint_size(u64::from(*_0))
	}
}

pub mod pds_varu64 {
	use super::*;
	use crate::protobuf::{read_varint, varint_size, write_varint};
	pub type Ty = u64;
	pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
		write_varint(output, *_0);
		Ok(())
	}
	pub fn deserialize(input: &mut Input) -> Result<Ty> {
		read_varint(input)
	}
	pub fn size_of(_0: &Ty) -> usize {
		varint_size(*_0)
	}
}

pub mod pds_vari32 {
	use super::*;
	use crate::Error;
	use crate::protobuf::{read_varint, varint_size, write_varint};
	pub type Ty = i32;
	fn encode(v: i32) -> u64 {
		u64::from(((v << 1) ^ (v >> 31)) as u32)
	}
	pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
		write_varint(output, encode(*_0));
		Ok(())
	}
	pub fn deserialize(input: &mut Input) -> Result<Ty> {
		let v = u32::try_from(read_varint(input)?).map_err(|_| Error::TooLargeInteger)?;
		Ok(((v >> 1) as i32) ^ -((v & 1) as i32))
	}
	pub fn size_of(_0: &Ty) -> usize {
		varint_size(encode(*_0))
	}
}

pub mod pds_vari64 {
	use super::*;
	use crate::protobuf::{read_varint, varint_size, write_varint};
	pub type Ty = i64;
	fn encode(v: i64) -> u64 {
		((v << 1) ^ (v >> 63)) as u64
	}
	pub fn serialize(_0: &Ty, output: &mut Output) -> Result<()> {
		write_varint(output, encode(*_0));
		Ok(())
	}
	pub fn deserialize(input: &mut Input) -> Result<Ty> {
		let v = read_varint(input)?;
		Ok(((v >> 1) as i64) ^ -((v & 1) as i64))
	}
	pub fn size_of(_0: &Ty) -> usize {
		varint_size(encode(*_0))
	}
}
