pub use pds_bytes_runtime::natives::{
	pds_bool, pds_f32be, pds_f32le, pds_f64be, pds_f64le, pds_i8, pds_i16le, pds_i32be, pds_i32le,
	pds_i64le, pds_u8, pds_u16be, pds_u16le, pds_u32le, pds_u64be, pds_u64le, pds_varu32,
	pds_varu64, pds_void,
};
pub use pds_bytes_runtime::protobuf::natives::{pds_bytes, pds_double, pds_int32 as pds_varint, pds_string};

pub mod view {
	pub use pds_bytes_runtime::protobuf::natives::view::pds_bytes;
}

pub mod pds_even {
	use crate::generated::{BytesResult, OddByte};
	use crate::pds::{Input, Output};

	pub type Ty = u8;

	pub fn serialize(_0: &Ty, output: &mut Output) -> BytesResult<()> {
		if _0 % 2 != 0 {
			return Err(OddByte { byte: *_0 }.into());
		}
		output.write(&[*_0]);
		Ok(())
	}

	pub fn deserialize(input: &mut Input) -> BytesResult<Ty> {
		let byte = input.read()?;
		if byte % 2 != 0 {
			return Err(OddByte { byte }.into());
		}
		Ok(byte)
	}

	pub fn size_of(_0: &Ty) -> usize {
		1
	}
}
