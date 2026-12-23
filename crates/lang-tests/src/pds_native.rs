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

pub trait KeyLength {
	fn length(&self, key: u8) -> usize;
}

impl KeyLength for &[u8] {
	fn length(&self, _key: u8) -> usize {
		0
	}
}

pub trait KeyMark {
	fn mark(&self) -> &[u8];
}

impl KeyMark for () {
	fn mark(&self) -> &[u8] {
		&[]
	}
}

pub mod pds_keyed {
	use super::{KeyLength, KeyMark};
	use crate::generated::BytesResult;
	use crate::pds::{Backing, Input, Output};

	pub type Ty = Vec<u8>;

	pub struct Args<'a> {
		pub key: &'a u8,
	}

	pub fn serialize<S: KeyMark>(_0: &Ty, output: &mut Output<S>) -> BytesResult<()> {
		let mark = output.sink().mark().to_vec();
		output.write(&mark);
		output.write(_0);
		Ok(())
	}

	pub fn deserialize<'i, B: Backing<'i, Slice = &'i [u8]> + KeyLength>(
		input: &mut Input<'i, B>,
		args: Args<'_>,
	) -> BytesResult<Ty> {
		Ok(input.u8_slice(input.backing().length(*args.key))?.to_vec())
	}

	pub fn size_of<S: KeyMark>(_0: &Ty, context: &mut S) -> usize {
		context.mark().len() + _0.len()
	}
}
