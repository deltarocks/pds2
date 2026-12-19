#![allow(
	non_camel_case_types,
	non_snake_case,
	dead_code,
	unused_imports,
	unused_variables,
	unused_parens,
	unused_mut,
	unreachable_patterns,
	clippy::all
)]

pub mod generated;
pub mod pds {
	pub use pds_bits_runtime as bits;
	pub use pds_bytes_runtime::*;
}
pub mod pds_native {
	pub use pds_bytes_runtime::natives::{pds_bool, pds_u8, pds_u16be, pds_void};
	pub use pds_bytes_runtime::protobuf::natives::pds_bytes;
}

#[cfg(test)]
mod tests {
	use crate::generated::{self as g, Frame};
	use crate::generated::BytesError as Error;
	use crate::pds::{Input, Output};

	const FRAME: &[u8] = &[0x07, 0xdb, 0xee, 0xfb, 0x2b, 0xa2, 0x46, 0x80, 0xca, 0xfe];

	fn encode(v: &Frame) -> Vec<u8> {
		let mut out = Output::new();
		g::frame::serialize(v, &mut out).unwrap();
		out.into_inner()
	}

	#[test]
	fn bits_and_bytes_cross_in_one_message() {
		let frame = g::frame_value::value();
		assert_eq!(encode(&frame), FRAME);
		assert_eq!(g::frame::size_of(&frame), FRAME.len());
		assert_eq!(g::frame_bytes::value(), FRAME);
		assert_eq!(g::frame_roundtrip::value(), frame);
		let mut input = Input::new(FRAME);
		assert_eq!(g::frame::deserialize(&mut input).unwrap(), frame);
		assert_eq!(input.remaining(), 0);
		assert_eq!(frame.rest.word, 0xbeef);
		assert_eq!(frame.packed.b, 0x1234);
	}

	#[test]
	fn same_named_items_of_two_files_both_generate() {
		use crate::generated::ns::{Foo, FooExtra};
		let both = g::Both {
			mine: Foo { a: 1 },
			theirs: g::Holder {
				foo: FooExtra { b: 0x0203 },
			},
		};
		let mut out = Output::new();
		g::both::serialize(&both, &mut out).unwrap();
		let bytes = out.into_inner();
		assert_eq!(bytes, [1, 2, 3]);
		let mut input = Input::new(&bytes);
		assert_eq!(g::both::deserialize(&mut input).unwrap(), both);
	}

	#[test]
	fn shortfalls_are_counted_in_the_outer_units() {
		let mut input = Input::new(&FRAME[..7]);
		assert!(matches!(
			g::frame::deserialize(&mut input),
			Err(Error::Error(crate::pds::Error::NotEnoughData(_)))
		));
		assert_eq!(input.needed(), 8);
		let mut input = Input::new(&FRAME[..3]);
		assert!(matches!(
			g::frame::deserialize(&mut input),
			Err(Error::Error(crate::pds::Error::NotEnoughData(_)))
		));
	}
}
