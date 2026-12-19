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
	pub use pds_bytes_runtime::natives::pds_void;
}


#[cfg(test)]
mod tests {
	use crate::generated::{rr, synthetic};
	use crate::generated::BitsError as Error;
	use crate::pds::bits::{Input, Output};

	const SYNTHETIC: [u8; 7] = [0xaa, 0xf2, 0xc7, 0xe6, 0x17, 0xfe, 0xab];

	#[test]
	fn si3_rest_octets_ignore_what_follows_in_their_octets() {
		let mut input = Input::new(&[0x2b, 0x2b, 0xff, 0xff, 0x42]);
		let v = rr::si3_rest_octets::deserialize(&mut input).unwrap();
		assert_eq!(v.gprs_indicator, None);
		assert_eq!(input.offset(), 32);
	}

	#[test]
	fn values_too_wide_for_their_bits_are_rejected() {
		let sample = synthetic::deserialize(&mut Input::new(&SYNTHETIC)).unwrap();
		let mut v = sample.clone();
		v.items[0] = 16;
		assert!(matches!(
			synthetic::serialize(&v, &mut Output::new()),
			Err(Error::ValueOutOfRange(_))
		));
		let mut v = sample;
		v.deltas.push(16);
		assert!(matches!(
			synthetic::serialize(&v, &mut Output::new()),
			Err(Error::ValueOutOfRange(_))
		));
	}

	#[test]
	fn fixed_bits_are_checked_and_shortfalls_are_hinted() {
		let mut input = Input::new(&[0b0010_0000]);
		assert!(matches!(
			synthetic::deserialize(&mut input),
			Err(Error::FixedBitsMismatch(_))
		));
		let mut input = Input::new(&SYNTHETIC[..3]);
		assert!(matches!(
			synthetic::deserialize(&mut input),
			Err(Error::Error(crate::pds::Error::NotEnoughData(_)))
		));
		assert_eq!(input.needed(), 27);
	}
}
