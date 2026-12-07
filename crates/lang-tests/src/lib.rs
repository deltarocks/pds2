#![allow(
	non_camel_case_types,
	non_snake_case,
	dead_code,
	unused_imports,
	unused_variables,
	unused_parens,
	unreachable_patterns,
	clippy::all
)]

pub mod generated;
pub mod pds_native;
pub mod pds {
	pub use pds_bytes_runtime::*;
}

#[cfg(test)]
mod tests {
	use crate::generated;
	use crate::pds::{Input, Output, Result};

	fn roundtrip<T>(
		de: fn(&mut Input) -> Result<T>,
		ser: fn(&T, &mut Output) -> Result<()>,
		bytes: &[u8],
	) -> Option<T> {
		let mut input = Input::new(bytes);
		let v = de(&mut input).ok()?;
		assert_eq!(input.offset(), bytes.len(), "{bytes:?} not fully consumed");
		let mut out = Output::new();
		ser(&v, &mut out).unwrap();
		assert_eq!(out.into_inner(), bytes);
		Some(v)
	}

	#[test]
	fn types_live_beside_their_codec_modules() {
		let v: generated::Counted =
			generated::counted::deserialize(&mut Input::new(&[3, 7, 8])).unwrap();
		assert!(format!("{v:?}").starts_with("Counted {"), "{v:?}");
		let _: generated::counted::Ty = v;
	}

	#[test]
	fn explicit_cast_widens_before_multiplying() {
		use generated::widened as t;
		let mut bytes = vec![200];
		bytes.extend((0..800).map(|i| i as u8));
		let v = roundtrip(t::deserialize, t::serialize, &bytes).unwrap();
		assert_eq!(v.items.len(), 400);
	}

	#[test]
	fn functions_inline_like_written_expressions() {
		use generated::scaled as t;
		let mut bytes = vec![200];
		bytes.extend((0..800).map(|i| i as u8));
		let v = roundtrip(t::deserialize, t::serialize, &bytes).unwrap();
		assert_eq!(v.items.len(), 400);
	}

	#[test]
	fn recursion_fails_cleanly_past_stack_budget() {
		use crate::pds::{Error, stack};
		use generated::tree as t;
		let mut deep = vec![1u8; 1 << 20];
		deep.push(0);
		let r = stack::budget(256 << 10, || t::deserialize(&mut Input::new(&deep)));
		assert!(matches!(r, Err(Error::TooDeep)));
		let shallow = [1, 1, 1, 0];
		let r = stack::budget(256 << 10, || t::deserialize(&mut Input::new(&shallow)));
		assert!(r.is_ok());
	}

	#[test]
	fn views_borrow_from_input_and_from_owned_values() {
		use generated::view;
		let owned = generated::sample_blob::value();
		let bytes = generated::encoded_blob::value();
		let range = bytes.as_ptr_range();
		let parsed = view::blob::deserialize(&mut Input::new(&bytes)).unwrap();
		assert_eq!(parsed.name, "pds");
		assert!(range.contains(&parsed.name.as_ptr()));
		assert!(range.contains(&parsed.raw.as_ptr()));
		let adapted = view::blob::view(&owned);
		assert_eq!(adapted.name.as_ptr(), owned.name.as_ptr());
		assert_eq!(adapted, parsed);
		let mut out = Output::new();
		view::blob::serialize(&adapted, &mut out).unwrap();
		assert_eq!(out.into_inner(), bytes);
		assert_eq!(view::blob::size_of(&parsed), bytes.len());
	}

	#[test]
	fn into_view_borrows_leaves_and_takes_the_rest() {
		use generated::view;
		let blob = generated::sample_blob::value();
		assert_eq!(view::blob::view(&blob).name.as_ptr(), blob.name.as_ptr());

		let mut tree = generated::tree::deserialize(&mut Input::new(&[2, 0, 1, 0])).unwrap();
		let children = tree.children.as_ptr();
		let taken = view::tree::into_view(&mut tree);
		assert_eq!(taken.children.as_ptr(), children);
		assert_eq!(taken.children.len(), 2);
		assert!(tree.children.is_empty());
	}

	#[test]
	fn views_keep_unborrowable_fields_owned() {
		use generated::view;
		let sample = generated::sample_blob::value();
		let blob = view::blob::view(&sample);
		let n: u8 = blob.n;
		assert_eq!(n, 3);
	}

	#[test]
	fn chained_constants_construct_schema_values() {
		use generated::sample_flags as flags;
		let mut out = Output::new();
		flags::serialize(&flags::value(), &mut out).unwrap();
		assert_eq!(out.into_inner(), [1, 0, 1]);
	}

	#[test]
	fn def_derives_extend_generated_ones() {
		fn copy_eq<T: Copy + Eq>(v: T) -> (T, T) {
			(v, v)
		}
		let (a, b) = copy_eq(generated::Kind::B(3));
		assert_eq!(a, b);
	}

	#[test]
	fn protobuf_doubles_keep_negative_zero() {
		use generated::branch as t;
		let zeros = t::deserialize(&mut Input::new(&[0x0a, 0x02, 0x08, 0x01])).unwrap();
		let negative = generated::Branch {
			weight: -0.0,
			..zeros
		};
		let mut out = Output::new();
		t::serialize(&negative, &mut out).unwrap();
		let bytes = out.into_inner();
		assert_eq!(bytes.len(), 4 + 9);
		assert!(
			t::deserialize(&mut Input::new(&bytes))
				.unwrap()
				.weight
				.is_sign_negative()
		);
	}

	#[test]
	fn protobuf_messages_extend_decoded_values() {
		use generated::branch as t;
		let split = [
			0x0a, 0x02, 0x10, 0x04, 0x0a, 0x02, 0x08, 0x03, 0x12, 0x02, 0x10, 0x07, 0x12, 0x02,
			0x08, 0x09, 0x38, 0x05, 0x32, 0x02, 0x10, 0x01, 0x32, 0x02, 0x08, 0x02,
		];
		let mut merged = t::deserialize(&mut Input::new(&split)).unwrap();
		t::deserialize_extend(&mut Input::new(&[0x0a, 0x02, 0x10, 0x08]), &mut merged).unwrap();
		assert_eq!((merged.root.id, merged.root.tag), (3, 8));
	}
}
