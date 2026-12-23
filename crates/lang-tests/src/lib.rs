#![allow(clippy::all)]

pub mod generated;
pub mod pds_native;
pub mod pds {
	pub use pds_bytes_runtime::*;
}

#[cfg(test)]
mod tests {
	use crate::generated;
	use crate::generated::BytesResult as Result;
	use crate::pds::{Input, Output};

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
	fn computed_fields_are_built_from_split_wire_fields() {
		use generated::legacy_slot as slot;
		let bytes = [35, 0, 2, 14, 0];
		let slot::Ty::Default(held) = roundtrip(slot::deserialize, slot::serialize, &bytes).unwrap()
		else {
			panic!("a held item");
		};
		assert_eq!((held.item.id, held.item.damage, held.count), (35, 14, 2));
		assert!(matches!(
			roundtrip(slot::deserialize, slot::serialize, &[255, 255]),
			Some(slot::Ty::Empty)
		));
		assert_eq!(slot::size_of(&slot::Ty::Default(held)), bytes.len());
	}

	#[test]
	fn packed_fields_split_into_parts() {
		use crate::pds::Error;
		use generated::{BytesError, packed_block as block};
		let mut v = roundtrip(block::deserialize, block::serialize, &[0xbe, 0x04]).unwrap();
		assert_eq!((v.block.id, v.block.metadata), (35, 14));
		for bytes in [&[0xff, 0xff, 0xff, 0xff, 0x0f][..], &[0x80, 0x80, 0x80, 0x01]] {
			assert!(matches!(
				block::deserialize(&mut Input::new(bytes)),
				Err(BytesError::Error(Error::VirtualFieldMismatch(_)))
			));
		}
		v.block.metadata = 17;
		assert!(matches!(
			block::serialize(&v, &mut Output::new()),
			Err(BytesError::Error(Error::VirtualFieldMismatch(_)))
		));
	}

	#[test]
	fn nominal_types_are_cast_from_other_encodings() {
		use generated::{flat_item::FlatItem, flat_slot as slot};
		let slot::Ty::Default(held) =
			roundtrip(slot::deserialize, slot::serialize, &[44, 1, 2]).unwrap()
		else {
			panic!("a held item");
		};
		assert_eq!((held.item, held.count), (FlatItem(300), 2));
	}

	#[test]
	fn values_the_wire_can_not_carry_are_rejected() {
		use crate::pds::Error;
		use generated::BytesError;
		use generated::{legacy_cooldown as cooldown, legacy_slot as slot};
		let mut v = roundtrip(cooldown::deserialize, cooldown::serialize, &[35, 0, 9]).unwrap();
		assert_eq!((v.item.id, v.item.damage, v.ticks), (35, 0, 9));
		v.item.damage = 14;
		assert!(matches!(
			cooldown::serialize(&v, &mut Output::new()),
			Err(BytesError::Error(Error::VirtualFieldMismatch(_)))
		));
		let mut held = slot::deserialize(&mut Input::new(&[35, 0, 2, 14, 0])).unwrap();
		if let slot::Ty::Default(held) = &mut held {
			held.item.id = -1;
		}
		assert!(matches!(
			slot::serialize(&held, &mut Output::new()),
			Err(BytesError::Error(Error::TagMismatch(_)))
		));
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
	fn thrown_errors_carry_their_fields() {
		use crate::generated::{BytesError, UnknownKind, kinded};
		let thrown = |bytes: &[u8]| match kinded::deserialize(&mut Input::new(bytes)) {
			Err(BytesError::UnknownKind(e)) => e,
			other => panic!("{other:?}"),
		};
		assert_eq!(thrown(&[7, 5]), UnknownKind { kind: 7 });
		assert_eq!(thrown(&[3, 5]), UnknownKind { kind: 3 });
		use crate::generated::statused;
		let status = |bytes: &[u8]| match statused::deserialize(&mut Input::new(bytes)) {
			Err(BytesError::UnknownKind(e)) => e.kind,
			other => panic!("{other:?}"),
		};
		assert_eq!((status(&[9]), status(&[0]), status(&[1, 5])), (9, 100, 200));
		assert_eq!(
			BytesError::from(UnknownKind { kind: 7 }).to_string(),
			"unknown kind 7"
		);
	}

	#[test]
	fn parent_errors_are_one_of_their_nested_errors() {
		use crate::generated::{KindErrors, OddByte, UnknownKind};
		let odd: KindErrors = OddByte { byte: 5 }.into();
		assert!(matches!(odd, KindErrors::OddByte(OddByte { byte: 5 })));
		let unknown = KindErrors::from(UnknownKind { kind: 7 });
		assert_eq!(unknown.to_string(), "unknown kind 7");
	}

	#[test]
	fn natives_throw_what_they_declare() {
		use crate::generated::{BytesError, evens};
		let read = |bytes: &[u8]| evens::deserialize(&mut Input::new(bytes));
		assert_eq!(read(&[4]).unwrap().first, 4);
		assert!(matches!(read(&[5]), Err(BytesError::OddByte(e)) if e.byte == 5));
		assert!(matches!(read(&[]), Err(BytesError::Error(crate::pds::Error::NotEnoughData(_)))));
	}

	#[test]
	fn recursion_fails_cleanly_past_stack_budget() {
		use crate::generated::BytesError as Error;
		use crate::pds::stack;
		use generated::tree as t;
		let mut deep = vec![1u8; 1 << 20];
		deep.push(0);
		let r = stack::budget(256 << 10, || t::deserialize(&mut Input::new(&deep)));
		assert!(matches!(r, Err(Error::Error(crate::pds::Error::TooDeep(_)))));
		let shallow = [1, 1, 1, 0];
		let r = stack::budget(256 << 10, || t::deserialize(&mut Input::new(&shallow)));
		assert!(r.is_ok());
	}

	#[test]
	fn views_throw_like_owned_values() {
		use generated::view::{named, named_value::NamedValue};
		use generated::{BytesError, UnknownKind};
		let bytes = [1, 2, b'h', b'i'];
		let parsed = named::deserialize(&mut Input::new(&bytes)).unwrap();
		let NamedValue::Text(text) = parsed.value else {
			panic!("expected text");
		};
		assert!(bytes.as_ptr_range().contains(&text.as_ptr()));
		let owned = generated::named::deserialize(&mut Input::new(&bytes)).unwrap();
		assert_eq!(named::view(&owned), parsed);
		for (bytes, kind) in [([9, 0], 9), ([3, 0], 3)] {
			match named::deserialize(&mut Input::new(&bytes)) {
				Err(BytesError::UnknownKind(e)) => assert_eq!(e, UnknownKind { kind }),
				other => panic!("expected a thrown error, got {other:?}"),
			}
		}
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
	fn large_variants_of_listed_enums_are_boxed() {
		use generated::person::Person;
		use generated::view;
		let bytes = [
			2, 1, b'a', 1, b'b', 4, 0, 1, 7, 2, 1, b'c', 1, b'd', 9, 1, b'e', 1, 0,
		];
		let crowd = roundtrip(
			generated::crowd::deserialize,
			generated::crowd::serialize,
			&bytes,
		)
		.unwrap();
		assert_eq!(generated::crowd::size_of(&crowd), bytes.len());
		let names: &Box<generated::PersonNames> = match &crowd.leader {
			Person::Names(names) => names,
			other => panic!("expected names, got {other:?}"),
		};
		assert_eq!((names.first.as_str(), names.last.as_str()), ("a", "b"));
		assert!(size_of::<Person>() < size_of::<generated::PersonNames>());

		let parsed = view::crowd::deserialize(&mut Input::new(&bytes)).unwrap();
		assert_eq!(view::crowd::view(&crowd), parsed);
		let mut out = Output::new();
		view::crowd::serialize(&parsed, &mut out).unwrap();
		assert_eq!(out.into_inner(), bytes);

		let mut bytes = vec![1];
		bytes.extend([7; 48]);
		bytes.extend([1, 0]);
		let mut grid =
			roundtrip(generated::grid::deserialize, generated::grid::serialize, &bytes).unwrap();
		let expected = grid.clone();
		assert_eq!(view::grid::into_view(&mut grid), expected);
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
		t::deserialize_extend_bytes(&mut Input::new(&[0x0a, 0x02, 0x10, 0x08]), &mut merged).unwrap();
		assert_eq!((merged.root.id, merged.root.tag), (3, 8));
	}

	#[test]
	fn fixed_size_arrays_lower_to_arrays_and_boxed_arrays() {
		use generated::{BigFixedArrays, FixedArrays, big_fixed_arrays, fixed_arrays, view};
		let sample = FixedArrays {
			raw: [1, 2, 3, 4],
			signed: [-1, 0, 127, -128],
			be16: [0x0102, 0x0304, 0xabcd],
			le16: [0x0102, 0x0304, 0x0506, 0xabcd],
			empty: [],
			nested: [[1, 2, 3], [4, 5, 0x1234]],
		};
		let mut out = Output::new();
		fixed_arrays::serialize(&sample, &mut out).unwrap();
		let wire = out.into_inner();
		assert_eq!(fixed_arrays::size_of(&sample), wire.len());
		let v = view::fixed_arrays::deserialize(&mut Input::new(&wire)).unwrap();
		let _: &[u8; 4] = v.raw;
		let _: &[i8; 4] = v.signed;
		let _: [u16; 3] = v.be16;
		let _: [[u16; 3]; 2] = v.nested;
		assert_eq!(v, view::fixed_arrays::view(&sample));

		let big = BigFixedArrays {
			raw: Box::new(std::array::from_fn(|i| i as u8)),
			le16: Box::new(std::array::from_fn(|i| (i as u16) * 0x0101)),
		};
		let mut out = Output::new();
		big_fixed_arrays::serialize(&big, &mut out).unwrap();
		let wire = out.into_inner();
		assert_eq!(wire.len(), 130 + 129 * 2);
		assert_eq!(big_fixed_arrays::size_of(&big), wire.len());
		let decoded = big_fixed_arrays::deserialize(&mut Input::new(&wire)).unwrap();
		assert_eq!(decoded, big);
		let big_view = view::big_fixed_arrays::deserialize(&mut Input::new(&wire)).unwrap();
		let _: &[u8; 130] = big_view.raw;
		let _: &Box<[u16; 129]> = &big_view.le16;
		assert_eq!(big_view, view::big_fixed_arrays::view(&big));
	}

	#[test]
	fn natives_read_what_their_input_carries() {
		use crate::pds::Backing;
		use crate::pds_native::KeyLength;

		struct Lengths<'i>(&'i [u8], usize);
		impl<'i> Backing<'i> for Lengths<'i> {
			type Slice = &'i [u8];
			fn bytes(&self) -> &[u8] {
				self.0
			}
			fn slice(&self, start: usize, end: usize) -> &'i [u8] {
				&self.0[start..end]
			}
			fn of(&self, slice: &'i [u8]) -> Self {
				Self(slice, self.1)
			}
		}
		impl KeyLength for Lengths<'_> {
			fn length(&self, _key: u8) -> usize {
				self.1
			}
		}

		let bytes = [1, b'a', 2, 7, 8, 9, 0, 1, 2, 5, 6];
		let mut input = Input::over(Lengths(&bytes, 2));
		let owned = generated::keyring::deserialize(&mut input).unwrap();
		assert_eq!(input.remaining(), 0);
		assert_eq!((owned.name.as_str(), &owned.rest[..]), ("a", &[5, 6][..]));
		let mut out = Output::new();
		generated::keyring::serialize(&owned, &mut out).unwrap();
		assert_eq!(out.as_slice(), bytes);

		let view = generated::view::keyring::deserialize(&mut Input::over(Lengths(&bytes, 2))).unwrap();
		assert_eq!((view.name, view.rest), ("a", &[5, 6][..]));

		let mut short = Input::over(Lengths(&bytes[..8], 2));
		assert!(generated::keyring::deserialize(&mut short).is_err());
		assert_eq!(short.needed(), 9);

		generated::keyring::deserialize(&mut Input::new(&[0, 1, 7, 5])).unwrap();
	}

	#[test]
	fn natives_write_what_their_output_carries() {
		use crate::pds_native::KeyMark;

		struct Marks(&'static [u8]);
		impl KeyMark for Marks {
			fn mark(&self) -> &[u8] {
				self.0
			}
		}

		let bytes = [1, b'a', 1, 0, 0, 1, 5];
		let owned = generated::keyring::deserialize(&mut Input::new(&bytes)).unwrap();
		let mut plain = Output::with_sink(Marks(&[4]));
		generated::keyring::serialize(&owned, &mut plain).unwrap();
		assert_eq!(plain.as_slice(), bytes);

		let bytes = [0, 1, 7, 5];
		let owned = generated::keyring::deserialize(&mut Input::new(&bytes)).unwrap();
		let mut marked = Output::with_sink(Marks(&[4, 4]));
		generated::keyring::serialize(&owned, &mut marked).unwrap();
		assert_eq!(marked.as_slice(), [0, 1, 7, 4, 4, 5]);
		assert_eq!(generated::keyring::size_of(&owned, &mut Marks(&[4, 4])), 6);
		assert_eq!(generated::keyring::size_of(&owned, &mut ()), 4);

		let view = generated::view::keyring::deserialize(&mut Input::new(&bytes)).unwrap();
		let mut marked = Output::with_sink(Marks(&[4]));
		generated::view::keyring::serialize(&view, &mut marked).unwrap();
		assert_eq!(marked.as_slice(), [0, 1, 7, 4, 5]);
	}

	#[test]
	fn a_loop_has_no_more_entries_than_keys() {
		fn check<T: Clone + std::fmt::Debug>(
			keys: usize,
			end: u8,
			decode: fn(&mut Input) -> crate::generated::BytesResult<Vec<T>>,
			encode: fn(&Vec<T>, &mut Output) -> crate::generated::BytesResult<()>,
		) {
			let wire = |entries: usize| {
				let mut bytes = [1, 9].repeat(entries);
				bytes.push(end);
				bytes
			};
			let full = wire(keys);
			let mut list = decode(&mut Input::new(&full)).unwrap();
			assert_eq!(list.len(), keys);
			let mut out = Output::new();
			encode(&list, &mut out).unwrap();
			assert_eq!(out.into_inner(), full);
			let error = decode(&mut Input::new(&wire(keys + 1))).unwrap_err();
			assert!(format!("{error:?}").contains("InvalidLength"));
			list.push(list[0].clone());
			assert!(encode(&list, &mut Output::new()).is_err());
		}
		use crate::generated::{keyed_loop, packed_key_loop, r#loop};
		check(255, 255, keyed_loop::deserialize, keyed_loop::serialize);
		check(32, 127, packed_key_loop::deserialize, packed_key_loop::serialize);
		let unkeyed = [vec![1; 1000], vec![255]].concat();
		assert_eq!(r#loop::deserialize(&mut Input::new(&unkeyed)).unwrap().len(), 1000);
	}
}
