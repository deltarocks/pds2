#![allow(clippy::all)]

pub mod generated {
	include!(concat!(env!("OUT_DIR"), "/mixed/mod.rs"));
}
pub mod pds {
	pub use pds_bits_runtime as bits;
	pub use pds_bytes_runtime::*;
}
pub mod pds_native {
	pub use pds_bytes_runtime::natives::*;
	pub use pds_bytes_runtime::natives::pds_varu32 as pds_varint;
	pub use pds_bytes_runtime::protobuf::natives::{pds_bytes, pds_float, pds_int32, pds_sint64, pds_string};
	pub mod view {
		pub use pds_bytes_runtime::protobuf::natives::view::{pds_bytes, pds_string};
	}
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
		assert_eq!(input.needed(), 10);
		let mut input = Input::new(&FRAME[..3]);
		assert!(matches!(
			g::frame::deserialize(&mut input),
			Err(Error::Error(crate::pds::Error::NotEnoughData(_)))
		));
	}

	fn sender(name: &str) -> g::Sender {
		g::Sender {
			name: name.to_owned(),
			rank: 7,
		}
	}

	#[test]
	fn estimates_of_flat_messages_are_their_sizes() {
		for body in [
			g::MessageBody::Text("hello".to_owned()),
			g::MessageBody::Moved(g::MessageBodyMoved { x: 1, y: 2 }),
			g::MessageBody::Left,
		] {
			for reply in [None, Some(sender("someone"))] {
				let message = g::Message {
					from: sender(&"long".repeat(40)),
					body: body.clone(),
					reply,
					seen: vec![1, 2, 3],
					end: 9,
				};
				let mut out = Output::new();
				g::message::serialize(&message, &mut out).unwrap();
				let bytes = out.into_inner();
				assert_eq!(g::message::estimate_bytes(&message), bytes.len());
				assert_eq!(bytes.capacity(), bytes.len());
				assert_eq!(g::message::deserialize(&mut Input::new(&bytes)).unwrap(), message);
			}
		}
	}

	#[test]
	fn recursive_types_are_written_without_an_estimate() {
		let tree = (0..100).fold(None, |next: Option<Box<g::Tree>>, _| {
			Some(Box::new(g::Tree {
				name: "leaf".to_owned(),
				next,
			}))
		});
		let tree = tree.unwrap();
		let mut out = Output::new();
		g::tree::serialize(&tree, &mut out).unwrap();
		let bytes = out.into_inner();
		assert_eq!(bytes.len(), 100 * 6);
		assert_eq!(g::tree::deserialize(&mut Input::new(&bytes)).unwrap(), *tree);
	}

	#[test]
	fn views_of_messages_borrow_what_owned_ones_copy() {
		use crate::generated::view::viewed as view;
		use crate::generated::viewed as owned;
		let data = b"\x0a\x02hi\x12\x01a\x12\x01b\x2a\x03\x0a\x01n\x1a\x01t\x2a\x02\x10\x05\x30\x07";
		let value = owned::deserialize(&mut Input::new(data)).unwrap();
		let viewed = view::deserialize(&mut Input::new(data)).unwrap();
		assert_eq!(viewed, view::view(&value));
		assert_eq!(viewed.value, Some(view::Value::Text("t")));
		assert_eq!(viewed.inner.as_ref().map(|i| (i.note, i.x)), Some(("n", 5)));
		assert!(data.as_ptr_range().contains(&viewed.name.as_ptr()));
		let (mut a, mut b) = (Output::new(), Output::new());
		owned::serialize(&value, &mut a).unwrap();
		view::serialize(&viewed, &mut b).unwrap();
		assert_eq!(view::size_of(&viewed), b.len());
		assert_eq!(a.into_inner(), b.into_inner());
		let missing = view::deserialize(&mut Input::new(&data[..data.len() - 2]));
		assert!(missing.is_err());
	}

	#[test]
	fn packed_varints_round_trip_and_join_with_single_ones() {
		use crate::generated::{Color, Packed, packed};
		let value = Packed {
			ints: vec![0, 1, 127, 128, 300, -1, i32::MAX, i32::MIN, 5, 6, 7, 8, 9, 10, 11, 12],
			deltas: vec![0, -1, 63, -64, 64, i64::MAX, i64::MIN],
			colors: vec![Color::Red, Color::Blue, Color::Unknown(7), Color::None],
		};
		let mut out = Output::new();
		packed::serialize(&value, &mut out).unwrap();
		let data = out.into_inner();
		assert_eq!(packed::size_of(&value), data.len());
		assert_eq!(packed::deserialize(&mut Input::new(&data)).unwrap(), value);

		let data = [0x08, 0x05, 0x0a, 0x03, 0x01, 0xac, 0x02, 0x0a, 0x00, 0x08, 0x07];
		let read = packed::deserialize(&mut Input::new(&data)).unwrap();
		assert_eq!(read.ints, [5, 1, 300, 7]);

		let cut = [0x0a, 0x02, 0x01, 0xac, 0x02];
		assert!(packed::deserialize(&mut Input::new(&cut)).is_err());
	}

	#[test]
	fn records_of_scalars_are_written_as_their_fields() {
		use crate::generated::{BlockPos, EntityId, Masked, MaskedPair, Moved, Pair, Vector, masked, moved};
		let value = Moved {
			id: EntityId(0x0102_0304),
			to: Vector { x: 1.0, y: -2.5, z: 1e300 },
			flying: true,
			block: BlockPos { x: 300, y: 7 },
			speed: -2,
		};
		let mut want = vec![1, 2, 3, 4];
		for v in [1.0_f64, -2.5, 1e300] {
			want.extend(v.to_be_bytes());
		}
		want.extend([1, 0xac, 0x02, 7, 0xff, 0xfe]);
		let mut out = Output::new();
		moved::serialize(&value, &mut out).unwrap();
		let data = out.into_inner();
		assert_eq!(data, want);
		assert_eq!(moved::size_of(&value), data.len());
		assert_eq!(moved::deserialize(&mut Input::new(&data)).unwrap(), value);
		for cut in 0..data.len() {
			assert!(moved::deserialize(&mut Input::new(&data[..cut])).is_err());
		}

		let value = Masked {
			inner: MaskedPair {
				head: 5,
				pair: Pair { a: 0xbeef, b: 0x1234 },
				tail: 0x15,
			},
		};
		let mut out = Output::new();
		masked::serialize(&value, &mut out).unwrap();
		let data = out.into_inner();
		assert_eq!(data, [0xb7, 0xdd, 0xe2, 0x46, 0x95]);
		assert_eq!(masked::deserialize(&mut Input::new(&data)).unwrap(), value);
	}

	#[test]
	fn fields_are_read_in_any_order() {
		use crate::generated::{Spot, Track, track};
		let spot = |x, lit, heat| Spot { x, lit, heat };
		let value = Track {
			spots: vec![spot(1, 1, 0.5), spot(0, 0, 0.0), spot(-1, 0, 0.0)],
			last: Some(spot(300, 1, 0.0)),
			name: "n".to_owned(),
		};
		let mut out = Output::new();
		track::serialize(&value, &mut out).unwrap();
		let data = out.into_inner();
		assert_eq!(track::size_of(&value), data.len());
		assert_eq!(track::deserialize(&mut Input::new(&data)).unwrap(), value);

		let shuffled = b"\x1a\x01n\x12\x03\x08\xac\x02\x0a\x09\x1d\x00\x00\x00\x3f\x10\x02\x08\x01\x38\x05\x0a\x00\x12\x02\x10\x02\x0a\x0b\x08\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01";
		assert_eq!(track::deserialize(&mut Input::new(shuffled)).unwrap(), value);
	}

	#[test]
	fn values_of_a_fixed_size_are_written_together() {
		use crate::generated::{Cell, EntityId, Marks, Masked, MaskedPair, Mode, Pair, Sprite, sprite};
		let marks = |bold, hidden, last| Marks { bold, hidden, last };
		let pair = |a, b| Pair { a, b };
		let value = Sprite {
			id: EntityId(7),
			cell: Cell { x: -1, z: 5, y: -2048 },
			marks: marks(true, false, true),
			speed: [1, -2, 300],
			masked: Masked {
				inner: MaskedPair { head: 5, pair: pair(0xbeef, 0x1234), tail: 0x15 },
			},
			mode: Mode::Fly,
			pairs: [pair(1, 2), pair(3, 4)],
			trail: vec![pair(5, 6), pair(7, 8), pair(9, 10)],
			board: Box::new(std::array::from_fn(|i| pair(i as u16, 1))),
			tail: marks(false, true, false),
		};
		let mut want = vec![0, 0, 0, 7, 0xff, 0xff, 0xff, 0xc0, 0, 0, 0x58, 0, 5];
		want.extend([0, 1, 0xff, 0xfe, 1, 0x2c, 0xb7, 0xdd, 0xe2, 0x46, 0x95, 3]);
		want.extend([0, 1, 0, 2, 0, 3, 0, 4, 3, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10]);
		want.extend((0..130).flat_map(|i| [0, i, 0, 1]));
		want.push(2);
		let mut out = Output::new();
		sprite::serialize(&value, &mut out).unwrap();
		let data = out.into_inner();
		assert_eq!(data, want);
		assert_eq!(sprite::size_of(&value), data.len());
		assert_eq!(sprite::deserialize(&mut Input::new(&data)).unwrap(), value);
		for cut in 0..data.len() {
			assert!(sprite::deserialize(&mut Input::new(&data[..cut])).is_err());
		}
		let mut unknown = data.clone();
		unknown[24] = 1;
		assert!(sprite::deserialize(&mut Input::new(&unknown)).is_err());

		let mut wide = value.clone();
		wide.cell.y = 2048;
		assert!(sprite::serialize(&wide, &mut Output::new()).is_err());
	}
}
