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
	pub use pds_bytes_runtime::protobuf::natives::{pds_bytes, pds_int32, pds_string};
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
		assert_eq!(input.needed(), 8);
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
}
