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
pub mod generated_ber;
pub mod pds {
	pub use pds_bytes_runtime::*;
}

#[cfg(test)]
mod tests {
	use crate::generated::x509::{self, Name, Time};
	use crate::generated::{self as g, Color, Pick, Record};
	use crate::generated_ber as b;
	use crate::pds::asn1::{self, BitString};
	use crate::pds::{Input, Output, Result, stack};

	const CERT: &[u8] = include_bytes!("../x509.der");

	fn decode<T>(de: fn(&mut Input) -> Result<T>, bytes: &[u8]) -> Result<T> {
		let mut input = Input::new(bytes);
		let v = de(&mut input)?;
		assert_eq!(input.remaining(), 0, "{bytes:02x?} not fully consumed");
		Ok(v)
	}

	fn encode<T>(ser: fn(&T, &mut Output) -> Result<()>, size: fn(&T) -> usize, v: &T) -> Vec<u8> {
		let mut out = Output::new();
		ser(v, &mut out).unwrap();
		let bytes = out.into_inner();
		assert_eq!(bytes.len(), size(v));
		bytes
	}

	#[test]
	fn certificates_reencode_byte_for_byte() {
		let cert = decode(x509::certificate::deserialize, CERT).unwrap();
		assert_eq!(
			encode(
				x509::certificate::serialize,
				x509::certificate::size_of,
				&cert
			),
			CERT
		);
		let tbs = &cert.tbs_certificate;
		assert_eq!(tbs.version, 2);
		assert_eq!(tbs.serial_number.len(), 20);
		assert_eq!(tbs.signature.algorithm.to_string(), "1.2.840.10045.4.3.2");
		assert_eq!(tbs.signature.parameters, None);
		let Name::RdnSequence(subject) = &tbs.subject;
		assert_eq!(subject[2][0].attribute_type.to_string(), "2.5.4.3");
		assert_eq!(subject[2][0].attribute_value, b"\x0c\x11pds2 asn1 fixture");
		assert!(matches!(&tbs.validity.not_after, Time::UtcTime(t) if t.len() == 13));
		let key = &tbs.subject_public_key_info;
		assert_eq!(key.algorithm.algorithm.to_string(), "1.2.840.10045.2.1");
		assert_eq!(
			key.algorithm.parameters.as_deref(),
			Some(&b"\x06\x08\x2a\x86\x48\xce\x3d\x03\x01\x07"[..])
		);
		assert_eq!(
			(
				key.subject_public_key.len(),
				key.subject_public_key.bytes()[0]
			),
			(520, 0x04)
		);
		let extensions: Vec<(String, bool)> = tbs
			.extensions
			.iter()
			.flatten()
			.map(|e| (e.extn_id.to_string(), e.critical))
			.collect();
		assert_eq!(
			extensions,
			[
				("2.5.29.14".to_owned(), false),
				("2.5.29.35".to_owned(), false),
				("2.5.29.19".to_owned(), true)
			]
		);
	}

	#[test]
	fn generated_code_writes_what_the_compile_time_encoder_writes() {
		let kitchen = g::kitchen_fixture::value();
		let der = g::kitchen_der::value();
		assert_eq!(
			encode(g::kitchen::serialize, g::kitchen::size_of, &kitchen),
			der
		);
		assert_eq!(
			&der[..24],
			b"\x30\x68\x01\x01\xff\x02\x01\xfe\x05\x00\x13\x02Hi\x1e\x02\x00\xe9\x12\x0412 3"
		);
		let back = decode(g::kitchen::deserialize, &der).unwrap();
		assert_eq!(
			back.records.iter().map(|r| r.id).collect::<Vec<_>>(),
			[1, 2]
		);
		assert_eq!(back.records[1].color, Color::Blue);
		assert_eq!(back.pick, kitchen.pick);
		assert_eq!(back.example.to_string(), "2.999.3");
		assert!(der.windows(5).any(|w| w == b"\x06\x03\x88\x37\x03"));
		assert_eq!(back.trailer.as_deref(), Some(&b"\x05\x00"[..]));
		let roundtrip = g::kitchen_roundtrip::value();
		let bytes = encode(g::kitchen::serialize, g::kitchen::size_of, &roundtrip);
		assert_eq!(decode(g::kitchen::deserialize, &bytes).unwrap(), roundtrip);
	}

	#[test]
	fn sets_are_written_in_tag_order_without_defaults() {
		let fixture = g::record_fixture::value();
		assert_eq!(
			(fixture.id, fixture.color, fixture.label.as_deref()),
			(5, Color::Green, None)
		);
		assert_eq!(fixture.flags, BitString::new(vec![0xa0], 1).unwrap());
		let record = Record {
			flags: BitString::from_bits(&[]),
			color: Color::Red,
			label: Some("a".to_owned()),
			id: 1,
		};
		assert_eq!(
			encode(g::record::serialize, g::record::size_of, &record),
			b"\x31\x0c\x80\x01\x01\x81\x01a\x82\x01\x00\x83\x01\x00"
		);
		let green = Record {
			color: Color::Green,
			..record
		};
		assert_eq!(
			encode(g::record::serialize, g::record::size_of, &green),
			b"\x31\x09\x80\x01\x01\x81\x01a\x83\x01\x00"
		);
	}

	#[test]
	fn choices_dispatch_on_tags_and_recurse() {
		let deep = decode(g::pick::deserialize, b"\xa1\x08\xa1\x06\x80\x04deep").unwrap();
		let expected = Pick::Nested(Box::new(Pick::Nested(Box::new(Pick::Text(
			"deep".to_owned(),
		)))));
		assert_eq!(deep, expected);
		assert_eq!(
			decode(g::pick::deserialize, b"\x02\x01\x07").unwrap(),
			Pick::Number(7)
		);
		assert!(decode(g::pick::deserialize, b"\x04\x00").is_err());
		assert!(decode(g::pick::deserialize, b"\xa1\x04\x80\x01x\x00").is_err());
	}

	#[test]
	fn der_decoders_reject_ber_only_forms() {
		assert!(decode(g::boolean::deserialize, b"\x01\x01\xff").unwrap());
		assert!(decode(g::boolean::deserialize, b"\x01\x01\x01").is_err());
		assert!(decode(g::octet_string::deserialize, b"\x04\x81\x01a").is_err());
		assert!(decode(g::octet_string::deserialize, b"\x24\x80\x04\x01a\x00\x00").is_err());
		assert!(decode(g::bit_string::deserialize, b"\x03\x02\x01\xa1").is_err());
		assert!(decode(g::integer::deserialize, b"\x02\x02\x00\x01").is_err());
		assert!(decode(g::utc_time::deserialize, b"\x17\x0b2501020304Z").is_err());
		let algorithm = decode(
			x509::algorithm_identifier::deserialize,
			b"\x30\x03\x06\x01\x2a",
		)
		.unwrap();
		assert_eq!(
			(algorithm.algorithm.to_string(), algorithm.parameters),
			("1.2".to_owned(), None)
		);
		assert!(
			decode(
				x509::algorithm_identifier::deserialize,
				b"\x30\x80\x06\x01\x2a\x00\x00"
			)
			.is_err()
		);
		assert!(
			decode(
				x509::algorithm_identifier::deserialize,
				b"\x30\x07\x06\x01\x2a\x05\x00\x05\x00"
			)
			.is_err()
		);
		let critical = decode(
			x509::extension::deserialize,
			b"\x30\x09\x06\x01\x2a\x01\x01\xff\x04\x01\x00",
		)
		.unwrap();
		assert!(critical.critical);
		assert!(
			decode(
				x509::extension::deserialize,
				b"\x30\x09\x06\x01\x2a\x01\x01\x00\x04\x01\x00"
			)
			.is_err()
		);
		assert!(
			decode(
				g::record::deserialize,
				b"\x31\x07\x83\x02\x01\xa0\x80\x01\x05"
			)
			.is_err()
		);
		assert!(
			decode(
				g::record::deserialize,
				b"\x31\x0a\x80\x01\x05\x80\x01\x06\x83\x01\x00"
			)
			.is_err()
		);
		let sorted = b"\x31\x0e\x30\x05\x06\x01\x2a\x05\x00\x30\x05\x06\x01\x2b\x05\x00";
		assert_eq!(
			decode(x509::relative_distinguished_name::deserialize, sorted)
				.unwrap()
				.len(),
			2
		);
		let unsorted = b"\x31\x0e\x30\x05\x06\x01\x2b\x05\x00\x30\x05\x06\x01\x2a\x05\x00";
		assert!(decode(x509::relative_distinguished_name::deserialize, unsorted).is_err());
	}

	#[test]
	fn invalid_values_fail_to_serialize() {
		let mut out = Output::new();
		assert!(g::printable_string::serialize(&"a@b".to_owned(), &mut out).is_err());
		assert!("3.1".parse::<crate::pds::asn1::Oid>().is_err());
		assert!(g::big_integer::serialize(&vec![0x00, 0x01], &mut out).is_err());
		assert!(g::any::serialize(&vec![0x05, 0x01], &mut out).is_err());
		assert!(decode(g::int8::deserialize, b"\x02\x02\x01\x00").is_err());
	}
	#[test]
	fn ber_decoders_take_what_der_rejects() {
		assert!(decode(b::boolean::deserialize, b"\x01\x01\x01").unwrap());
		assert_eq!(
			decode(b::octet_string::deserialize, b"\x04\x81\x01a").unwrap(),
			b"a"
		);
		let segmented = b"\x24\x80\x04\x01a\x24\x03\x04\x01b\x00\x00";
		assert_eq!(
			decode(b::octet_string::deserialize, segmented).unwrap(),
			b"ab"
		);
		assert_eq!(
			decode(b::utc_time::deserialize, b"\x17\x0b2501020304Z").unwrap(),
			"2501020304Z"
		);
		let algorithm = decode(
			b::x509::algorithm_identifier::deserialize,
			b"\x30\x80\x06\x01\x2a\x05\x00\x00\x00",
		)
		.unwrap();
		assert_eq!(algorithm.parameters.as_deref(), Some(&b"\x05\x00"[..]));
		let written_out = b"\x30\x09\x06\x01\x2a\x01\x01\x00\x04\x01\x00";
		let extension = decode(b::x509::extension::deserialize, written_out).unwrap();
		assert!(!extension.critical);
		assert_eq!(
			encode(
				b::x509::extension::serialize,
				b::x509::extension::size_of,
				&extension
			),
			b"\x30\x06\x06\x01\x2a\x04\x01\x00"
		);
		let declared = b"\x31\x07\x83\x02\x01\xa0\x80\x01\x05";
		let record = decode(b::record::deserialize, declared).unwrap();
		assert_eq!(record.id, 5);
		assert_eq!(
			encode(b::record::serialize, b::record::size_of, &record),
			declared
		);
		assert!(
			decode(
				b::record::deserialize,
				b"\x31\x09\x80\x01\x05\x80\x01\x06\x83\x01\x00"
			)
			.is_err()
		);
		let cert = decode(b::x509::certificate::deserialize, CERT).unwrap();
		assert_eq!(
			encode(
				b::x509::certificate::serialize,
				b::x509::certificate::size_of,
				&cert
			),
			CERT
		);
	}

	#[test]
	fn implicit_tags_work_through_aliases() {
		let both = b"\x30\x08\x81\x02\x00\xff\x82\x02\x07\x80";
		let ids = decode(g::identifiers::deserialize, both).unwrap();
		assert_eq!(ids.plain, Some(BitString::from_bytes(vec![0xff])));
		assert_eq!(ids.exported, Some(BitString::new(vec![0x80], 7).unwrap()));
		assert_eq!(
			encode(g::identifiers::serialize, g::identifiers::size_of, &ids),
			both
		);
	}

	fn tree(depth: usize) -> Vec<u8> {
		let mut content = b"\x02\x01\x00".to_vec();
		for _ in 0..depth {
			let child = asn1::encoded(|o| {
				asn1::write_header(o, &[0xa0], content.len());
				o.write(&content);
				Ok(())
			})
			.unwrap();
			content = [&b"\x02\x01\x00"[..], &child].concat();
		}
		asn1::encoded(|o| {
			asn1::write_header(o, &[0x30], content.len());
			o.write(&content);
			Ok(())
		})
		.unwrap()
	}

	#[test]
	fn recursion_through_implicit_tags_is_guarded() {
		let shallow = decode(g::tree::deserialize, &tree(2)).unwrap();
		assert_eq!(
			encode(g::tree::serialize, g::tree::size_of, &shallow),
			tree(2)
		);
		let deep = tree(5000);
		let result = stack::budget(64 << 10, || decode(g::tree::deserialize, &deep));
		assert!(
			matches!(result, Err(crate::pds::Error::TooDeep)),
			"{result:?}"
		);
	}
}
