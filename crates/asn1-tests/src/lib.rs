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
	pub use pds_bytes_runtime::*;
}

#[cfg(test)]
mod tests {
	use crate::generated::x509::{self, Name, Time};
	use crate::generated::{self as g};
	use crate::pds::{Input, Output, asn1, stack};

	const CERT: &[u8] = include_bytes!("../x509.der");

	fn decode<T, E>(de: fn(&mut Input) -> Result<T, E>, bytes: &[u8]) -> Result<T, E> {
		let mut input = Input::new(bytes);
		let v = de(&mut input)?;
		assert_eq!(input.remaining(), 0, "{bytes:02x?} not fully consumed");
		Ok(v)
	}

	fn encode<T, E: std::fmt::Debug>(
		ser: fn(&T, &mut Output) -> Result<(), E>,
		size: fn(&T) -> usize,
		v: &T,
	) -> Vec<u8> {
		let mut out = Output::new();
		ser(v, &mut out).unwrap();
		let bytes = out.into_inner();
		assert_eq!(bytes.len(), size(v));
		bytes
	}

	#[test]
	fn certificate_fields_decode() {
		let cert = decode(x509::certificate::deserialize_der, CERT).unwrap();
		let tbs = &cert.tbs_certificate;
		assert_eq!(tbs.version, 2);
		assert_eq!(tbs.serial_number.len(), 20);
		assert_eq!(tbs.signature.algorithm.to_string(), "1.2.840.10045.4.3.2");
		assert_eq!(tbs.signature.parameters, None);
		let Name::RdnSequence(subject) = &tbs.subject;
		assert_eq!(subject[2][0].attribute_type.to_string(), "2.5.4.3");
		assert_eq!(subject[2][0].attribute_value, b"\x0c\x11pds2 asn1 fixture");
		assert_eq!(
			tbs.validity.not_after,
			Time::UtcTime(asn1::UtcTime::new(36, 12, 2, 6, 32, 48).unwrap())
		);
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
	fn oids_need_a_valid_first_arc() {
		assert!("3.1".parse::<asn1::Oid>().is_err());
	}

	fn tree(depth: usize) -> Vec<u8> {
		let mut content = b"\x02\x01\x00".to_vec();
		for _ in 0..depth {
			let child = asn1::encoded(|o| -> crate::pds::Result<()> {
				asn1::write_header(o, &[0xa0], content.len());
				o.write(&content);
				Ok(())
			})
			.unwrap();
			content = [&b"\x02\x01\x00"[..], &child].concat();
		}
		asn1::encoded(|o| -> crate::pds::Result<()> {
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
			matches!(result, Err(g::DerError::Error(crate::pds::Error::TooDeep(_)))),
			"{result:?}"
		);
	}
}
