use anyhow::{Result, anyhow, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::hir;
use pds2_core::mir;

pub fn pattern(bits: &[bool], lh: bool) -> Result<Vec<u8>> {
	ensure!(
		!bits.is_empty(),
		"a CSN.1 bit string needs at least one bit"
	);
	let (zero, one) = if lh { (b'L', b'H') } else { (b'0', b'1') };
	Ok(bits.iter().map(|b| if *b { one } else { zero }).collect())
}

fn const_arg<'n>(native: &'n mir::NativeType, name: &str) -> Option<&'n hir::Value> {
	native
		.const_args
		.iter()
		.find(|(n, _)| n.as_str() == name)
		.map(|(_, v)| v)
}

pub fn lh_arg(native: &mir::NativeType) -> Result<bool> {
	match const_arg(native, "lh") {
		None => Ok(false),
		Some(hir::Value::Bool(b)) => Ok(*b),
		Some(v) => bail!("`lh` should be true or false, got {v:?}"),
	}
}

pub fn pattern_arg(native: &mir::NativeType, name: &str) -> Result<Vec<u8>> {
	match const_arg(native, name) {
		Some(v) if let Some(b) = v.bits() => pattern(&b, lh_arg(native)?),
		Some(v) => bail!("`{name}` should be a bit string like 'b01, got {v:?}"),
		None => bail!("`{name}` should be a constant bit string"),
	}
}

pub fn size_arg(native: &mir::NativeType, name: &str) -> Result<usize> {
	match const_arg(native, name) {
		Some(hir::Value::Number(n)) => {
			usize::try_from(*n).map_err(|_| anyhow!("`{name}` should not be negative, got {n}"))
		}
		Some(v) => bail!("`{name}` should be a number, got {v:?}"),
		None => bail!("`{name}` should be a constant number"),
	}
}

pub fn prefix_free(arms: &[(&Ident, &[u8])]) -> Result<()> {
	for (i, (an, a)) in arms.iter().enumerate() {
		for (bn, b) in &arms[i + 1..] {
			ensure!(
				a.iter().zip(*b).any(|(x, y)| x != y),
				"{an:?} ({}) and {bn:?} ({}) can't be told apart: one starts the other",
				String::from_utf8_lossy(a),
				String::from_utf8_lossy(b)
			);
		}
	}
	Ok(())
}

pub fn literal(p: &[u8]) -> rust::Tokens {
	quote!($(format!("b\"{}\"", String::from_utf8_lossy(p))))
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn arms_are_told_apart_by_their_first_differing_bit() {
		let (a, b, c) = (Ident::new("a"), Ident::new("b"), Ident::new("c"));
		assert!(prefix_free(&[(&a, b"0"), (&b, b"10"), (&c, b"11")]).is_ok());
		assert!(prefix_free(&[(&a, b"L"), (&b, b"H0"), (&c, b"H1")]).is_ok());
		assert!(prefix_free(&[(&a, b"0"), (&b, b"01")]).is_err());
		assert!(prefix_free(&[(&a, b"1"), (&b, b"1")]).is_err());
		assert_eq!(pattern(&[true, false, true], false).unwrap(), b"101");
		assert_eq!(pattern(&[false, true], true).unwrap(), b"LH");
		assert!(pattern(&[], false).is_err());
	}
}
