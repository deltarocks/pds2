use anyhow::{Result, anyhow, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds_bits_runtime::{BitSlice, BitVec, Output, csn1};
use pds2_core::ast::Ident;
use pds2_core::hir;
use pds2_core::lang::{JavaScript, js};
use pds2_core::mir;
use pds2_core::specializer::NativeCodegenCtx;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
	bits: BitVec,
	lh: bool,
}

impl Pattern {
	pub fn new(bits: BitVec, lh: bool) -> Result<Pattern> {
		ensure!(
			!bits.is_empty(),
			"a CSN.1 bit string needs at least one bit"
		);
		Ok(Pattern { bits, lh })
	}
	pub fn len(&self) -> usize {
		self.bits.len()
	}
	pub fn lh(&self) -> bool {
		self.lh
	}
	pub fn bitslice(&self) -> BitSlice<'_> {
		self.bits.as_bitslice()
	}
	pub fn write(&self, out: &mut Output) {
		match self.lh {
			true => csn1::write_lh(out, self.bitslice()),
			false => csn1::write_bits(out, self.bitslice()),
		}
	}
	pub fn shown(&self) -> String {
		let (zero, one) = if self.lh { ('L', 'H') } else { ('0', '1') };
		self.bits
			.iter()
			.map(|b| if b { one } else { zero })
			.collect()
	}
	pub fn literal(&self) -> rust::Tokens {
		let text: String = self
			.bits
			.iter()
			.map(|b| if b { '1' } else { '0' })
			.collect();
		quote!($(rust::import("crate::pds::bits", "bits"))!($(quoted(text))))
	}
	pub fn writer(&self) -> rust::Tokens {
		runtime(if self.lh { "write_lh" } else { "write_bits" })
	}
	pub fn chooser(&self) -> rust::Tokens {
		runtime(if self.lh { "choose_lh" } else { "choose" })
	}
	pub fn acceptor(&self) -> rust::Tokens {
		runtime(if self.lh { "accept_lh" } else { "accept" })
	}
	pub fn bits_u64(&self) -> Option<u64> {
		if self.bits.len() > 64 {
			return None;
		}
		let mut out = 0u64;
		for bit in self.bits.iter() {
			out = (out << 1) | u64::from(bit);
		}
		Some(out)
	}
	pub fn ts_literal(&self) -> js::Tokens {
		let text: String = self
			.bits
			.iter()
			.map(|b| if b { '1' } else { '0' })
			.collect();
		if self.bits.len() <= 31 {
			quote!($(format!("0b1_{text}")))
		} else {
			quote!($(format!("0b1_{text}n")))
		}
	}
	pub fn ts_writer(&self, ctx: &NativeCodegenCtx<JavaScript>) -> js::Tokens {
		let f = if self.lh { "write_lh" } else { "write_bits" };
		quote!($(ctx.runtime("bits")).csn1.$f)
	}
	pub fn ts_chooser(&self, ctx: &NativeCodegenCtx<JavaScript>) -> js::Tokens {
		let f = if self.lh { "choose_lh" } else { "choose" };
		quote!($(ctx.runtime("bits")).csn1.$f)
	}
	pub fn ts_acceptor(&self, ctx: &NativeCodegenCtx<JavaScript>) -> js::Tokens {
		let f = if self.lh { "accept_lh" } else { "accept" };
		quote!($(ctx.runtime("bits")).csn1.$f)
	}
}

fn runtime(item: &str) -> rust::Tokens {
	quote!($(rust::import("crate::pds::bits::csn1", item)))
}

pub fn pattern(bits: BitVec, lh: bool) -> Result<Pattern> {
	Pattern::new(bits, lh)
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

pub fn pattern_arg(native: &mir::NativeType, name: &str) -> Result<Pattern> {
	match const_arg(native, name) {
		Some(v) if let Some(b) = v.bits() => pattern(b, lh_arg(native)?),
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

pub fn prefix_free(arms: &[(&Ident, &Pattern)]) -> Result<()> {
	for (i, (an, a)) in arms.iter().enumerate() {
		for (bn, b) in &arms[i + 1..] {
			ensure!(
				a.bits.iter().zip(b.bits.iter()).any(|(x, y)| x != y),
				"{an:?} ({}) and {bn:?} ({}) can't be told apart: one starts the other",
				a.shown(),
				b.shown()
			);
		}
	}
	Ok(())
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn arms_are_told_apart_by_their_first_differing_bit() {
		let (a, b, c) = (Ident::new("a"), Ident::new("b"), Ident::new("c"));
		let p = |bits: &[bool], lh| Pattern::new(BitVec::from_bits(bits), lh).unwrap();
		let (zero, one) = (p(&[false], false), p(&[true], false));
		assert!(
			prefix_free(&[
				(&a, &zero),
				(&b, &p(&[true, false], false)),
				(&c, &p(&[true, true], false))
			])
			.is_ok()
		);
		assert!(prefix_free(&[(&a, &zero), (&b, &p(&[false, true], false))]).is_err());
		assert!(prefix_free(&[(&a, &one), (&b, &one)]).is_err());
		assert_eq!(p(&[true, false, true], false).shown(), "101");
		assert_eq!(p(&[false, true], true).shown(), "LH");
		assert_eq!(p(&[true; 9], false).bitslice().len(), 9);
		assert!(Pattern::new(BitVec::default(), false).is_err());
	}
}
