use anyhow::{Result, anyhow, bail, ensure};
#[cfg(not(prefer_ir))]
use genco::lang::rust;
#[cfg(not(prefer_ir))]
use genco::prelude::*;
use pds_bits_runtime::BitVec;
use pds2_core::ast::Ident;
use pds2_core::hir;
#[cfg(not(prefer_ir))]
use pds2_core::lang::js;
use pds2_core::mir;
#[cfg(not(prefer_ir))]
use pds2_core::specializer::TsCx;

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
	#[cfg(not(prefer_ir))]
	pub fn lh(&self) -> bool {
		self.lh
	}
	pub fn to_ir(&self) -> pds2_core::codec::BitPattern {
		pds2_core::codec::BitPattern::new(self.bits.clone(), self.lh)
	}
	pub fn shown(&self) -> String {
		let (zero, one) = if self.lh { ('L', 'H') } else { ('0', '1') };
		self.bits
			.iter()
			.map(|b| if b { one } else { zero })
			.collect()
	}
	#[cfg(not(prefer_ir))]
	pub fn literal(&self) -> rust::Tokens {
		let text: String = self
			.bits
			.iter()
			.map(|b| if b { '1' } else { '0' })
			.collect();
		quote!($(rust::import("crate::pds::bits", "bits"))!($(quoted(text))))
	}
	#[cfg(not(prefer_ir))]
	pub fn writer(&self) -> rust::Tokens {
		runtime(if self.lh { "write_lh" } else { "write_bits" })
	}
	#[cfg(not(prefer_ir))]
	pub fn chooser(&self) -> rust::Tokens {
		runtime(if self.lh { "choose_lh" } else { "choose" })
	}
	#[cfg(not(prefer_ir))]
	pub fn acceptor(&self) -> rust::Tokens {
		runtime(if self.lh { "accept_lh" } else { "accept" })
	}
	#[cfg(not(prefer_ir))]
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
	#[cfg(not(prefer_ir))]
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
	#[cfg(not(prefer_ir))]
	pub fn ts_writer(&self, ctx: &TsCx) -> js::Tokens {
		let f = if self.lh { "write_lh" } else { "write_bits" };
		quote!($(ctx.core.runtime("bits")).csn1.$f)
	}
	#[cfg(not(prefer_ir))]
	pub fn ts_chooser(&self, ctx: &TsCx) -> js::Tokens {
		let f = if self.lh { "choose_lh" } else { "choose" };
		quote!($(ctx.core.runtime("bits")).csn1.$f)
	}
	#[cfg(not(prefer_ir))]
	pub fn ts_acceptor(&self, ctx: &TsCx) -> js::Tokens {
		let f = if self.lh { "accept_lh" } else { "accept" };
		quote!($(ctx.core.runtime("bits")).csn1.$f)
	}
}

#[cfg(not(prefer_ir))]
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
		assert_eq!(p(&[true; 9], false).len(), 9);
		assert!(Pattern::new(BitVec::default(), false).is_err());
	}
}
