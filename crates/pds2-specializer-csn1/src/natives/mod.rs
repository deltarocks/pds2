mod fixed;
mod optional;
mod padded;
mod repeated;
mod spare;
mod uint;

pub use fixed::Fixed;
pub use optional::Optional;
pub use padded::Padded;
pub use repeated::Repeated;
pub use spare::Spare;
pub use uint::Uint;

#[cfg(not(prefer_ir))]
pub(crate) use uint::{UintShape, uint_range, uint_shape};

#[cfg(not(prefer_ir))]
mod helpers {
	use anyhow::{Result, ensure};
	use genco::lang::rust;
	use genco::prelude::*;
	use pds2_core::specializer::RustCx;

	pub fn runtime(item: &str) -> rust::Tokens {
		quote!($(rust::import("crate::pds::bits::csn1", item)))
	}

	pub fn invalid(error: &str) -> rust::Tokens {
		quote!($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {}).into())
	}

	pub fn no_view(ctx: &RustCx) -> Result<()> {
		ensure!(!ctx.view, "CSN.1 natives have no views");
		Ok(())
	}
}

#[cfg(not(prefer_ir))]
pub use helpers::{invalid, no_view, runtime};
