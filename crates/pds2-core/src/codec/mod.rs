pub mod analysis;
pub mod builder;
pub mod eval;
pub mod ir;
pub mod opt;
pub mod range;

use anyhow::Result;

use crate::hir::TypeId;
use crate::mir;

pub use analysis::*;
pub use builder::{BlockBuilder, LoweringCx, MirScope};
pub use eval::{BytesInput, CodecRuntime, IrVal, WireIo, val_eq, write_varint};
pub use ir::*;
pub use range::{IntRange, RangeEnv, value_range};

pub struct SizeCx<'a> {
	pub rt: &'a CodecRuntime<'a>,
	pub codec: &'static str,
}

impl<'a> SizeCx<'a> {
	pub fn types(&self) -> &'a mir::TypeMap {
		self.rt.elab.types
	}
	pub fn min_size(&self, id: TypeId) -> usize {
		self.rt.min_size(self.codec, id)
	}
}

/// Object-safe codec lowering trait, registered per `(library, specializer, codec)`.
/// Replaces `pds2_specializer_bytes::Encoder<C>` and `pds2_specializer_bits::Encoder`.
pub trait CodecLowering {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr>;
	fn min_size(&self, _cx: &SizeCx, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
}
