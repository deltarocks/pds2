pub mod analysis;
pub mod builder;
pub mod eval;
pub mod ir;
pub mod opt;
pub mod range;
pub mod shape;

use anyhow::Result;

pub use analysis::*;
pub use builder::{BlockBuilder, LoweringCx, MirScope};
pub use eval::{BytesInput, CodecRuntime, IrVal, WireIo, val_eq, write_varint};
pub use ir::*;
pub use range::{IntRange, RangeEnv, value_range};

/// Object-safe codec lowering trait, registered per `(library, specializer, codec)`.
/// Replaces `pds2_specializer_bytes::Encoder<C>` and `pds2_specializer_bits::Encoder`.
pub trait CodecLowering {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr>;
	/// True if the Rust decoder reads its list with `Input::list`, which allocates once for all
	/// items and reserves their least bytes.
	fn reserves(&self) -> bool {
		false
	}
}
