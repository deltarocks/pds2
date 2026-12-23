use anyhow::Result;

use crate::hir::TypeId;
use crate::mir;

#[derive(Debug, Clone, Copy)]
pub enum Element {
	Bytes(u64),
	Type(TypeId),
}

/// What a decoder does, one step for each read, iteration and nested type.
#[derive(Debug, Clone)]
pub enum WorkShape {
	/// Reads exactly this much of the input.
	Read(u64),
	/// Reads any amount of the input in one step.
	Take,
	/// Takes up to this many steps without reading.
	Steps(u64),
	/// Allocates one block of this many bytes.
	Alloc(u64),
	Skip,
	Fail,
	Type(TypeId),
	Seq(Vec<WorkShape>),
	Any(Vec<WorkShape>),
	/// Decodes any number of items.
	Many(Box<WorkShape>),
	/// Decodes any number of items and pushes a value for each to a growing `Vec`.
	Collect(Box<WorkShape>, Element),
	/// Pushes up to this many values of this many bytes to a growing `Vec`.
	Grow { count: u64, size: u64 },
	/// Decodes a part of the input, which is read as a whole.
	Sub(Box<WorkShape>),
	/// Decodes a part of the input, and once more from its start when that fails.
	Twice(Box<WorkShape>),
}

impl WorkShape {
	pub fn many(self) -> Self {
		Self::Many(Box::new(self))
	}
	pub fn collect(self, element: Element) -> Self {
		Self::Collect(Box::new(self), element)
	}
	pub fn sub(self) -> Self {
		Self::Sub(Box::new(self))
	}
	pub fn twice(self) -> Self {
		Self::Twice(Box::new(self))
	}
	pub fn optional(self) -> Self {
		Self::Any(vec![self, Self::Skip])
	}
}

/// The work of a native whose decoder is written by hand.
pub trait WorkModel {
	fn decode(&self, native: &mir::NativeType) -> Result<WorkShape>;
}
