#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Error {
	#[error("the packet is dropped")]
	Dropped,
	#[error("can't convert: {0}")]
	Unconvertible(String),
	#[error("can't encode: {0}")]
	Encoding(String),
	#[error("nested too deep for the stack budget")]
	TooDeep,
}

impl From<crate::stack::TooDeep> for Error {
	fn from(_: crate::stack::TooDeep) -> Self {
		Error::TooDeep
	}
}

pub type Result<T> = std::result::Result<T, Error>;

pub fn unconvertible<T>(why: impl Into<String>) -> Result<T> {
	Err(Error::Unconvertible(why.into()))
}
