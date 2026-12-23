#![allow(clippy::all)]

mod convert;
pub mod generated {
	include!(concat!(env!("OUT_DIR"), "/descriptor/mod.rs"));
}
pub mod pds {
	pub use pds_bytes_runtime::*;
}
pub mod pds_native {
	pub use pds_bytes_runtime::natives::{pds_varu32, pds_varu64, pds_void};
	pub use pds_bytes_runtime::protobuf::natives::*;
}

pub use convert::convert;
pub use generated::google::protobuf::{
	DescriptorProto, Edition, EnumDescriptorProto, FeatureSet, FeatureSetFieldPresence,
	FieldDescriptorProto, FieldDescriptorProtoLabel as Label, FieldDescriptorProtoType as Type,
	FileDescriptorProto, FileDescriptorSet,
};

use self::generated::google::protobuf::file_descriptor_set;

pub fn decode(bytes: &[u8]) -> generated::BytesResult<FileDescriptorSet> {
	file_descriptor_set::deserialize(&mut pds::Input::new(bytes))
}
