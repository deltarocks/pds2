pub use pds_bytes_runtime::natives::{
	pds_bool, pds_f32be, pds_f32le, pds_f64be, pds_f64le, pds_i8, pds_i16le, pds_i32be, pds_i32le,
	pds_i64le, pds_u8, pds_u16be, pds_u16le, pds_u32le, pds_u64be, pds_u64le, pds_void,
};
pub use pds_bytes_runtime::protobuf::natives::{pds_bytes, pds_double, pds_int32 as pds_varint};

pub mod view {
	pub use pds_bytes_runtime::protobuf::natives::view::pds_bytes;
}
