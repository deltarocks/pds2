pub mod ast;
pub mod codec;
pub mod dedup;
pub mod definition;
pub mod format;
pub mod generator;
pub mod hir;
pub mod lang;
pub mod mir;
pub mod module;
pub mod specializer;
pub mod struct_ir;
pub mod testing;

#[doc(hidden)]
pub mod __reexports {
	pub use anyhow;
	pub use genco;
}

/// Delegate Rust `FunctionCodegen` for a native specializer to the shared `CodecIr`
/// code generator (`generator::rust_codec::emit_functions`).
///
/// - `delegate_rust_codec_ir!(MyType);` implements `FunctionCodegen<Rust, C, R>` for
///   all `R: RustRepr` and `C: RustWireCodec<R>`.
/// - `delegate_rust_codec_ir!(MyType, RustDefault, RustShared);` implements it only
///   for the listed representations, leaving others (such as `RustView`) free for
///   hand-written implementations.
#[macro_export]
macro_rules! delegate_rust_codec_ir {
	($ty:ty) => {
		impl<R: $crate::specializer::RustRepr, C: $crate::specializer::RustWireCodec<R>>
			$crate::specializer::FunctionCodegen<$crate::__reexports::genco::lang::Rust, C, R>
			for $ty
		{
			fn functions(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens>
			{
				$crate::generator::rust_codec::emit_functions(&ctx.of_codec::<C, R>())
			}
		}
	};
	($ty:ty, $($repr:ty),+ $(,)?) => {
		$(
			impl<C: $crate::specializer::RustWireCodec<$repr>>
				$crate::specializer::FunctionCodegen<
					$crate::__reexports::genco::lang::Rust,
					C,
					$repr,
				> for $ty
			{
				fn functions(
					&self,
					ctx: &$crate::specializer::RustCx,
				) -> $crate::__reexports::anyhow::Result<
					$crate::__reexports::genco::lang::rust::Tokens,
				> {
					$crate::generator::rust_codec::emit_functions(&ctx.of_codec::<C, $repr>())
				}
			}
		)+
	};
}

/// Delegate TypeScript `FunctionCodegen` for a native specializer to the shared `CodecIr`
/// code generator (`generator::ts_codec::emit_functions`).
#[macro_export]
macro_rules! delegate_ts_codec_ir {
	($ty:ty) => {
		impl<C: $crate::specializer::TsWireCodec>
			$crate::specializer::FunctionCodegen<
				$crate::lang::JavaScript,
				C,
				$crate::specializer::TsDefault,
			> for $ty
		{
			fn functions(
				&self,
				ctx: &$crate::specializer::TsCx,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::generator::ts_codec::emit_functions(&ctx.of_codec::<C>())
			}
		}
	};
}

/// Delegate `NativeLayout` for a native specializer to its `StructLowering` implementation.
#[macro_export]
macro_rules! delegate_layout_ir {
	($ty:ty) => {
		impl $crate::specializer::NativeLayout for $ty {
			fn visit(
				&self,
				native: &$crate::mir::NativeType,
				v: &mut dyn $crate::specializer::SlotVisitor,
			) {
				$crate::struct_ir::layout::visit_with(self, native, v);
			}
			fn members(&self, native: &$crate::mir::NativeType) -> $crate::specializer::Members {
				$crate::struct_ir::layout::members_with(self, native)
			}
			fn data_shape(
				&self,
				types: &$crate::mir::TypeMap,
				reg: &$crate::specializer::Registry,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
			) -> $crate::specializer::DataShape {
				$crate::struct_ir::layout::data_shape_with(self, types, reg, id, native)
			}
		}
	};
	($ty:ty, check: $check:expr $(,)?) => {
		impl $crate::specializer::NativeLayout for $ty {
			fn visit(
				&self,
				native: &$crate::mir::NativeType,
				v: &mut dyn $crate::specializer::SlotVisitor,
			) {
				$crate::struct_ir::layout::visit_with(self, native, v);
			}
			fn members(&self, native: &$crate::mir::NativeType) -> $crate::specializer::Members {
				$crate::struct_ir::layout::members_with(self, native)
			}
			fn data_shape(
				&self,
				types: &$crate::mir::TypeMap,
				reg: &$crate::specializer::Registry,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
			) -> $crate::specializer::DataShape {
				$crate::struct_ir::layout::data_shape_with_check(
					self, types, reg, id, native, $check,
				)
			}
		}
	};
	($ty:ty, data_shape: $data_shape:expr $(,)?) => {
		impl $crate::specializer::NativeLayout for $ty {
			fn visit(
				&self,
				native: &$crate::mir::NativeType,
				v: &mut dyn $crate::specializer::SlotVisitor,
			) {
				$crate::struct_ir::layout::visit_with(self, native, v);
			}
			fn members(&self, native: &$crate::mir::NativeType) -> $crate::specializer::Members {
				$crate::struct_ir::layout::members_with(self, native)
			}
			fn data_shape(
				&self,
				types: &$crate::mir::TypeMap,
				reg: &$crate::specializer::Registry,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
			) -> $crate::specializer::DataShape {
				($data_shape)(types, reg, id, native)
			}
		}
	};
}

/// Delegate Lean `StructCodegen<Lean, LeanModel>` for a native specializer to its
/// `StructLowering` implementation (`struct_ir::emit_lean_struct`).
#[macro_export]
macro_rules! delegate_lean_struct_ir {
	($ty:ty) => {
		impl
			$crate::specializer::StructCodegen<
				$crate::lang::Lean,
				$crate::specializer::LeanModel,
			> for $ty
		{
			fn declare(
				&self,
				ctx: &$crate::specializer::NativeCx<$crate::lang::Lean>,
			) -> $crate::__reexports::anyhow::Result<$crate::specializer::model::Tokens> {
				$crate::struct_ir::emit_lean_struct(self, ctx)
			}
		}
	};
}

/// Delegate `ValueModel` for a native specializer to its `StructLowering` implementation.
#[macro_export]
macro_rules! delegate_value_model_ir {
	($ty:ty) => {
		impl $crate::specializer::expr::ValueModel for $ty {
			fn construct(
				&self,
				cx: &$crate::specializer::expr::Elaborator,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				value: &$crate::mir::Expr,
			) -> $crate::__reexports::anyhow::Result<$crate::mir::Construction> {
				$crate::struct_ir::value::construct_with(self, cx, id, native, value)
			}
			fn unwrap_type(
				&self,
				cx: &$crate::specializer::expr::Elaborator,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
			) -> Option<$crate::hir::TypeId> {
				$crate::struct_ir::value::unwrap_type_with(self, cx, id, native)
			}
		}
	};
}

/// Delegate Rust `StructCodegen<Rust, R>` for a native specializer to its `StructLowering` implementation.
#[macro_export]
macro_rules! delegate_rust_struct_ir {
	($ty:ty) => {
		$crate::delegate_rust_struct_ir!($ty, extra: |_| Ok(Vec::new()));
	};
	($ty:ty, extra: $extra:expr $(,)?) => {
		impl<R: $crate::specializer::RustRepr>
			$crate::specializer::StructCodegen<$crate::__reexports::genco::lang::Rust, R> for $ty
		{
			fn inline_ty(
				&self,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				names: &dyn $crate::specializer::Names<$crate::__reexports::genco::lang::Rust>,
			) -> Option<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::inline_ty_with(self, id, native, names)
			}
			fn construct(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::__reexports::genco::lang::Rust>,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				c: &$crate::mir::Construction,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::construct_with(self, cx, id, native, c)
			}
			fn nominal(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::is_nominal(self)
			}
			fn declare(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::declare_with_extra(self, ctx, $extra)
			}
			fn view_policy(&self) -> $crate::specializer::ViewPolicy {
				<$ty as $crate::struct_ir::StructLowering>::view_policy(self)
			}
			fn view_borrows(
				&self,
				types: &$crate::mir::TypeMap,
				native: &$crate::mir::NativeType,
			) -> bool {
				$crate::struct_ir::rust::view_borrows_with(self, types, native)
			}
			fn view_take(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_take_with(self, native)
			}
			fn view_heap(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_heap_with(self, native)
			}
			fn view_moves(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::view_moves(self)
			}
			fn into_view(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<
				Option<$crate::__reexports::genco::lang::rust::Tokens>,
			> {
				$crate::struct_ir::rust::into_view_with(self, ctx)
			}
		}
	};
	($ty:ty, cast: $cast:literal, extra: $extra:expr $(,)?) => {
		impl<R: $crate::specializer::RustRepr>
			$crate::specializer::StructCodegen<$crate::__reexports::genco::lang::Rust, R> for $ty
		{
			fn inline_ty(
				&self,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				names: &dyn $crate::specializer::Names<$crate::__reexports::genco::lang::Rust>,
			) -> Option<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::inline_ty_with(self, id, native, names)
			}
			fn construct(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::__reexports::genco::lang::Rust>,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				c: &$crate::mir::Construction,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::construct_with(self, cx, id, native, c)
			}
			fn cast(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::__reexports::genco::lang::Rust>,
				id: $crate::hir::TypeId,
				_native: &$crate::mir::NativeType,
				value: $crate::__reexports::genco::lang::rust::Tokens,
				_to: $crate::hir::TypeId,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::cast_helper(cx, id, $cast, value)
			}
			fn nominal(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::is_nominal(self)
			}
			fn declare(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::declare_with_extra(self, ctx, $extra)
			}
			fn view_policy(&self) -> $crate::specializer::ViewPolicy {
				<$ty as $crate::struct_ir::StructLowering>::view_policy(self)
			}
			fn view_borrows(
				&self,
				types: &$crate::mir::TypeMap,
				native: &$crate::mir::NativeType,
			) -> bool {
				$crate::struct_ir::rust::view_borrows_with(self, types, native)
			}
			fn view_take(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_take_with(self, native)
			}
			fn view_heap(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_heap_with(self, native)
			}
			fn view_moves(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::view_moves(self)
			}
			fn into_view(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<
				Option<$crate::__reexports::genco::lang::rust::Tokens>,
			> {
				$crate::struct_ir::rust::into_view_with(self, ctx)
			}
		}
	};
	($ty:ty, construct: $construct:expr, extra: $extra:expr $(,)?) => {
		impl<R: $crate::specializer::RustRepr>
			$crate::specializer::StructCodegen<$crate::__reexports::genco::lang::Rust, R> for $ty
		{
			fn inline_ty(
				&self,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				names: &dyn $crate::specializer::Names<$crate::__reexports::genco::lang::Rust>,
			) -> Option<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::inline_ty_with(self, id, native, names)
			}
			fn construct(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::__reexports::genco::lang::Rust>,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				c: &$crate::mir::Construction,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				($construct)(cx, id, native, c)
			}
			fn nominal(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::is_nominal(self)
			}
			fn declare(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<$crate::__reexports::genco::lang::rust::Tokens> {
				$crate::struct_ir::rust::declare_with_extra(self, ctx, $extra)
			}
			fn view_policy(&self) -> $crate::specializer::ViewPolicy {
				<$ty as $crate::struct_ir::StructLowering>::view_policy(self)
			}
			fn view_borrows(
				&self,
				types: &$crate::mir::TypeMap,
				native: &$crate::mir::NativeType,
			) -> bool {
				$crate::struct_ir::rust::view_borrows_with(self, types, native)
			}
			fn view_take(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_take_with(self, native)
			}
			fn view_heap(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::rust::view_heap_with(self, native)
			}
			fn view_moves(&self) -> bool {
				<$ty as $crate::struct_ir::StructLowering>::view_moves(self)
			}
			fn into_view(
				&self,
				ctx: &$crate::specializer::RustCx,
			) -> $crate::__reexports::anyhow::Result<
				Option<$crate::__reexports::genco::lang::rust::Tokens>,
			> {
				$crate::struct_ir::rust::into_view_with(self, ctx)
			}
		}
	};
}

/// Delegate TypeScript `StructCodegen<JavaScript, TsDefault>` for a native specializer to its `StructLowering` implementation.
#[macro_export]
macro_rules! delegate_ts_struct_ir {
	($ty:ty) => {
		$crate::delegate_ts_struct_ir!($ty, extra: |_| Ok(Vec::new()));
	};
	($ty:ty, extra: $extra:expr $(,)?) => {
		impl
			$crate::specializer::StructCodegen<
				$crate::lang::JavaScript,
				$crate::specializer::TsDefault,
			> for $ty
		{
			fn inline_ty(
				&self,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				names: &dyn $crate::specializer::Names<$crate::lang::JavaScript>,
			) -> Option<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::inline_ty_with(self, id, native, names)
			}
			fn construct(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::lang::JavaScript>,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				c: &$crate::mir::Construction,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::construct_with(self, cx, id, native, c)
			}
			fn declare(
				&self,
				ctx: &$crate::specializer::TsCx,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::declare_with_extra(self, ctx, $extra)
			}
			fn check_ts_bool(
				&self,
				types: &$crate::mir::TypeMap,
				native: &$crate::mir::NativeType,
				truthy: &$crate::ast::Ident,
			) -> $crate::__reexports::anyhow::Result<()> {
				$crate::struct_ir::ts::check_ts_bool_with(self, types, native, truthy)
			}
			fn nullable(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::ts::nullable_with(self, native)
			}
			fn wraps_nullable(
				&self,
				native: &$crate::mir::NativeType,
				slot: &$crate::ast::Ident,
			) -> bool {
				$crate::struct_ir::ts::wraps_nullable_with(self, native, slot)
			}
		}
	};
	($ty:ty, cast: $cast:literal, extra: $extra:expr $(,)?) => {
		impl
			$crate::specializer::StructCodegen<
				$crate::lang::JavaScript,
				$crate::specializer::TsDefault,
			> for $ty
		{
			fn inline_ty(
				&self,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				names: &dyn $crate::specializer::Names<$crate::lang::JavaScript>,
			) -> Option<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::inline_ty_with(self, id, native, names)
			}
			fn construct(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::lang::JavaScript>,
				id: $crate::hir::TypeId,
				native: &$crate::mir::NativeType,
				c: &$crate::mir::Construction,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::construct_with(self, cx, id, native, c)
			}
			fn cast(
				&self,
				cx: &$crate::specializer::LowerCx<$crate::lang::JavaScript>,
				id: $crate::hir::TypeId,
				_native: &$crate::mir::NativeType,
				value: $crate::lang::js::Tokens,
				_to: $crate::hir::TypeId,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::cast_helper(cx, id, $cast, value)
			}
			fn declare(
				&self,
				ctx: &$crate::specializer::TsCx,
			) -> $crate::__reexports::anyhow::Result<$crate::lang::js::Tokens> {
				$crate::struct_ir::ts::declare_with_extra(self, ctx, $extra)
			}
			fn check_ts_bool(
				&self,
				types: &$crate::mir::TypeMap,
				native: &$crate::mir::NativeType,
				truthy: &$crate::ast::Ident,
			) -> $crate::__reexports::anyhow::Result<()> {
				$crate::struct_ir::ts::check_ts_bool_with(self, types, native, truthy)
			}
			fn nullable(&self, native: &$crate::mir::NativeType) -> bool {
				$crate::struct_ir::ts::nullable_with(self, native)
			}
			fn wraps_nullable(
				&self,
				native: &$crate::mir::NativeType,
				slot: &$crate::ast::Ident,
			) -> bool {
				$crate::struct_ir::ts::wraps_nullable_with(self, native, slot)
			}
		}
	};
}

#[macro_export]
macro_rules! should_be_desugared {
	($v:expr) => {
		unreachable!("should be desugared: {:?}", $v)
	};
}

pub mod pds {
	#![allow(non_camel_case_types)]
	use std::io::Cursor;

	macro_rules! impl_for_num {
        (@single $n:ident => $ty:ident) => {
            pub mod $n {
                use super::{Output, Input, Result};
                use std::io::{Read, Write};

                pub type Ty = $ty;
                const SIZE: usize = (Ty::BITS / 8) as usize;

                pub fn size_of(_val: &Ty) -> usize {
                    SIZE
                }

                pub fn serialize(val: &Ty, output: &mut Output) -> Result<()> {
                    output.0.write_all(&Ty::to_be_bytes(*val))?;
                    Ok(())
                }

                pub fn deserialize(input: &mut Input) -> Result<Ty> {
                    let mut out = [0; SIZE];
                    input.0.read_exact(&mut out)?;
                    Ok(Ty::from_be_bytes(out))
                }
            }
        };
        ($($n:ident => $ty:ident),*) => {
            $(
                impl_for_num!(@single $n => $ty);
            )*
        };
    }
	impl_for_num!(
		pds_i8 => i8,
		pds_u8 => u8,
		pds_i16 => i16,
		pds_u16 => u16,
		pds_i32 => i32,
		pds_u32 => u32,
		pds_i64 => i64,
		pds_u64 => u64,
		pds_i128 => i128,
		pds_u128 => u128
	);
	macro_rules! impl_for_le_num {
        (@single $n:ident => $ty:ident) => {
            pub mod $n {
                use super::{Output, Input, Result};
                use std::io::{Read, Write};

                pub type Ty = $ty;
                const SIZE: usize = (Ty::BITS / 8) as usize;

                pub fn size_of(_val: &Ty) -> usize {
                    SIZE
                }

                pub fn serialize(val: &Ty, output: &mut Output) -> Result<()> {
                    output.0.write_all(&Ty::to_le_bytes(*val))?;
                    Ok(())
                }

                pub fn deserialize(input: &mut Input) -> Result<Ty> {
                    let mut out = [0; SIZE];
                    input.0.read_exact(&mut out)?;
                    Ok(Ty::from_le_bytes(out))
                }
            }
        };
        ($($n:ident => $ty:ident),*) => {
            $(
                impl_for_le_num!(@single $n => $ty);
            )*
        };
    }
	impl_for_le_num!(
		pds_i8_le => i8,
		pds_u8_le => u8,
		pds_i16_le => i16,
		pds_u16_le => u16,
		pds_i32_le => i32,
		pds_u32_le => u32,
		pds_i64_le => i64,
		pds_u64_le => u64,
		pds_i128_le => i128,
		pds_u128_le => u128
	);

	pub use pds_u64 as pds_usize;

	#[derive(Default)]
	pub struct Input(Cursor<Vec<u8>>);
	#[derive(Default)]
	pub struct Output(pub Vec<u8>);
	pub type Result<T> = anyhow::Result<T>;
	// #[test]
	// fn test() {
	//     let mut out = Output::default();
	//     let data = arrayreftest {
	//         field: arrayreftest_field {
	//             arr: vec![1, 2, 3, 4],
	//         },
	//     };
	// }
}

#[macro_export]
macro_rules! pi {
    (@single $pi:ident => {if $v:expr => $($body:tt)*}) => {
        if $v {
            pi!($pi => $($body)*);
        }
    };
    (@single $pi:ident => {ifelse $v:expr => {$($body:tt)*} {$($elsebody:tt)*}}) => {
        if $v {
            pi!($pi => $($body)*);
        } else {
            pi!($pi => $($elsebody)*);
        }
    };
    (@single $pi:ident => {forin $v:ident in $e:expr => $($body:tt)*}) => {
        for $v in $e {
            pi!($pi => $($body)*);
        }
    };
    (@single $pi:ident => $li:literal) => {
        $pi.push_str($li);
    };
    (@single $pi:ident => {<$v:expr}) => {
        $pi.extend($v);
    };
    (@single $pi:ident => {=$v:expr}) => {
        $pi.push_string(format!("{}", $v))
    };
    (@single $pi:ident => {?$v:expr}) => {
        $pi.push_string(format!("{:?}", $v))
    };
    (@single $pi:ident => NL) => {
        $pi.push_signal(dprint_core::formatting::Signal::NewLine)
    };
    (@single $pi:ident => INDENT) => {
        $pi.push_signal(dprint_core::formatting::Signal::StartIndent)
    };
    (@single $pi:ident => DEDENT) => {
        $pi.push_signal(dprint_core::formatting::Signal::FinishIndent)
    };
    ($pi:ident => $($tt:tt)+) => {{
        $(
            pi!(@single $pi => $tt);
        )+
    }};
}
