use std::sync::Arc;

use anyhow::Result;
use genco::lang::{Rust, rust};

use crate::ast::Ident;
use crate::hir::TypeId;
use crate::lang::{JavaScript, Lean, js};
use crate::mir::{self, Construction, Expr};
use crate::specializer::expr::{Elaborator, ValueModel};
use crate::specializer::model::Tokens as LeanTokens;
use crate::specializer::{
	LeanModel, LowerCx, Members, Names, NativeCx, NativeLayout, RustCx, RustRepr, SlotVisitor,
	StructCodegen, TsCx, TsDefault, ViewPolicy,
};

use super::ir::StructLowering;
use super::{layout, lean, rust as rust_ir, ts as ts_ir, value as value_ir};

/// Default facet adapter derived from a registered [`StructLowering`].
///
/// Used by [`crate::specializer::Facets::register_struct_lowering`] so any specializer that
/// implements `StructLowering` automatically gets default `NativeLayout`, `ValueModel`, and
/// `StructCodegen` for Rust (`Default`/`Shared`/`View`), TypeScript (`Default`), and Lean (`Model`),
/// while still allowing explicit per-facet overrides via `register_codegen` / `register_value` /
/// `register_layout`.
#[derive(Clone)]
pub struct StructIrAdapter(pub Arc<dyn StructLowering>);

impl NativeLayout for StructIrAdapter {
	fn visit(&self, native: &mir::NativeType, v: &mut dyn SlotVisitor) {
		layout::visit_with(&*self.0, native, v);
	}
	fn members(&self, native: &mir::NativeType) -> Members {
		layout::members_with(&*self.0, native)
	}
}

impl ValueModel for StructIrAdapter {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		value_ir::construct_with(&*self.0, cx, id, native, value)
	}
	fn unwrap_type(&self, cx: &Elaborator, id: TypeId, native: &mir::NativeType) -> Option<TypeId> {
		value_ir::unwrap_type_with(&*self.0, cx, id, native)
	}
}

impl StructCodegen<Lean, LeanModel> for StructIrAdapter {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<LeanTokens> {
		lean::emit_lean_struct(&*self.0, ctx)
	}
}

impl<R: RustRepr> StructCodegen<Rust, R> for StructIrAdapter {
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<Rust>,
	) -> Option<rust::Tokens> {
		rust_ir::inline_ty_with(&*self.0, id, native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<Rust>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<rust::Tokens> {
		rust_ir::construct_with(&*self.0, cx, id, native, c)
	}
	fn nominal(&self) -> bool {
		self.0.is_nominal()
	}
	fn declare(&self, ctx: &RustCx) -> Result<rust::Tokens> {
		rust_ir::declare_with(&*self.0, ctx)
	}
	fn view_policy(&self) -> ViewPolicy {
		self.0.view_policy()
	}
	fn view_borrows(&self, types: &mir::TypeMap, native: &mir::NativeType) -> bool {
		rust_ir::view_borrows_with(&*self.0, types, native)
	}
	fn view_take(&self, native: &mir::NativeType) -> bool {
		rust_ir::view_take_with(&*self.0, native)
	}
	fn view_heap(&self, native: &mir::NativeType) -> bool {
		rust_ir::view_heap_with(&*self.0, native)
	}
	fn view_moves(&self) -> bool {
		self.0.view_moves()
	}
	fn into_view(&self, ctx: &RustCx) -> Result<Option<rust::Tokens>> {
		rust_ir::into_view_with(&*self.0, ctx)
	}
}

impl StructCodegen<JavaScript, TsDefault> for StructIrAdapter {
	fn inline_ty(
		&self,
		id: TypeId,
		native: &mir::NativeType,
		names: &dyn Names<JavaScript>,
	) -> Option<js::Tokens> {
		ts_ir::inline_ty_with(&*self.0, id, native, names)
	}
	fn construct(
		&self,
		cx: &LowerCx<JavaScript>,
		id: TypeId,
		native: &mir::NativeType,
		c: &Construction,
	) -> Result<js::Tokens> {
		ts_ir::construct_with(&*self.0, cx, id, native, c)
	}
	fn declare(&self, ctx: &TsCx) -> Result<js::Tokens> {
		ts_ir::declare_with(&*self.0, ctx)
	}
	fn check_ts_bool(&self, types: &mir::TypeMap, native: &mir::NativeType, truthy: &Ident) -> Result<()> {
		ts_ir::check_ts_bool_with(&*self.0, types, native, truthy)
	}
	fn nullable(&self, native: &mir::NativeType) -> bool {
		ts_ir::nullable_with(&*self.0, native)
	}
	fn wraps_nullable(&self, native: &mir::NativeType, slot: &Ident) -> bool {
		ts_ir::wraps_nullable_with(&*self.0, native, slot)
	}
}
