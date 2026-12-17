use anyhow::{Result, bail};
use genco::prelude::*;
use pds2_core::hir::{self, TypeId};
use pds2_core::lang::Lean;
use pds2_core::mir::{self, Construction};
use pds2_core::specializer::LeanModel;
use pds2_core::specializer::model::{ModelCx, Tokens};
use pds2_core::specializer::{LowerCx, NativeCx, StructCodegen};

use crate::Uint;

impl StructCodegen<Lean, LeanModel> for Uint {
	fn declare(&self, ctx: &NativeCx<Lean>) -> Result<Tokens> {
		let cx = ModelCx::of(ctx);
		let size = ctx
			.native
			.const_args
			.iter()
			.find(|(name, _)| name.as_str() == "size")
			.map(|(_, value)| value);
		let name = cx.name(ctx.id);
		let flag = ctx.native.scalar.as_ref().is_some_and(|s| s.as_str() == "bool");
		Ok(match size {
			_ if flag => quote!(abbrev $name := Bool),
			Some(hir::Value::Number(bits)) if (0..=64).contains(bits) => {
				quote!(abbrev $name := Fin $((1u128 << *bits).to_string()))
			}
			_ => quote!(abbrev $name := Nat),
		})
	}
	fn construct(
		&self,
		cx: &LowerCx<Lean>,
		_id: TypeId,
		_native: &mir::NativeType,
		c: &Construction,
	) -> Result<Tokens> {
		match c {
			Construction::Literal(mir::Value::Unsigned(n)) => Ok(quote!($(n.to_string()))),
			Construction::Literal(mir::Value::Signed(n)) if *n >= 0 => Ok(quote!($(n.to_string()))),
			Construction::Literal(mir::Value::Bool(b)) => Ok(quote!($(b.to_string()))),
			Construction::Wrap(e) => (cx.lower)(e),
			c => bail!("a number is not built from {c:?}"),
		}
	}
}
