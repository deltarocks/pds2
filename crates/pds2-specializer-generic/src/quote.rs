use anyhow::{Result, ensure};
use pds2_core::ast::Ident;
use pds2_core::hir::{self, HirSpecializerCtx};
use pds2_core::specializer::AstHir;

pub struct Quote;

impl AstHir for Quote {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ensure!(ctx.body.is_empty(), "quote does not accept a body");
		ensure!(
			ctx.args.iter().any(|(n, _)| n.as_str() == "value"),
			"quote needs a `value:` argument"
		);
		Ok(vec![])
	}
}
