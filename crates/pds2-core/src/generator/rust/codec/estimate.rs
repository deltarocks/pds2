use anyhow::Result;
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::shape::constant_len;
use crate::codec::{Block, CodecIr, IrExpr, IrPattern, Op, Stmt};
use crate::generator::rust::ahead::{self, Estimate};
use crate::specializer::CodecCx;

use super::{RustEmitter, tokens_mention_ident};

impl RustEmitter<'_, '_> {
	/// The function estimating how many bytes a value takes, without going through all of it.
	pub(super) fn estimate(mut self, ir: &CodecIr) -> Result<rust::Tokens> {
		let body = match ir.encode.stmts.split_last() {
			Some((Stmt::Do(Op::Match { scrutinee, arms }), tag)) => {
				let base = self.estimate_stmts(tag)?;
				let mut out = Vec::new();
				for (pat, blk) in arms {
					let arm = self.scoped(|em| {
						let (head, size) = em.estimate_arm(pat, scrutinee, blk)?;
						let size = ahead::sum([Estimate { least: base.least, more: base.more.clone() }, size]);
						Ok(quote!($head => $(size.tokens()),))
					})?;
					out.push(arm);
				}
				let (scrutinee, _) = self.emit_recv(scrutinee)?;
				quote!(match $scrutinee $(crate::generator::layout::block(out)))
			}
			_ => self.estimate_stmts(&ir.encode.stmts)?.tokens(),
		};
		let ctx = self.ctx;
		Ok(quote! {
			pub fn $(ctx.func(ahead::ESTIMATE))$(ctx.lt())($(super::param(&body)): &$(ctx.this())) -> usize {
				$body
			}
		})
	}

	fn estimate_arm(
		&mut self,
		pat: &IrPattern,
		scrutinee: &IrExpr,
		blk: &Block,
	) -> Result<(rust::Tokens, Estimate)> {
		let head = self.arm_head(pat, scrutinee)?;
		let size = self.estimate_stmts(&blk.stmts)?;
		let text = Estimate { least: 0, more: size.more.clone() }.tokens();
		let unread = match pat {
			IrPattern::Variant { name, payloads } => IrPattern::Variant {
				name: name.clone(),
				payloads: (payloads.iter())
					.map(|p| match p {
						IrPattern::Bind(var, _)
							if !self.vars.get(var).is_some_and(|v| tokens_mention_ident(&text, &v.ident)) =>
						{
							IrPattern::Wildcard
						}
						p => p.clone(),
					})
					.collect(),
			},
			pat => pat.clone(),
		};
		match &unread {
			IrPattern::Variant { payloads, .. }
				if payloads.iter().all(|p| matches!(p, IrPattern::Wildcard)) =>
			{
				Ok((self.arm_head(&unread, scrutinee)?, size))
			}
			_ => Ok((head, size)),
		}
	}

	/// Bytes a variant takes at least. What varies is reserved by the codec of its payload.
	pub(super) fn reserve_arm(&self, blk: &Block) -> rust::Tokens {
		let least: usize = (blk.stmts.iter())
			.map(|stmt| match stmt {
				Stmt::Do(Op::CallEncode { ty, codec, val, .. }) => constant_len(&self.rt, codec, val)
					.unwrap_or_else(|| ahead::least_of(self.ctx, *ty)),
				_ => 0,
			})
			.sum();
		match least {
			0 | 1 => quote!(),
			n => quote!(output.reserve($(n.to_string()));),
		}
	}

	fn estimate_stmts(&mut self, stmts: &[Stmt]) -> Result<Estimate> {
		let mut parts = Vec::new();
		for stmt in stmts {
			let Stmt::Do(Op::CallEncode { ty, codec, val, .. }) = stmt else {
				continue;
			};
			if let Some(n) = constant_len(&self.rt, codec, val) {
				parts.push(Estimate { least: n, more: vec![] });
				continue;
			}
			let val = match val {
				IrExpr::Coerce { val, .. } => val.as_ref(),
				val => val,
			};
			let stored = match val {
				IrExpr::RecordField { base, .. } => matches!(base.as_ref(), IrExpr::SelfVal),
				IrExpr::Var(v) => self.vars.contains_key(v),
				_ => false,
			};
			parts.push(if stored {
				let v = self.emit_expr(val)?;
				let v = match val {
					IrExpr::RecordField { .. } if !v.is_ref => quote!(&$(v.tokens)),
					_ => self.as_ref(v),
				};
				let (place, _) = self.emit_recv(val)?;
				ahead::estimate(self.ctx, *ty, v, place)
			} else {
				Estimate {
					least: ahead::least_of(self.ctx, *ty),
					more: vec![],
				}
			});
		}
		Ok(ahead::sum(parts))
	}
}
