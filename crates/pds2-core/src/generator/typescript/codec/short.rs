use anyhow::Result;
use genco::prelude::*;

use crate::codec::shape::{Called, Part, short};
use crate::codec::{Block, ConstructKind, IrExpr, IrType, Op, Stmt, VarId};
use crate::generator::layout;
use crate::hir::TypeId;
use crate::lang::js;
use crate::specializer::Direction;

use super::{Mode, TsEmitter, Val};

impl TsEmitter<'_, '_> {
	/// Records of a few scalars are read and written where they are used.
	pub(super) fn emit_short(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		if self.ctx.wire.bit_sized() {
			return Ok(None);
		}
		match &blk.stmts[i] {
			Stmt::Do(Op::CallEncode { ty, codec, val, args })
				if args.is_empty()
					&& self.plain(*ty)
					&& let IrExpr::Coerce { val: of, ty: to } = val
					&& matches!(of.as_ref(), IrExpr::RecordField { base, .. } if matches!(base.as_ref(), IrExpr::SelfVal))
					&& self.ctx.core.types.nominal(*to).is_none()
					&& let Some(parts) = short(&self.rt, *ty, codec) =>
			{
				self.write_short(&parts, val, out)?;
			}
			Stmt::Let {
				var,
				name,
				ty: as_ty,
				op: Op::CallDecode { ty, nominal: None, codec, args },
			} if args.is_empty()
				&& self.plain(*ty)
				&& matches!(&blk.ret, IrExpr::Construct { kind: ConstructKind::Record(_), .. })
				&& short(&self.rt, *ty, codec).is_some() =>
			{
				let called = Called { ty: *ty, nominal: None, codec, args };
				let value = self.read_short(&called)?;
				self.take_before(out);
				let ident = self.declare(name);
				self.bind(*var, ident.clone(), as_ty.clone());
				out.push(layout::assign(quote!(const $ident), value, 1, quote!(;)));
			}
			_ => return Ok(None),
		}
		Ok(Some(1))
	}

	/// If nothing is required of the output or input of a type.
	fn plain(&self, ty: TypeId) -> bool {
		let direction = match self.mode {
			Mode::Decode => Direction::Input,
			_ => Direction::Output,
		};
		!self.ctx.core.names.requires(ty, direction)
	}

	fn write_short(&mut self, parts: &[Part], val: &IrExpr, out: &mut Vec<js::Tokens>) -> Result<()> {
		for part in parts {
			let val = part.of(val);
			match short(&self.rt, part.ty, part.codec) {
				Some(parts) => self.write_short(&parts, &val, out)?,
				None => out.extend(self.emit_call_encode(part.ty, part.codec, &val, &[])?),
			}
		}
		Ok(())
	}

	fn read_short(&mut self, called: &Called<'_>) -> Result<js::Tokens> {
		let Some(parts) = short(&self.rt, called.ty, called.codec) else {
			let io = self.io_ident.clone();
			return self.decode_call(called, quote!($io));
		};
		let mut fields = Vec::with_capacity(parts.len());
		for Part { name, ty, nominal, codec } in &parts {
			let tokens = self.read_short(&Called {
				ty: *ty,
				nominal: *nominal,
				codec,
				args: &[],
			})?;
			let var = VarId(u32::MAX - fields.len() as u32);
			let ty = IrType::Pds(nominal.unwrap_or(*ty));
			fields.push((name.clone(), var, Val { tokens, ty }));
		}
		let record = fields.iter().map(|(name, var, _)| (name.clone(), IrExpr::Var(*var))).collect();
		for (_, var, value) in fields {
			self.inlined.insert(var, value);
		}
		let built = self.emit_expr(&IrExpr::Construct {
			ty: called.ty,
			kind: ConstructKind::Record(record),
		})?;
		Ok(built.tokens)
	}
}
