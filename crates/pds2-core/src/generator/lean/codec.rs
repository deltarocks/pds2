use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use super::errors::{LeanErrors, is_bare};
use super::expr::{LeanEnv, PatternMode};
use crate::ast::Ident;
use crate::codec::shape::each_block;
use crate::codec::{
	BitPattern, Block, CodecError, CodecIr, CodecRuntime, Endian, IrConst, IrExpr, IrVisitor, Op,
	Stmt, walk_op,
};
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::expr::Elaborator;
use crate::specializer::model::{Tokens, ident, text};
use crate::specializer::{Scalar, Wire};

/// Lean 4 runtime namespace emitted inside `namespace Pds` whenever wire codecs are generated.
pub const LEAN_CODEC_PRELUDE: &str = include_str!("prelude.lean");

/// Collect all `(TypeId, codec)` pairs reachable from the initial root `(id, codec)` set.
pub fn collect_reachable(
	elab: &Elaborator,
	roots: &[(TypeId, &'static str)],
) -> Result<(BTreeMap<(TypeId, &'static str), CodecIr>, BTreeSet<TypeId>)> {
	let rt = CodecRuntime::new(elab);
	let mut lowered: BTreeMap<(TypeId, &'static str), CodecIr> = BTreeMap::new();
	let mut extra_types: BTreeSet<TypeId> = BTreeSet::new();
	let mut queue: Vec<(TypeId, &'static str)> = Vec::new();
	for &(id, codec) in roots {
		let resolved = elab.resolve(id);
		if !elab.types.is_void(resolved) {
			queue.push((resolved, codec));
		}
	}
	while let Some((id, codec)) = queue.pop() {
		let id = elab.resolve(id);
		if elab.types.is_void(id) || lowered.contains_key(&(id, codec)) {
			continue;
		}
		if !rt.has_lowering(id, codec) {
			continue;
		}
		let ir = (*rt.lower(id, codec)?).clone();
		let mut calls = Vec::new();
		collect_block_calls(&ir.encode, &mut calls);
		collect_block_calls(&ir.decode, &mut calls);
		for (callees_ty, callees_codec) in calls {
			let resolved = elab.resolve(callees_ty);
			if elab.reg.is_never(elab.types, resolved) {
				continue;
			}
			extra_types.insert(resolved);
			if !elab.types.is_void(resolved) && !lowered.contains_key(&(resolved, callees_codec)) {
				queue.push((resolved, callees_codec));
			}
		}
		lowered.insert((id, codec), ir);
	}
	Ok((lowered, extra_types))
}

/// Reading a type without values fails in place, with the error its codec fails with.
pub fn fail_in_place(elab: &Elaborator, ir: &CodecIr) -> Result<CodecIr> {
	let rt = CodecRuntime::new(elab);
	let mut ir = ir.clone();
	let mut failed = Ok(());
	each_block(&mut ir.decode, &mut |blk| {
		for (i, stmt) in blk.stmts.iter().enumerate() {
			let (Stmt::Let { op, .. } | Stmt::Do(op)) = stmt else {
				continue;
			};
			let Op::CallDecode {
				ty, codec, args, ..
			} = op
			else {
				continue;
			};
			let ty = elab.resolve(*ty);
			if !elab.reg.is_never(elab.types, ty) {
				continue;
			}
			match failure(&rt, ty, codec, args) {
				Ok(err) => {
					blk.stmts.truncate(i);
					blk.stmts.push(Stmt::Do(Op::Fail(err)));
					blk.ret = IrExpr::Const(IrConst::Unit);
				}
				Err(e) => failed = Err(e),
			}
			return;
		}
	});
	failed.map(|()| ir)
}

fn failure(
	rt: &CodecRuntime,
	ty: TypeId,
	codec: &'static str,
	args: &[(Ident, IrExpr)],
) -> Result<CodecError> {
	let ir = rt.lower(ty, codec)?;
	let [Stmt::Do(Op::Fail(err))] = ir.decode.stmts.as_slice() else {
		bail!("a type without values which does more than failing is not modelled");
	};
	let mut err = err.clone();
	if let CodecError::Thrown {
		value: Some(value), ..
	} = &mut err
		&& let IrExpr::Param(name) = value.as_ref()
	{
		let (_, arg) = (args.iter().find(|(n, _)| n == name))
			.ok_or_else(|| anyhow!("argument {name:?} of an error is not given"))?;
		*value = Box::new(arg.clone());
	}
	Ok(err)
}

/// Collect `CodecIr` for all types reachable from proof roots (`selection` / `totality`),
/// picking each type's natural wire codec when not explicitly requested.
pub fn collect_for_proofs(
	elab: &Elaborator,
	roots: &[TypeId],
	existing: &BTreeMap<(TypeId, &'static str), CodecIr>,
) -> Result<BTreeMap<TypeId, CodecIr>> {
	let rt = CodecRuntime::new(elab);
	let mut out: BTreeMap<TypeId, CodecIr> = BTreeMap::new();
	for (&(id, _), ir) in existing {
		out.entry(id).or_insert_with(|| ir.clone());
	}
	let mut visited: BTreeSet<TypeId> = BTreeSet::new();
	let mut queue: Vec<(TypeId, Option<&'static str>)> = roots
		.iter()
		.map(|&id| (elab.resolve(id), None))
		.collect();
	while let Some((id, hint)) = queue.pop() {
		let id = elab.resolve(id);
		if elab.types.is_void(id) || !visited.insert(id) {
			continue;
		}
		if let Some(ir) = out.get(&id) {
			let mut calls = Vec::new();
			collect_block_calls(&ir.encode, &mut calls);
			collect_block_calls(&ir.decode, &mut calls);
			for (child, codec) in calls {
				queue.push((elab.resolve(child), Some(codec)));
			}
			continue;
		}
		let codec = hint.filter(|c| rt.has_lowering(id, c)).or_else(|| {
			let TypeKind::Native(n) = &elab.types[id].kind else {
				return None;
			};
			let wire = crate::mir::domain::wire(elab.types, elab.reg, id)
				.unwrap_or(Wire::Bytes);
			let preferred = match wire {
				Wire::Bytes => "bytes",
				Wire::Bits => "bits",
			};
			if rt.has_lowering(id, preferred) {
				return Some(preferred);
			}
			elab.reg
				.codec_names_of(n)
				.into_iter()
				.find(|c| rt.has_lowering(id, c))
		});
		let Some(codec) = codec else {
			continue;
		};
		let ir = (*rt.lower(id, codec)?).clone();
		let mut calls = Vec::new();
		collect_block_calls(&ir.encode, &mut calls);
		collect_block_calls(&ir.decode, &mut calls);
		for (child, child_codec) in calls {
			queue.push((elab.resolve(child), Some(child_codec)));
		}
		out.insert(id, ir);
	}
	Ok(out)
}

fn collect_block_calls(blk: &Block, out: &mut Vec<(TypeId, &'static str)>) {
	struct CallCollector<'a>(&'a mut Vec<(TypeId, &'static str)>);
	impl IrVisitor for CallCollector<'_> {
		fn visit_op(&mut self, op: &Op) {
			if let Op::CallEncode { ty, codec, .. } | Op::CallDecode { ty, codec, .. } = op {
				self.0.push((*ty, *codec));
			}
			walk_op(self, op);
		}
	}
	blk.accept(&mut CallCollector(out));
}

fn block_needs_partial(blk: &Block) -> bool {
	struct PartialChecker(bool);
	impl IrVisitor for PartialChecker {
		fn visit_op(&mut self, op: &Op) {
			if self.0 {
				return;
			}
			if matches!(op, Op::While { .. } | Op::Loop { .. }) {
				self.0 = true;
				return;
			}
			walk_op(self, op);
		}
	}
	let mut c = PartialChecker(false);
	blk.accept(&mut c);
	c.0
}

pub struct LeanCodecEmitter<'a> {
	pub env: LeanEnv<'a>,
	pub errors: &'a LeanErrors,
}

impl<'a> LeanCodecEmitter<'a> {
	fn emit_error(&self, err: &CodecError, cur_ty: TypeId) -> Result<Tokens> {
		Ok(match err {
			CodecError::Runtime { name, fields, .. } => {
				let fields = (fields.iter())
					.map(|(_, e)| self.env.emit_codec_expr(e, cur_ty))
					.collect::<Result<Vec<_>>>()?;
				LeanErrors::runtime(name, fields)
			}
			CodecError::Thrown { ty, value, .. } => {
				let value = (value.as_ref())
					.filter(|_| !is_bare(self.env.types, *ty))
					.map(|e| self.env.emit_codec_expr(e, cur_ty))
					.transpose()?;
				self.errors.throw(&self.env, *ty, value)?
			}
			CodecError::VirtualFieldMismatch { field, .. } => {
				quote!((Codec.Error.virtualFieldMismatch $(format!("{:?}", field.as_str()))))
			}
			CodecError::Message(msg) => quote!((Codec.Error.other $(format!("{msg:?}")))),
		})
	}

	fn emit_pattern_lit(pat: &BitPattern) -> Tokens {
		quote!(([$(for b in pat.bits.iter() join(, ) => $(b.to_string()))], $(pat.lh.to_string())))
	}

	fn emit_block_lines(
		&self,
		blk: &Block,
		cur_ty: TypeId,
		wire: Wire,
		lines: &mut Vec<Tokens>,
	) -> Result<()> {
		let mut terminated = false;
		for stmt in &blk.stmts {
			match stmt {
				Stmt::Let { var, op, .. } => {
					let v = LeanEnv::var_tok(*var);
					match op {
						Op::Eval(e) => {
							let e_tok = self.env.emit_codec_expr(e, cur_ty)?;
							lines.push(quote!(let $v := $e_tok));
						}
						other => {
							let rhs = self.emit_op_expr(other, cur_ty, wire)?;
							lines.push(quote!(let $v $("←") $rhs));
						}
					}
				}
				Stmt::LetMut { var, ty, init, .. } => {
					let v = LeanEnv::var_tok(*var);
					let t = self.env.ir_type(ty)?;
					let init_tok = self.env.emit_codec_expr(init, cur_ty)?;
					lines.push(quote!(let mut $v : $t := $init_tok));
				}
				Stmt::Assign { var, val } => {
					let v = LeanEnv::var_tok(*var);
					let val_tok = self.env.emit_codec_expr(val, cur_ty)?;
					lines.push(quote!($v := $val_tok));
				}
				Stmt::Do(op) => {
					if matches!(op, Op::Eval(IrExpr::Const(IrConst::Unit))) {
						continue;
					}
					if matches!(op, Op::Fail(_)) {
						terminated = true;
					}
					self.emit_op_stmt(op, cur_ty, wire, lines)?;
				}
				Stmt::Break(_) => {
					lines.push(quote!(break));
					terminated = true;
				}
				Stmt::Continue => {
					lines.push(quote!(continue));
					terminated = true;
				}
			}
		}
		if !terminated {
			if matches!(blk.ret, IrExpr::Const(IrConst::Unit)) {
				lines.push(quote!(pure ()));
			} else {
				let ret = self.env.emit_codec_expr(&blk.ret, cur_ty)?;
				lines.push(quote!(pure ($ret)));
			}
		}
		Ok(())
	}

	fn emit_block(&self, blk: &Block, cur_ty: TypeId, wire: Wire) -> Result<Tokens> {
		let mut lines = Vec::new();
		self.emit_block_lines(blk, cur_ty, wire, &mut lines)?;
		Ok(quote!($(for l in lines join($['\r']) => $l)))
	}

	fn emit_nested_do(&self, blk: &Block, cur_ty: TypeId, wire: Wire) -> Result<Tokens> {
		let body = self.emit_block(blk, cur_ty, wire)?;
		Ok(quote! {
			(do
				$body)
		})
	}

	fn emit_op_stmt(
		&self,
		op: &Op,
		cur_ty: TypeId,
		wire: Wire,
		lines: &mut Vec<Tokens>,
	) -> Result<()> {
		match op {
			Op::Guard { cond, err } => {
				let c = self.env.emit_codec_expr(cond, cur_ty)?;
				let e = self.emit_error(err, cur_ty)?;
				lines.push(quote! {
					if !($c) then
						throw $e
				});
			}
			Op::Fail(err) => {
				let e = self.emit_error(err, cur_ty)?;
				lines.push(quote!(throw $e));
			}
			Op::NoteSkip(_) => {}
			Op::WithContext { body, .. } => {
				self.emit_block_lines(body, cur_ty, wire, lines)?;
			}
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(true)),
				then_blk,
				..
			} => {
				self.emit_block_lines(then_blk, cur_ty, wire, lines)?;
			}
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(false)),
				else_blk,
				..
			} => {
				self.emit_block_lines(else_blk, cur_ty, wire, lines)?;
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				let c = self.env.emit_codec_expr(cond, cur_ty)?;
				let then_tok = self.emit_block(then_blk, cur_ty, wire)?;
				if !else_blk.stmts.is_empty()
					|| !matches!(else_blk.ret, IrExpr::Const(IrConst::Unit))
				{
					let else_tok = self.emit_block(else_blk, cur_ty, wire)?;
					lines.push(quote! {
						if ($c) then
							$then_tok
						else
							$else_tok
					});
				} else {
					lines.push(quote! {
						if ($c) then
							$then_tok
					});
				}
			}
			Op::ForEach {
				list,
				item,
				index,
				body,
				..
			} => {
				let idx = LeanEnv::var_tok(*index);
				let it = LeanEnv::var_tok(*item);
				let list_tok = self.env.emit_codec_expr(list, cur_ty)?;
				let body_tok = self.emit_block(body, cur_ty, wire)?;
				lines.push(quote! {
					let mut $(&idx) : Int := 0
					for $it in ($list_tok) do
						$body_tok
						$(&idx) := $idx + 1
				});
			}
			Op::Repeat { count, index, body } => {
				let idx_name = LeanEnv::var_name(*index);
				let idx = text(idx_name.clone());
				let idx_n = text(format!("{idx_name}_n"));
				let count_tok = self.env.emit_codec_expr(count, cur_ty)?;
				let body_tok = self.emit_block(body, cur_ty, wire)?;
				lines.push(quote! {
					for $(&idx_n) in List.range ($count_tok).toNat do
						let $idx : Int := Int.ofNat $idx_n
						$body_tok
				});
			}
			Op::While { cond, body } => {
				let c = self.env.emit_codec_expr(cond, cur_ty)?;
				let body_tok = self.emit_block(body, cur_ty, wire)?;
				lines.push(quote! {
					while ($c) do
						$body_tok
				});
			}
			Op::Loop { body } => {
				let body_tok = self.emit_block(body, cur_ty, wire)?;
				lines.push(quote! {
					repeat do
						$body_tok
				});
			}
			Op::Match { scrutinee, arms } => {
				let scr = self.env.emit_codec_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee, IrExpr::SelfVal).then_some(cur_ty);
				let mut arm_toks = Vec::with_capacity(arms.len());
				for (pat, blk) in arms {
					let pat_tok = self.env.emit_pattern(pat, PatternMode::Codec, scr_ty)?;
					let body_tok = self.emit_block(blk, cur_ty, wire)?;
					arm_toks.push(quote! {
						| $pat_tok =>
							$body_tok
					});
				}
				lines.push(quote! {
					match ($scr) with
					$(for a in arm_toks join($['\r']) => $a)
				});
			}
			other => {
				let expr = self.emit_op_expr(other, cur_ty, wire)?;
				match other {
					Op::ReadBytes(_)
					| Op::ReadRestBytes
					| Op::ReadFixed { .. }
					| Op::Utf8Decode(_)
					| Op::ReadBits(_)
					| Op::ReadRestBits
					| Op::ChooseBitPattern { .. }
					| Op::CallDecode { .. }
					| Op::Remaining
					| Op::MeasureRead { .. }
					| Op::MeasureWriteLen { .. }
					| Op::CaptureEncode { .. }
					| Op::DecodeFrom { .. }
					| Op::TryCommit { .. }
					| Op::PeekAndConsume { .. } => {
						lines.push(quote!(let _ $("←") $expr));
					}
					_ => {
						lines.push(expr);
					}
				}
			}
		}
		Ok(())
	}

	fn emit_op_expr(&self, op: &Op, cur_ty: TypeId, wire: Wire) -> Result<Tokens> {
		Ok(match op {
			Op::Eval(e) => quote!(pure ($(self.env.emit_codec_expr(e, cur_ty)?))),
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(true)),
				then_blk,
				..
			} => self.emit_nested_do(then_blk, cur_ty, wire)?,
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(false)),
				else_blk,
				..
			} => self.emit_nested_do(else_blk, cur_ty, wire)?,
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				let c = self.env.emit_codec_expr(cond, cur_ty)?;
				let t = self.emit_block(then_blk, cur_ty, wire)?;
				let e = self.emit_block(else_blk, cur_ty, wire)?;
				quote! {
					(if ($c) then (do
						$t)
					else (do
						$e))
				}
			}
			Op::Match { scrutinee, arms } => {
				let scr = self.env.emit_codec_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee, IrExpr::SelfVal).then_some(cur_ty);
				let mut out = quote!($("(")match ($scr) with);
				out.indent();
				for (i, (pat, blk)) in arms.iter().enumerate() {
					let pat_tok = self.env.emit_pattern(pat, PatternMode::Codec, scr_ty)?;
					let body = self.emit_block(blk, cur_ty, wire)?;
					let close = if i + 1 == arms.len() { "))" } else { ")" };
					out.push();
					quote_in! { out =>
						| $pat_tok => $("(")do
							$body$close
					};
				}
				out.unindent();
				out
			}
			Op::Fail(err) => quote!(throw $(self.emit_error(err, cur_ty)?)),
			Op::Guard { cond, err } => {
				let c = self.env.emit_codec_expr(cond, cur_ty)?;
				let e = self.emit_error(err, cur_ty)?;
				quote!((if !($c) then throw $e else pure ()))
			}
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => {
				let expected = LeanErrors::runtime(match_runtime, Vec::new());
				let repl = self.emit_error(new_err, cur_ty)?;
				let b = self.emit_nested_do(body, cur_ty, wire)?;
				quote!(Codec.mapErr $expected $repl $b)
			}
			Op::WithContext { body, .. } => self.emit_nested_do(body, cur_ty, wire)?,
			Op::NoteSkip(_) => quote!(pure ()),
			Op::CheckPart {
				ty,
				codec,
				args,
				part,
				missing,
			} => {
				let read = self.emit_op_expr(
					&Op::CallDecode {
						ty: *ty,
						nominal: None,
						codec,
						args: args.clone(),
					},
					cur_ty,
					wire,
				)?;
				let part = self.env.emit_codec_expr(part, cur_ty)?;
				let missing = match missing {
					Some(ty) => self.errors.is(&self.env, *ty)?,
					None => quote!((fun _ => false)),
				};
				quote!(Codec.checkPart ($read) $missing ($part))
			}

			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => {
				let target = self.env.elab.resolve(*ty);
				if self.env.types.is_void(target) {
					return Ok(quote!(pure ()));
				}
				let ty_name = self.env.ty_name(target)?;
				let mut arg_toks = Vec::with_capacity(self.env.types[target].params.len() + 1);
				for (param, _) in &self.env.types[target].params {
					let arg = args
						.iter()
						.find(|(n, _)| n == param)
						.map(|(_, e)| e)
						.ok_or_else(|| {
							anyhow!(
								"call to {}.encode_{codec}_m missing param {:?}",
								self.env.types[target].name.readable_name(),
								param
							)
						})?;
					arg_toks.push(quote!(($(self.env.emit_codec_expr(arg, cur_ty)?))));
				}
				arg_toks.push(quote!(($(self.env.emit_codec_expr(val, cur_ty)?))));
				quote!($ty_name.encode_$(*codec)_m $(for a in arg_toks join($[' ']) => $a))
			}
			Op::CallDecode {
				ty, codec, args, ..
			} => {
				let target = self.env.elab.resolve(*ty);
				if self.env.types.is_void(target) {
					return Ok(quote!(pure ()));
				}
				let ty_name = self.env.ty_name(target)?;
				let mut arg_toks = Vec::with_capacity(self.env.types[target].params.len());
				for (param, _) in &self.env.types[target].params {
					let arg = args
						.iter()
						.find(|(n, _)| n == param)
						.map(|(_, e)| e)
						.ok_or_else(|| {
							anyhow!(
								"call to {}.decode_{codec} missing param {:?}",
								self.env.types[target].name.readable_name(),
								param
							)
						})?;
					arg_toks.push(quote!(($(self.env.emit_codec_expr(arg, cur_ty)?))));
				}
				quote!($ty_name.decode_$(*codec)$(for a in arg_toks => $[' ']$a))
			}

			Op::Remaining => match wire {
				Wire::Bytes => quote!(Codec.remainingBytes),
				Wire::Bits => quote!(Codec.remainingBits),
			},
			Op::SubInput { len, body } => {
				let f = match wire {
					Wire::Bytes => "Codec.subBytes",
					Wire::Bits => "Codec.subBits",
				};
				let l = self.env.emit_codec_expr(len, cur_ty)?;
				let b = self.emit_nested_do(body, cur_ty, wire)?;
				quote!($f ($l).toNat $b)
			}
			Op::CaptureEncode { wire: inner, body } => {
				let f = match inner {
					Wire::Bytes => "Codec.captureBytes",
					Wire::Bits => "Codec.captureBits",
				};
				let b = self.emit_block(body, cur_ty, *inner)?;
				quote! {
					MonadExcept.ofExcept ($f (do
						$b))
				}
			}
			Op::DecodeFrom {
				wire: inner,
				buf,
				body,
			} => {
				let f = match inner {
					Wire::Bytes => "Codec.decodeFromBytes",
					Wire::Bits => "Codec.decodeFromBits",
				};
				let buf_tok = self.env.emit_codec_expr(buf, cur_ty)?;
				let b = self.emit_block(body, cur_ty, *inner)?;
				quote! {
					MonadExcept.ofExcept ($f ($buf_tok) (do
						$b))
				}
			}
			Op::MeasureRead { body } => {
				let f = match wire {
					Wire::Bytes => "Codec.measureReadBytes",
					Wire::Bits => "Codec.measureReadBits",
				};
				let b = self.emit_nested_do(body, cur_ty, wire)?;
				quote!($f $b)
			}
			Op::MeasureWriteLen { body } => {
				let f = match wire {
					Wire::Bytes => "Codec.measureWriteBytes",
					Wire::Bits => "Codec.measureWriteBits",
				};
				let b = self.emit_nested_do(body, cur_ty, wire)?;
				quote!($f $b)
			}
			Op::TryCommit { body } => {
				let b = self.emit_nested_do(body, cur_ty, wire)?;
				quote!(Codec.tryCommit $b)
			}
			Op::PeekAndConsume { rest_var, body } => {
				let f = match wire {
					Wire::Bytes => "Codec.peekAndConsumeBytes",
					Wire::Bits => "Codec.peekAndConsumeBits",
				};
				let rv = LeanEnv::var_tok(*rest_var);
				let b = self.emit_block(body, cur_ty, wire)?;
				quote! {
					$f (fun $rv => do
						$b)
				}
			}

			Op::WriteBytes(e) => quote!(Codec.writeBytes ($(self.env.emit_codec_expr(e, cur_ty)?))),
			Op::ReadBytes(len) => {
				quote!(Codec.readBytes ($(self.env.emit_codec_expr(len, cur_ty)?)).toNat)
			}
			Op::ReadRestBytes => quote!(Codec.readRestBytes),
			Op::WriteFixed {
				scalar,
				endian,
				val,
			} => {
				let be = (*endian == Endian::Be).to_string();
				let v = self.env.emit_codec_expr(val, cur_ty)?;
				match scalar {
					Scalar::Bool => quote!(Codec.writeFixedBool ($v) $be),
					Scalar::U8 | Scalar::I8 => quote!(Codec.writeFixedInt ($v) 1 $be),
					Scalar::U16 | Scalar::I16 => quote!(Codec.writeFixedInt ($v) 2 $be),
					Scalar::U32 | Scalar::I32 => quote!(Codec.writeFixedInt ($v) 4 $be),
					Scalar::U64 | Scalar::I64 => quote!(Codec.writeFixedInt ($v) 8 $be),
					Scalar::F32 => quote!(Codec.writeFixedF32 ($v) $be),
					Scalar::F64 => quote!(Codec.writeFixedF64 ($v) $be),
					s => bail!("unsupported fixed scalar {s:?} in Lean"),
				}
			}
			Op::ReadFixed { scalar, endian } => {
				let be = (*endian == Endian::Be).to_string();
				match scalar {
					Scalar::Bool => quote!(Codec.readFixedBool $be),
					Scalar::U8 => quote!(Codec.readFixedInt 1 false $be),
					Scalar::I8 => quote!(Codec.readFixedInt 1 true $be),
					Scalar::U16 => quote!(Codec.readFixedInt 2 false $be),
					Scalar::I16 => quote!(Codec.readFixedInt 2 true $be),
					Scalar::U32 => quote!(Codec.readFixedInt 4 false $be),
					Scalar::I32 => quote!(Codec.readFixedInt 4 true $be),
					Scalar::U64 => quote!(Codec.readFixedInt 8 false $be),
					Scalar::I64 => quote!(Codec.readFixedInt 8 true $be),
					Scalar::F32 => quote!(Codec.readFixedF32 $be),
					Scalar::F64 => quote!(Codec.readFixedF64 $be),
					s => bail!("unsupported fixed scalar {s:?} in Lean"),
				}
			}
			Op::Utf8Decode(e) => {
				quote!(MonadExcept.ofExcept (Codec.utf8Decode ($(self.env.emit_codec_expr(e, cur_ty)?))))
			}

			Op::WriteBits { val, count } => {
				let v = self.env.emit_codec_expr(val, cur_ty)?;
				let c = self.env.emit_codec_expr(count, cur_ty)?;
				quote!(Codec.writeBits ($v) ($c).toNat)
			}
			Op::ReadBits(count) => {
				quote!(Codec.readBits ($(self.env.emit_codec_expr(count, cur_ty)?)).toNat)
			}
			Op::WriteZeroBits(count) => {
				quote!(Codec.writeZeroBits ($(self.env.emit_codec_expr(count, cur_ty)?)).toNat)
			}
			Op::SkipBits(count) => {
				quote!(Codec.skipBits ($(self.env.emit_codec_expr(count, cur_ty)?)).toNat)
			}
			Op::ReadRestBits => quote!(Codec.readRestBits),
			Op::WriteBitPattern(pat) => {
				quote!(Codec.writeBitPattern [$(for b in pat.bits.iter() join(, ) => $(b.to_string()))] $(pat.lh.to_string()))
			}
			Op::ChooseBitPattern(patterns) => {
				let pats: Vec<Tokens> = patterns.iter().map(Self::emit_pattern_lit).collect();
				quote!(Codec.chooseBitPattern [$(for p in pats join(, ) => $p)])
			}
			Op::WriteCsn1Padding { extra_bits } => match extra_bits {
				None => quote!(Codec.writeCsn1Padding Option.none),
				Some(e) => {
					let e_tok = self.env.emit_codec_expr(e, cur_ty)?;
					quote!(Codec.writeCsn1Padding (Option.some ($e_tok).toNat))
				}
			},

			Op::Extern { op, .. } => {
				bail!("extern codec op {:?} is not yet supported in Lean", op.name())
			}

			Op::ForEach { .. } | Op::Repeat { .. } | Op::While { .. } | Op::Loop { .. } => {
				let mut lines = Vec::new();
				self.emit_op_stmt(op, cur_ty, wire, &mut lines)?;
				quote! {
					(do
						$(for l in lines join($['\r']) => $l))
				}
			}
		})
	}

	/// Emit `encode_<codec>_m`, `encode_<codec>`, and `decode_<codec>` for a lowered `CodecIr`.
	pub fn emit_codec_ir(
		&self,
		id: TypeId,
		codec: &'static str,
		ir: &CodecIr,
		force_partial: bool,
	) -> Result<Tokens> {
		let ty_name = self.env.ty_name(id)?;
		let mut params = Tokens::new();
		for (p, pty) in &ir.params {
			let pn = ident(p.as_str());
			let pt = self.env.ty_name(*pty)?;
			params.space();
			quote_in!(params => ($pn : $pt));
		}
		let mut param_args = Tokens::new();
		for (p, _) in &ir.params {
			param_args.space();
			quote_in!(param_args => $(ident(p.as_str())));
		}
		let (enc_m, dec_m, out_ty, run_enc) = match ir.wire {
			Wire::Bytes => (
				"Codec.EncodeBytesM",
				"Codec.BytesM",
				"List UInt8",
				"Codec.runEncodeBytes",
			),
			Wire::Bits => (
				"Codec.EncodeBitsM",
				"Codec.BitsM",
				"List Bool",
				"Codec.runEncodeBits",
			),
		};

		let enc_kw = if force_partial || block_needs_partial(&ir.encode) {
			"partial def"
		} else {
			"def"
		};
		let dec_kw = if force_partial || block_needs_partial(&ir.decode) {
			"partial def"
		} else {
			"def"
		};

		let enc_body = self.emit_block(&ir.encode, id, ir.wire)?;
		let dec_body = self.emit_block(&ir.decode, id, ir.wire)?;

		Ok(quote! {
			$enc_kw $(&ty_name).encode_$(codec)_m$(&params) (self : $(&ty_name)) : $enc_m Unit := do
				$enc_body
			$['\n']
			def $(&ty_name).encode_$(codec)$(&params) (self : $(&ty_name)) : Except Codec.Error ($out_ty) :=
				$run_enc ($(&ty_name).encode_$(codec)_m$param_args self)
			$['\n']
			$dec_kw $(&ty_name).decode_$(codec)$params : $dec_m $ty_name := do
				$dec_body
		})
	}
}
