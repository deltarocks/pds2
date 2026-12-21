use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::{BinOp, Ident};
use crate::codec::{
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, ConstructKind, Endian, FloatTy, IntBinOp,
	IntRange, IrConst, IrExpr, IrPattern, IrType, IrVisitor, Op, RangeEnv, Stmt, VarId, walk_op,
};
use crate::codec::opt::is_pure_expr;
use crate::generator::common::{
	block_diverges, block_is_fail, can_negate_cleanly, collect_byte_inspected_vars,
	collect_pattern_vars, expr_uses_param, is_atomic_expr, is_logic_operand,
	match_len_encode_stmt, negate_cmp, repeat_decode_min_size, resolve_alias, resolve_struct_ir,
	scalar_of, var_used_in_size_stmts, var_used_in_stmts_or_expr,
};
use crate::hir::TypeId;
use crate::lang::js;
use crate::mir::TypeKind;
use crate::specializer::ts::typed_array;
use crate::specializer::{CodecCx, Direction, EncodeCheck, Scalar, TsCodecCx, Wire};
use crate::struct_ir::{FieldDefault, SparseField, StructIr, SumRepr, Type as StructType};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
	Encode,
	Decode,
	Size,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WireTarget {
	Outer(Wire),
	InlineBits,
}

impl WireTarget {
	fn wire(self) -> Wire {
		match self {
			Self::Outer(w) => w,
			Self::InlineBits => Wire::Bits,
		}
	}
}

/// JS/TS integer representation selected from cross-platform `IntRange`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TsInt {
	Number,
	BigInt,
}

impl TsInt {
	/// Safe non-negative range for JS array/buffer lengths (`0..=2^50 - 1`),
	/// leaving headroom below `Number.MAX_SAFE_INTEGER` for alignment/offset arithmetic.
	const JS_LEN: IntRange = IntRange::new(0, (1i128 << 50) - 1);

	const fn from_range(r: IntRange) -> Self {
		if r.fits(IntRange::JS_SAFE) {
			Self::Number
		} else {
			Self::BigInt
		}
	}

	const fn range(self) -> IntRange {
		match self {
			Self::Number => IntRange::JS_SAFE,
			Self::BigInt => IntRange::I128,
		}
	}

	const fn common(a: Self, b: Self) -> Self {
		match (a, b) {
			(Self::Number, Self::Number) => Self::Number,
			_ => Self::BigInt,
		}
	}
}

#[derive(Clone)]
struct Val {
	tokens: js::Tokens,
	ty: IrType,
}

#[derive(Clone)]
struct VarInfo {
	ident: String,
	ty: IrType,
}

pub fn emit_functions(ctx: &TsCodecCx) -> Result<js::Tokens> {
	let rt = CodecRuntime::new(ctx.core.elab);
	let ir = rt.lower(ctx.core.id, ctx.codec())?;
	let sir = resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let is_never = sir.is_never();

	let pinput = &ctx.input();
	let poutput = &ctx.output();
	let de_params = ctx.de_params(quote!(input: $pinput));

	let ser_body = if is_never {
		quote!(throw new Error("unreachable: never type");)
	} else {
		let mut em = TsEmitter::new(ctx, Mode::Encode, &ir.encode);
		em.emit_block_stmts(&ir.encode)?
	};

	let de_body = {
		let mut em = TsEmitter::new(ctx, Mode::Decode, &ir.decode);
		if block_diverges(&ir.decode) {
			em.emit_block_stmts(&ir.decode)?
		} else {
			let (stmts, ret) = em.emit_block_parts(&ir.decode)?;
			let ret_tok = ret.tokens;
			quote! {
				$stmts
				return $ret_tok;
			}
		}
	};

	let size_body = if is_never {
		quote!(throw new Error("unreachable: never type");)
	} else {
		let mut em = TsEmitter::new(ctx, Mode::Size, &ir.encode);
		let body = em.emit_block_stmts(&ir.encode)?;
		quote! {
			let __size = 0;
			$body
			return __size;
		}
	};

	Ok(quote! {
		export function $(ctx.func("serialize"))(_0: Ty, output: $poutput): void {
			$ser_body
		}

		export function $(ctx.func("deserialize"))$de_params: Ty {
			$de_body
		}

		export function $(ctx.func("size_of"))(_0: Ty$(ctx.size_context())): number {
			$size_body
		}
	})
}

struct TsEmitter<'c, 'a> {
	ctx: &'c TsCodecCx<'c, 'a>,
	mode: Mode,
	target: WireTarget,
	vars: BTreeMap<VarId, VarInfo>,
	param_vars: BTreeSet<VarId>,
	byte_inspected_vars: BTreeSet<VarId>,
	real_bytes_vars: BTreeSet<VarId>,
	immut_idents: BTreeSet<String>,
	size_ctx: Option<js::Tokens>,
	io_ident: String,
	tmp: usize,
	range_env: RangeEnv,
}

impl<'c, 'a> TsEmitter<'c, 'a> {
	fn new(ctx: &'c TsCodecCx<'c, 'a>, mode: Mode, root: &Block) -> Self {
		let io_ident = match mode {
			Mode::Encode => "output".to_owned(),
			Mode::Decode => "input".to_owned(),
			Mode::Size => "__size".to_owned(),
		};
		let byte_inspected_vars = collect_byte_inspected_vars(root);
		let range_env = RangeEnv::new(
			root,
			Some(ctx.core.id),
			ctx.core.params.iter().map(|(n, t)| (n.clone(), *t)),
			ctx.core.types,
			ctx.core.elab.reg,
		);
		let mut immut_idents = BTreeSet::new();
		immut_idents.insert("_0".to_owned());
		Self {
			ctx,
			mode,
			target: WireTarget::Outer(ctx.wire),
			vars: BTreeMap::new(),
			param_vars: BTreeSet::new(),
			byte_inspected_vars,
			real_bytes_vars: BTreeSet::new(),
			immut_idents,
			size_ctx: None,
			io_ident,
			tmp: 0,
			range_env,
		}
	}

	fn expr_range(&self, expr: &IrExpr) -> IntRange {
		if let IrExpr::TupleGet { tuple, index } = expr
			&& let IrExpr::Var(v) = tuple.as_ref()
			&& let Some(info) = self.vars.get(v)
			&& let IrType::Tuple(ts) = &info.ty
			&& let Some(IrType::Int(r)) = ts.get(*index)
		{
			return *r;
		}
		let r = self
			.range_env
			.expr_range(expr, self.ctx.core.types, self.ctx.core.elab.reg);
		if matches!(expr, IrExpr::Len(_)) && r == IntRange::U63 {
			TsInt::JS_LEN
		} else {
			r
		}
	}

	fn op_range(&self, op: &Op) -> IntRange {
		let r = self
			.range_env
			.op_range(op, self.ctx.core.types, self.ctx.core.elab.reg);
		if matches!(op, Op::Remaining | Op::MeasureWriteLen { .. }) && r == IntRange::U63 {
			TsInt::JS_LEN
		} else {
			r
		}
	}

	fn val_ts_int(v: &Val) -> Option<TsInt> {
		match v.ty {
			IrType::Int(r) => Some(TsInt::from_range(r)),
			_ => None,
		}
	}

	fn emit_int_lit(n: i128, target: TsInt) -> js::Tokens {
		match target {
			TsInt::Number => quote!($(n.to_string())),
			TsInt::BigInt => quote!($(format!("{n}n"))),
		}
	}

	fn cast_val_to_int(&self, v: Val, target: TsInt) -> js::Tokens {
		let cur = Self::val_ts_int(&v);
		let vt = v.tokens;
		match (cur, target) {
			(Some(a), b) if a == b => vt,
			(_, TsInt::Number) => quote!(Number($vt)),
			(_, TsInt::BigInt) => quote!(BigInt($vt)),
		}
	}

	fn emit_int_as(&mut self, expr: &IrExpr, target: TsInt) -> Result<js::Tokens> {
		if let Some(n) = const_int_of(expr)
			&& (target == TsInt::BigInt || IntRange::JS_SAFE.contains(n))
		{
			return Ok(Self::emit_int_lit(n, target));
		}
		let v = self.emit_expr(expr)?;
		Ok(self.cast_val_to_int(v, target))
	}

	fn emit_js_number(&mut self, expr: &IrExpr) -> Result<js::Tokens> {
		self.emit_int_as(expr, TsInt::Number)
	}

	fn is_real_bytes(&self, expr: &IrExpr) -> bool {
		match expr {
			IrExpr::Var(v) => self.real_bytes_vars.contains(v),
			IrExpr::AsBytes(inner) => self.is_real_bytes(inner),
			_ => false,
		}
	}

	fn fresh(&mut self, prefix: &str) -> String {
		let n = self.tmp;
		self.tmp += 1;
		format!("__{prefix}_{n}")
	}

	fn var_ident(var: VarId, hint: &str) -> String {
		let clean: String = hint
			.chars()
			.map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
			.collect();
		if clean.is_empty() {
			format!("__v{}", var.0)
		} else {
			format!("__v{}_{clean}", var.0)
		}
	}

	fn struct_ir(&self, id: TypeId) -> StructIr {
		resolve_struct_ir(self.ctx.core.types, self.ctx.core.elab.reg, id)
	}

	fn unwrap_transparent(&self, mut id: TypeId) -> TypeId {
		for _ in 0..16 {
			let r = resolve_alias(self.ctx.core.types, id);
			if let Some(inner) = self.struct_ir(r).ty.as_transparent() {
				id = inner;
			} else {
				return r;
			}
		}
		resolve_alias(self.ctx.core.types, id)
	}

	fn ts_ty(&self, ty: &IrType) -> js::Tokens {
		match ty {
			IrType::Int(r) => match TsInt::from_range(*r) {
				TsInt::Number => quote!(number),
				TsInt::BigInt => quote!(bigint),
			},
			IrType::Float(_) => quote!(number),
			IrType::Bool => quote!(boolean),
			IrType::Bytes => {
				if self.mode == Mode::Size {
					quote!(number)
				} else {
					quote!(Uint8Array)
				}
			}
			IrType::Bits => {
				if self.mode == Mode::Size {
					quote!(number)
				} else {
					quote!({ bytes: Uint8Array; len: number })
				}
			}
			IrType::String => quote!(string),
			IrType::List(inner) => quote!(Array<$(self.ts_ty(inner))>),
			IrType::Option(inner) => quote!($(self.ts_ty(inner)) | null),
			IrType::Tuple(ts) => quote!([$(for t in ts join(, ) => $(self.ts_ty(t)))]),
			IrType::Unit => quote!(void),
			IrType::Pds(id) => {
				if !id.is_valid() {
					quote!(unknown)
				} else {
					self.ctx.core.names.ty(*id)
				}
			}
		}
	}

	fn is_map_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(id) if self.struct_ir(*id).ty.as_map().is_some())
	}

	fn perror(&self) -> js::Tokens {
		self.ctx.core.runtime("errors")
	}

	fn emit_error(&mut self, err: &CodecError) -> Result<js::Tokens> {
		let perror = self.perror();
		Ok(match err {
			CodecError::Runtime { name, fields, .. } => {
				if fields.is_empty() {
					quote!(new $perror.$(*name).Error())
				} else {
					let mut field_toks = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						field_toks.push(quote!($(*fname): $(v.tokens)));
					}
					quote!(new $perror.$(*name).Error({ $(for f in field_toks join(, ) => $f) }))
				}
			}
			CodecError::Thrown { ty, value, .. } => {
				let ctor = self.ctx.core.names.item(*ty, "Error");
				if let Some(val_expr) = value {
					let v = self.emit_expr(val_expr)?;
					quote!(new $ctor($(v.tokens)))
				} else {
					quote!(new $ctor())
				}
			}
			CodecError::VirtualFieldMismatch { .. } => {
				quote!(new $perror.VirtualFieldMismatch.Error())
			}
			CodecError::Message(_) => {
				quote!(new $perror.InvalidLength.Error())
			}
		})
	}

	fn emit_block_stmts(&mut self, blk: &Block) -> Result<js::Tokens> {
		let mut out = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
			if self.mode == Mode::Encode
				&& self.target == WireTarget::Outer(Wire::Bytes)
				&& let Stmt::Let {
					var: b,
					op: Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					},
					..
				} = &blk.stmts[i]
			{
				let matched = if i + 2 < blk.stmts.len()
					&& let Some((len_ty, len_codec)) =
						match_len_encode_stmt(&blk.stmts[i + 1], *b)
					&& matches!(
						&blk.stmts[i + 2],
						Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if *v == *b
					)
					&& !var_used_in_stmts_or_expr(*b, &blk.stmts[i + 3..], &blk.ret)
				{
					Some((None, len_ty, len_codec, 3usize))
				} else if i + 3 < blk.stmts.len()
					&& matches!(&blk.stmts[i + 1], Stmt::Do(Op::CallEncode { .. }))
					&& !var_used_in_stmts_or_expr(
						*b,
						&blk.stmts[i + 1..i + 2],
						&IrExpr::Const(IrConst::Unit),
					)
					&& let Some((len_ty, len_codec)) =
						match_len_encode_stmt(&blk.stmts[i + 2], *b)
					&& matches!(
						&blk.stmts[i + 3],
						Stmt::Do(Op::WriteBytes(IrExpr::Var(v))) if *v == *b
					)
					&& !var_used_in_stmts_or_expr(*b, &blk.stmts[i + 4..], &blk.ret)
				{
					Some((Some(&blk.stmts[i + 1]), len_ty, len_codec, 4usize))
				} else {
					None
				};
				if let Some((prefix_stmt, len_ty, len_codec, step)) = matched {
					if let Some(ps) = prefix_stmt {
						let tok = self.emit_stmt(ps)?;
						if !tok.is_empty() {
							out.push(tok);
						}
					}
					let sz_ident = self.fresh("len");
					let sink = if self.io_ident == "output" {
						self.ctx.sink()
					} else {
						let io = &self.io_ident;
						quote!($io)
					};
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Size);
					let prev_ctx = self.size_ctx.replace(sink);
					let sz_body = self.emit_block_stmts(body)?;
					self.size_ctx = prev_ctx;
					self.mode = prev_mode;
					self.io_ident = prev_io;
					let len_val = if matches!(
						scalar_of(self.ctx.core.types, resolve_alias(self.ctx.core.types, len_ty)),
						Some(Scalar::I64 | Scalar::U64)
					) {
						quote!(BigInt($(&sz_ident)))
					} else {
						quote!($(&sz_ident))
					};
					let len_val = self.brand_nominal(len_ty, len_val);
					let len_ser = if len_codec == self.ctx.codec() {
						self.ctx.core.names.serialize(len_ty)
					} else {
						self.ctx.core.names.codec_fn(len_ty, "serialize", Some(len_codec))
					};
					let io = &self.io_ident;
					let sz_ident_ref = &sz_ident;
					out.push(quote! {
						let $sz_ident_ref = 0;
						$sz_body
						$len_ser($len_val, $io);
					});
					let enc_body = self.emit_block_stmts(body)?;
					if !enc_body.is_empty() {
						out.push(enc_body);
					}
					i += step;
					continue;
				}
			}
			if self.mode == Mode::Size
				&& let Stmt::Let {
					var,
					op: Op::Eval(e),
					..
				} = &blk.stmts[i]
				&& is_pure_expr(e)
				&& !var_used_in_size_stmts(*var, &blk.stmts[i + 1..], &blk.ret)
			{
				i += 1;
				continue;
			}
			let tok = self.emit_stmt(&blk.stmts[i])?;
			if !tok.is_empty() {
				out.push(tok);
			}
			i += 1;
		}
		Ok(quote!($(for s in out join($['\r']) => $s)))
	}

	fn emit_block_parts(&mut self, blk: &Block) -> Result<(js::Tokens, Val)> {
		let stmts = self.emit_block_stmts(blk)?;
		let ret = self.emit_expr(&blk.ret)?;
		Ok((stmts, ret))
	}

	fn emit_stmt(&mut self, stmt: &Stmt) -> Result<js::Tokens> {
		match stmt {
			Stmt::Let { var, name, ty, op } => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(quote!());
				}
				let ident = Self::var_ident(*var, name);
				if self.mode == Mode::Size
					&& self.byte_inspected_vars.contains(var)
					&& let Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					} = op
				{
					let cap = self.fresh("cap");
					let out_ty = self.ctx.core.runtime("Output");
					let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Encode);
					let prev_target =
						std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.mode = prev_mode;
					self.target = prev_target;
					self.real_bytes_vars.insert(*var);
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: IrType::Bytes,
						},
					);
					let cap = &cap;
					return Ok(quote! {
						const $cap = new $out_ty();
						$body_tok
						const $ident = $cap.into_inner();
					});
				}
				let (setup, val) = self.emit_op_value(op, Some(ty))?;
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid()) {
					val.ty.clone()
				} else if self.is_map_type(&val.ty) && matches!(ty, IrType::List(_)) {
					val.ty.clone()
				} else if matches!(
					val.ty,
					IrType::Int(_) | IrType::Float(_) | IrType::Tuple(_)
				) {
					val.ty.clone()
				} else {
					ty.clone()
				};
				if let IrType::Int(decl_r) = ty {
					let inferred = self.op_range(op);
					let range = inferred.intersect(*decl_r).unwrap_or(inferred);
					self.range_env.set_var(*var, range);
				} else if let IrType::Pds(id) = &actual_ty {
					self.range_env.set_pds_var(*var, *id);
				}
				let vt = val.tokens;
				let val_str = vt.to_string().unwrap_or_default();
				let trimmed = val_str.trim();
				if self.immut_idents.contains(trimmed) {
					self.vars.insert(
						*var,
						VarInfo {
							ident: trimmed.to_owned(),
							ty: actual_ty,
						},
					);
					return Ok(setup);
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
					},
				);
				if setup.is_empty() {
					Ok(quote!(const $ident = $vt;))
				} else {
					Ok(quote! {
						$setup
						const $ident = $vt;
					})
				}
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let ident = Self::var_ident(*var, name);
				let (init_tok, stored_ty) = match ty {
					IrType::Int(r) => {
						let target = TsInt::from_range(*r);
						(self.emit_int_as(init, target)?, IrType::Int(target.range()))
					}
					_ => (self.emit_expr(init)?.tokens, ty.clone()),
				};
				let ts_ty = self.ts_ty(&stored_ty);
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: stored_ty,
					},
				);
				Ok(quote!(let $ident: $ts_ty = $init_tok;))
			}
			Stmt::Assign { var, val } => {
				let info = self
					.vars
					.get(var)
					.cloned()
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
				{
					let item_v = self.emit_expr(item)?;
					return Ok(quote!($(info.ident).push($(item_v.tokens));));
				}
				let tok = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, TsInt::from_range(r))?,
					_ => self.emit_expr(val)?.tokens,
				};
				Ok(quote!($(info.ident) = $tok;))
			}
			Stmt::Do(op) => self.emit_op_stmt(op),
			Stmt::Break(_) => Ok(quote!(break;)),
			Stmt::Continue => Ok(quote!(continue;)),
		}
	}

	fn emit_op_stmt(&mut self, op: &Op) -> Result<js::Tokens> {
		match op {
			Op::Eval(IrExpr::Const(IrConst::Unit)) | Op::NoteSkip(_) => Ok(quote!()),
			Op::Guard { cond, err } => {
				if self.mode == Mode::Size {
					return Ok(quote!());
				}
				if self.mode == Mode::Encode && expr_uses_param(cond, &self.param_vars) {
					return Ok(quote!());
				}
				if self
					.range_env
					.eval_bool(cond, self.ctx.core.types, self.ctx.core.elab.reg)
					== Some(true)
				{
					self.range_env
						.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
					return Ok(quote!());
				}
				let e = self.emit_error(err)?;
				let neg_cond = self.emit_negated_bool(cond)?;
				let guard_stmt = quote! {
					if ($neg_cond) {
						throw $e;
					}
				};
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				Ok(guard_stmt)
			}
			Op::Fail(err) => {
				if self.mode == Mode::Size {
					return Ok(quote!(throw new Error("unreachable");));
				}
				let e = self.emit_error(err)?;
				Ok(quote!(throw $e;))
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(cond, &self.param_vars)
				{
					if block_is_fail(else_blk) {
						return self.emit_block_stmts(then_blk);
					}
					if block_is_fail(then_blk) {
						return self.emit_block_stmts(else_blk);
					}
					return Ok(quote!());
				}
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					return self.emit_block_stmts(then_blk);
				}
				let c = self.emit_expr(cond)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let tb = self.emit_block_stmts(then_blk)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let eb = self.emit_block_stmts(else_blk)?;
				self.range_env = saved_env;
				if eb.is_empty() {
					Ok(quote! {
						if ($(c.tokens)) {
							$tb
						}
					})
				} else {
					Ok(quote! {
						if ($(c.tokens)) {
							$tb
						} else {
							$eb
						}
					})
				}
			}
			Op::Match { scrutinee, arms } => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(scrutinee, &self.param_vars)
				{
					let non_fail: Vec<_> = arms
						.iter()
						.filter(|(_, blk)| !block_is_fail(blk))
						.collect();
					if let [(pat, blk)] = non_fail.as_slice() {
						let mut added = BTreeSet::new();
						collect_pattern_vars(pat, &mut added);
						let prev = self.param_vars.clone();
						self.param_vars.extend(added);
						let out = self.emit_block_stmts(blk)?;
						self.param_vars = prev;
						return Ok(out);
					}
					return Ok(quote!());
				}
				self.emit_match_stmt(scrutinee, arms, None)
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				index,
				body,
			} => {
				let lv = self.emit_expr(list)?;
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let idx_ident = Self::var_ident(*index, "idx");
				let item_ident = Self::var_ident(*item, item_name);
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, TsInt::JS_LEN);
				if let IrType::Pds(id) = item_ty {
					self.range_env.set_pds_var(*item, *id);
				}
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(TsInt::JS_LEN),
						},
					);
				}
				self.immut_idents.insert(item_ident.clone());
				self.vars.insert(
					*item,
					VarInfo {
						ident: item_ident.clone(),
						ty: item_ty.clone(),
					},
				);
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					let raw_idx = &self.fresh("idx");
					Ok(quote! {
						let $raw_idx = 0;
						for (const $item_ident of $(lv.tokens)) {
							const $idx_ident = $raw_idx++;
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						for (const $item_ident of $(lv.tokens)) {
							$body_tok
						}
					})
				}
			}
			Op::Repeat { count, index, body } => {
				let count_r = self.expr_range(count);
				let lim_val = self.emit_js_number(count)?;
				let idx_ident = Self::var_ident(*index, "i");
				let needs_expect = self.mode == Mode::Decode
					&& self.target == WireTarget::Outer(Wire::Bytes)
					&& repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body) > 0;
				let lim_str = lim_val.to_string().unwrap_or_default();
				let inline_lim = !needs_expect && is_atomic_expr(&lim_str, false);
				let lim_binding;
				let lim_ref;
				let expect;
				if inline_lim {
					lim_binding = quote!();
					lim_ref = lim_val;
					expect = quote!();
				} else {
					let lim = self.fresh("lim");
					let per = if needs_expect {
						repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body)
					} else {
						0
					};
					expect = if per > 0 {
						let io = &self.io_ident;
						quote!($io.expect($(&lim) * $(per.to_string()));)
					} else {
						quote!()
					};
					lim_binding = quote!(const $(&lim) = $lim_val;);
					lim_ref = quote!($lim);
				}
				let idx_r = IntRange::new(0, count_r.max.saturating_sub(1).clamp(0, TsInt::JS_LEN.max));
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				self.vars.insert(
					*index,
					VarInfo {
						ident: idx_ident.clone(),
						ty: IrType::Int(idx_r),
					},
				);
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				let idx = idx_ident.as_str();
				Ok(quote! {
					$lim_binding
					$expect
					for (let $idx = 0; $idx < $lim_ref; $idx++) {
						$body_tok
					}
				})
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let c = self.emit_expr(cond)?;
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					while ($(c.tokens)) {
						$body_tok
					}
				})
			}
			Op::Loop { body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					while (true) {
						$body_tok
					}
				})
			}
			Op::WithContext { body, .. } => self.emit_block_stmts(body),
			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => self.emit_call_encode(*ty, codec, val, args),
			Op::WriteBytes(e) => {
				let is_real = self.is_real_bytes(e);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let len = if is_real {
						quote!($(js_atom(v.tokens)).length)
					} else {
						self.bytes_len_in_size(v)
					};
					return Ok(quote!($(&self.io_ident) += $len;));
				}
				Ok(quote!($(&self.io_ident).write($(v.tokens));))
			}
			Op::WriteFixed { scalar, endian, val } => {
				let size = scalar_byte_width(*scalar)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(size.to_string());));
				}
				let le = matches!(endian, Endian::Le);
				let io = &self.io_ident.clone();
				let vr = self.expr_range(val);
				let emit = match scalar {
					Scalar::U8 | Scalar::I8 => {
						let vt = self.emit_js_number(val)?;
						if vr.fits(IntRange::U8) {
							quote!($io.write_byte($vt);)
						} else {
							quote!($io.write_byte($(js_atom(vt)) & 0xff);)
						}
					}
					Scalar::U16 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(2);
								new DataView(__b.buffer).setUint16(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I16 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(2);
								new DataView(__b.buffer).setInt16(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::U32 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setUint32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I32 => {
						let vt = self.emit_js_number(val)?;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setInt32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::U64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						let val_tok = if vr.fits(IntRange::U64) {
							vt
						} else {
							quote!(BigInt.asUintN(64, $vt))
						};
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setBigUint64(0, $val_tok, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::I64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						let val_tok = if vr.fits(IntRange::I64) {
							vt
						} else {
							quote!(BigInt.asIntN(64, $vt))
						};
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setBigInt64(0, $val_tok, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::F32 => {
						let vt = self.emit_expr(val)?.tokens;
						quote! {
							{
								const __b = new Uint8Array(4);
								new DataView(__b.buffer).setFloat32(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					Scalar::F64 => {
						let vt = self.emit_expr(val)?.tokens;
						quote! {
							{
								const __b = new Uint8Array(8);
								new DataView(__b.buffer).setFloat64(0, $vt, $(le.to_string()));
								$io.write(__b);
							}
						}
					}
					other => bail!("unsupported WriteFixed scalar {other:?}"),
				};
				Ok(emit)
			}
			Op::WriteBits { val, count } => {
				let c_num = self.emit_js_number(count)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_num;));
				}
				let v_bi = self.emit_int_as(val, TsInt::BigInt)?;
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						Ok(quote!($(&self.io_ident).write_u64(BigInt.asUintN(64, $v_bi), $c_num);))
					}
					WireTarget::InlineBits => {
						let buf = &format!("{}_buf", self.io_ident);
						let len = &format!("{}_len", self.io_ident);
						Ok(quote! {
							{
								const __v = BigInt.asUintN(64, $v_bi);
								let __left = $c_num;
								while (__left > 0) {
									const __used = $len & 7;
									if (__used === 0) {
										$buf.push(0);
									}
									const __free = 8 - __used;
									const __take = Math.min(__free, __left);
									const __mask = (1n << BigInt(__take)) - 1n;
									const __bits = Number((__v >> BigInt(__left - __take)) & __mask);
									$buf[$buf.length - 1] |= __bits << (__free - __take);
									$len += __take;
									__left -= __take;
								}
							}
						})
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("WriteBits on Bytes wire outside CaptureEncode(Bits)")
					}
				}
			}
			Op::WriteZeroBits(count) => {
				let c_num = self.emit_js_number(count)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_num;));
				}
				let bits_mod = self.ctx.core.runtime("bits");
				Ok(quote!($bits_mod.csn1.write_zeros($(&self.io_ident), $c_num);))
			}
			Op::SkipBits(count) => {
				let c_num = self.emit_js_number(count)?;
				Ok(quote!($(&self.io_ident).skip($c_num);))
			}
			Op::WriteBitPattern(pat) => {
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(pat.len().to_string());));
				}
				let bits_mod = self.ctx.core.runtime("bits");
				let f = if pat.lh { "write_lh" } else { "write_bits" };
				let lit = ts_bit_pattern_literal(pat);
				Ok(quote!($bits_mod.csn1.$f($(&self.io_ident), $lit);))
			}
			Op::WriteCsn1Padding { extra_bits } => {
				if self.mode == Mode::Size {
					return match extra_bits {
						None => Ok(quote!($(&self.io_ident) = Math.ceil($(&self.io_ident) / 8) * 8;)),
						Some(extra) => {
							let e_num = self.emit_js_number(extra)?;
							Ok(quote!($(&self.io_ident) += $e_num;))
						}
					};
				}
				let bits_mod = self.ctx.core.runtime("bits");
				match extra_bits {
					None => Ok(quote!($bits_mod.csn1.write_padding($(&self.io_ident));)),
					Some(extra) => {
						let e_num = self.emit_js_number(extra)?;
						Ok(quote!($bits_mod.csn1.write_padding_to($(&self.io_ident), $(&self.io_ident).length + $e_num);))
					}
				}
			}
			_ => {
				let (setup, v) = self.emit_op_value(op, None)?;
				Ok(quote! {
					$setup
					void ($(v.tokens));
				})
			}
		}
	}

	fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<js::Tokens> {
		let (call_ty, actual_val) = match val {
			IrExpr::Coerce { val: inner, ty: cty }
				if cty.is_valid() && self.ctx.core.types[*cty].nominal =>
			{
				(*cty, inner.as_ref())
			}
			IrExpr::Coerce { val: inner, .. } => (ty, inner.as_ref()),
			_ => (ty, val),
		};
		if self.ctx.core.types.is_void(call_ty) {
			return Ok(quote!());
		}

		let v = self.emit_expr(actual_val)?;
		let v = self.coerce_ts_val(v, call_ty)?;
		let vt = v.tokens;

		if self.mode == Mode::Size {
			let sz = if codec == self.ctx.codec() {
				match &self.size_ctx {
					Some(ctx_tok) => self
						.ctx
						.core
						.names
						.sized_from(call_ty, vt, ctx_tok.clone()),
					None => self.ctx.core.names.sized(call_ty, vt),
				}
			} else {
				let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
				quote!($f($vt))
			};
			return Ok(quote!($(&self.io_ident) += $sz;));
		}

		let mut prefix = Vec::new();
		let encode_check = self.struct_ir(call_ty).encode_check;
		if let Some(check) = encode_check {
			let arg_name = match &check {
				EncodeCheck::CheckCount { arg } | EncodeCheck::AssertTag { arg } => arg,
			};
			if let Some((_, arg_expr)) = args.iter().find(|(n, _)| n == arg_name)
				&& !expr_uses_param(arg_expr, &self.param_vars)
			{
				let av = self.emit_expr(arg_expr)?;
				let expected_ty = self.ctx.core.types[call_ty]
					.params
					.iter()
					.find(|(n, _)| n == arg_name)
					.map(|(_, t)| *t)
					.unwrap_or_default();
				let av_tok = if expected_ty.is_valid() {
					self.coerce_ts_val(av, expected_ty)?.tokens
				} else if matches!(av.ty, IrType::Int(_)) {
					self.cast_val_to_int(av, TsInt::Number)
				} else {
					av.tokens
				};
				match check {
					EncodeCheck::CheckCount { .. } => {
						let f = self.ctx.core.names.item(call_ty, "check_count");
						prefix.push(quote!($f($(&vt), $av_tok);));
					}
					EncodeCheck::AssertTag { .. } => {
						let f = self.ctx.core.names.item(call_ty, "assert_tag");
						prefix.push(quote!($f($(&vt), $av_tok);));
					}
				}
			}
		}

		let ser_fn = if codec == self.ctx.codec() {
			self.ctx.core.names.serialize(call_ty)
		} else {
			self.ctx.core.names.codec_fn(call_ty, "serialize", Some(codec))
		};
		let io = &self.io_ident;
		Ok(quote! {
			$(for p in prefix join($['\r']) => $p)
			$ser_fn($vt, $io);
		})
	}

	fn emit_op_value(&mut self, op: &Op, expected_ty: Option<&IrType>) -> Result<(js::Tokens, Val)> {
		match op {
			Op::Eval(e) => Ok((quote!(), self.emit_expr(e)?)),
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					let (stmts, ret) = self.emit_block_parts(then_blk)?;
					return Ok((stmts, ret));
				}
				let c = self.emit_expr(cond)?;
				let res = &self.fresh("if");
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let then_part = if block_diverges(then_blk) {
					(self.emit_block_stmts(then_blk)?, None)
				} else {
					let (ts, tr) = self.emit_block_parts(then_blk)?;
					(ts, Some(tr))
				};
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let else_part = if block_diverges(else_blk) {
					(self.emit_block_stmts(else_blk)?, None)
				} else {
					let (es, er) = self.emit_block_parts(else_blk)?;
					(es, Some(er))
				};
				self.range_env = saved_env;
				let unified_int = match (
					then_part.1.as_ref().and_then(Self::val_ts_int),
					else_part.1.as_ref().and_then(Self::val_ts_int),
				) {
					(Some(a), Some(b)) => Some(TsInt::common(a, b)),
					(Some(a), None) if else_part.1.is_none() => Some(a),
					(None, Some(b)) if then_part.1.is_none() => Some(b),
					_ => None,
				};
				let ty = if let Some(ti) = unified_int {
					IrType::Int(ti.range())
				} else {
					then_part
						.1
						.as_ref()
						.map(|v| v.ty.clone())
						.or_else(|| else_part.1.as_ref().map(|v| v.ty.clone()))
						.or_else(|| expected_ty.cloned())
						.unwrap_or(IrType::Unit)
				};
				let then_tok = match then_part {
					(ts, Some(tr)) => {
						let rt = if let Some(ti) = unified_int {
							self.cast_val_to_int(tr, ti)
						} else {
							tr.tokens
						};
						quote! {
							$ts
							$res = $rt;
						}
					}
					(ts, None) => ts,
				};
				let else_tok = match else_part {
					(es, Some(er)) => {
						let rt = if let Some(ti) = unified_int {
							self.cast_val_to_int(er, ti)
						} else {
							er.tokens
						};
						quote! {
							$es
							$res = $rt;
						}
					}
					(es, None) => es,
				};
				let ts_ty = self.ts_ty(&ty);
				let setup = quote! {
					let $res: $ts_ty;
					if ($(c.tokens)) {
						$then_tok
					} else {
						$else_tok
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::Match { scrutinee, arms } => {
				let res = &self.fresh("m");
				let ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let ts_ty = self.ts_ty(&ty);
				let stmt = self.emit_match_stmt(scrutinee, arms, Some(res))?;
				let setup = quote! {
					let $res!: $ts_ty;
					$stmt
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::WithContext { body, .. } => self.emit_block_parts(body),
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => {
				let res = &self.fresh("try");
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ty = if block_diverges(body) {
					expected_ty.cloned().unwrap_or(IrType::Unit)
				} else {
					ret.ty.clone()
				};
				let ts_ty = self.ts_ty(&ty);
				let perror = self.perror();
				let mapped = self.emit_error(new_err)?;
				let setup = quote! {
					let $res: $ts_ty;
					try {
						$stmts
						$res = $(ret.tokens);
					} catch (__e) {
						if (__e instanceof $perror.$(*match_runtime).Error) {
							throw $mapped;
						}
						throw __e;
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			} => {
				let call_ty = nominal.unwrap_or(*ty);
				if self.ctx.core.types.is_void(call_ty) {
					return Ok((
						quote!(),
						Val {
							tokens: quote!(null),
							ty: IrType::Pds(call_ty),
						},
					));
				}
				let de_fn = if *codec == self.ctx.codec() {
					self.ctx.core.names.deserialize(call_ty)
				} else {
					self.ctx
						.core
						.names
						.codec_fn(call_ty, "deserialize", Some(codec))
				};
				let io = self.io_ident.clone();
				let def_params = &self.ctx.core.types[call_ty].params;
				let mut call_args = vec![quote!($io)];
				for (pname, pty) in def_params {
					let (_, arg_expr) = args
						.iter()
						.find(|(n, _)| n == pname)
						.ok_or_else(|| anyhow!("missing arg {pname:?} for TS decode call"))?;
					let av = self.emit_expr(arg_expr)?;
					let tok = if pty.is_valid() {
						self.coerce_ts_val(av, *pty)?.tokens
					} else if matches!(av.ty, IrType::Int(_)) {
						self.cast_val_to_int(av, TsInt::Number)
					} else {
						av.tokens
					};
					call_args.push(tok);
				}
				Ok((
					quote!(),
					Val {
						tokens: quote!($de_fn($(for a in call_args join(, ) => $a))),
						ty: IrType::Pds(call_ty),
					},
				))
			}
			Op::Remaining => {
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.remaining()),
						ty: IrType::Int(TsInt::JS_LEN),
					},
				))
			}
			Op::SubInput { len, body } => {
				self.ctx.own_io(Direction::Input)?;
				let l_num = self.emit_js_number(len)?;
				let sub = self.fresh("sub");
				let outer = &self.io_ident.clone();
				let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.io_ident = prev_io;
				let ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let res = self.fresh("sub_res");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let sub = &sub;
				let setup = quote! {
					const $sub = $outer.take($l_num);
					$stmts
					const $res = $(ret.tokens);
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty,
					},
				))
			}
			Op::CaptureEncode { wire, body } => {
				let ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				if self.mode == Mode::Size {
					let sz = self.fresh("cap_sz");
					let prev_io = std::mem::replace(&mut self.io_ident, sz.clone());
					let prev_target = std::mem::replace(&mut self.target, WireTarget::Outer(*wire));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.target = prev_target;
					self.immut_idents.insert(sz.clone());
					let sz = &sz;
					let setup = quote! {
						let $sz = 0;
						$body_tok
					};
					return Ok((
						setup,
						Val {
							tokens: quote!($sz),
							ty,
						},
					));
				}
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.own_io(Direction::Output)?;
						}
						let cap = self.fresh("cap");
						let out_ty = self.ctx.core.runtime("Output");
						let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let body_tok = self.emit_block_stmts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let cap = &cap;
						let setup = quote! {
							const $cap = new $out_ty();
							$body_tok
						};
						Ok((
							setup,
							Val {
								tokens: quote!($cap.into_inner()),
								ty,
							},
						))
					}
					Wire::Bits => {
						let needs_bits =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits {
							let cap = self.fresh("cap");
							let bits_mod = self.ctx.core.runtime("bits");
							let prev_io = std::mem::replace(&mut self.io_ident, cap.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let cap_len = &self.fresh("cap_len");
							let cap = &cap;
							let setup = quote! {
								const $cap = new $bits_mod.Output();
								$body_tok
								const $cap_len = $cap.length;
							};
							Ok((
								setup,
								Val {
									tokens: quote!({ bytes: $cap.into_inner(), len: $cap_len }),
									ty,
								},
							))
						} else {
							let cap = self.fresh("bits");
							let buf = &format!("{cap}_buf");
							let len = &format!("{cap}_len");
							let prev_io = std::mem::replace(&mut self.io_ident, cap);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let setup = quote! {
								const $buf: number[] = [];
								let $len = 0;
								$body_tok
							};
							Ok((
								setup,
								Val {
									tokens: quote!({ bytes: new Uint8Array($buf), len: $len }),
									ty,
								},
							))
						}
					}
				}
			}
			Op::DecodeFrom { wire, buf, body } => {
				let bv = self.emit_expr(buf)?;
				let outer_wire = self.target.wire();
				let outer_io = &self.io_ident.clone();
				let inner_ret_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ret_ty = IrType::Tuple(vec![inner_ret_ty, IrType::Int(TsInt::JS_LEN)]);
				let res = self.fresh("dec_res");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let ts_ty = self.ts_ty(&ret_ty);
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.own_io(Direction::Input)?;
						}
						let sub = self.fresh("dec_in");
						let in_ty = self.ctx.core.runtime("Input");
						let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let (stmts, ret) = self.emit_block_parts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let perror = self.perror();
						let sub = &sub;
						let setup = if outer_wire == Wire::Bits {
							quote! {
								const $sub = new $in_ty($(bv.tokens));
								let $res: $ts_ty;
								try {
									$stmts
									$res = [$(ret.tokens), $sub.offset];
								} catch (__e) {
									if (__e instanceof $perror.NotEnoughData.Error) {
										throw $outer_io.short($sub.needed * 8);
									}
									throw __e;
								}
							}
						} else {
							quote! {
								const $sub = new $in_ty($(bv.tokens));
								$stmts
								const $res: $ts_ty = [$(ret.tokens), $sub.offset];
							}
						};
						Ok((
							setup,
							Val {
								tokens: quote!($res),
								ty: ret_ty,
							},
						))
					}
					Wire::Bits => {
						let needs_bits =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits {
							let sub = self.fresh("dec_in");
							let buf_v = &self.fresh("dec_buf");
							let bits_mod = self.ctx.core.runtime("bits");
							let prev_io = std::mem::replace(&mut self.io_ident, sub.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let (stmts, ret) = self.emit_block_parts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let perror = self.perror();
							let sub = &sub;
							let setup = if outer_wire == Wire::Bytes {
								quote! {
									const $buf_v = $(bv.tokens);
									const $sub = $bits_mod.Input.with_len($buf_v.bytes, $buf_v.len);
									let $res: $ts_ty;
									try {
										$stmts
										$res = [$(ret.tokens), $sub.offset];
									} catch (__e) {
										if (__e instanceof $perror.NotEnoughData.Error) {
											$outer_io.expect(Math.ceil($sub.needed / 8));
										}
										throw __e;
									}
								}
							} else {
								quote! {
									const $buf_v = $(bv.tokens);
									const $sub = $bits_mod.Input.with_len($buf_v.bytes, $buf_v.len);
									$stmts
									const $res: $ts_ty = [$(ret.tokens), $sub.offset];
								}
							};
							Ok((
								setup,
								Val {
									tokens: quote!($res),
									ty: ret_ty,
								},
							))
						} else {
							let dec = self.fresh("bits");
							let data = &format!("{dec}_data");
							let end = &format!("{dec}_end");
							let pos = &format!("{dec}_pos");
							let buf_v = &self.fresh("dec_buf");
							let prev_io = std::mem::replace(&mut self.io_ident, dec);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let (stmts, ret) = self.emit_block_parts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let setup = quote! {
								const $buf_v = $(bv.tokens);
								const $data = $buf_v.bytes;
								const $end = $buf_v.len;
								let $pos = 0;
								$stmts
								const $res: $ts_ty = [$(ret.tokens), $pos];
							};
							Ok((
								setup,
								Val {
									tokens: quote!($res),
									ty: ret_ty,
								},
							))
						}
					}
				}
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.fresh("start");
				let io = &self.io_ident.clone();
				let body_tok = self.emit_block_stmts(body)?;
				if self.mode == Mode::Size {
					let setup = quote! {
						const $start = $io;
						$body_tok
					};
					return Ok((
						setup,
						Val {
							tokens: quote!(($io - $start)),
							ty: IrType::Int(TsInt::JS_LEN),
						},
					));
				}
				let setup = quote! {
					const $start = $io.length;
					$body_tok
				};
				Ok((
					setup,
					Val {
						tokens: quote!(($io.length - $start)),
						ty: IrType::Int(TsInt::JS_LEN),
					},
				))
			}
			Op::MeasureRead { body } => {
				let start = &self.fresh("start");
				let end = &self.fresh("end");
				let consumed = &self.fresh("mcons");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty
					.cloned()
					.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes]));
				let ret_str = ret.tokens.to_string().unwrap_or_default();
				let (val_bind, val_ref) = if self.immut_idents.contains(ret_str.trim()) {
					(quote!(), ret.tokens)
				} else {
					let val = self.fresh("mval");
					let bind = quote!(const $(&val) = $(ret.tokens););
					(bind, quote!($val))
				};
				let setup = match self.target.wire() {
					Wire::Bytes => quote! {
						const $start = $io.offset;
						$stmts
						$val_bind
						const $end = $io.offset;
						$io.rewind($start);
						const $consumed = $io.copy_bytes($end - $start);
					},
					Wire::Bits => {
						let bits_mod = self.ctx.core.runtime("bits");
						quote! {
							const $start = $io.offset;
							$stmts
							$val_bind
							const $end = $io.offset;
							$io.rewind($start);
							const __cout = new $bits_mod.Output();
							let __cleft = $end - $start;
							while (__cleft > 0) {
								const __ctake = Math.min(__cleft, 64);
								__cout.write_u64($io.read_u64(__ctake), __ctake);
								__cleft -= __ctake;
							}
							const $consumed = { bytes: __cout.into_inner(), len: $end - $start };
						}
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!([$val_ref, $consumed] as const),
						ty: ret_ty,
					},
				))
			}
			Op::TryCommit { body } => {
				let at = &self.fresh("at");
				let res = self.fresh("try");
				self.immut_idents.insert(res.clone());
				let res = &res;
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let setup = quote! {
					const $at = $io.offset;
					$stmts
					const $res = $(ret.tokens);
					if (!$res[0]) {
						$io.rewind($at);
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty: ret_ty,
					},
				))
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.fresh("at");
				let res = &self.fresh("peek");
				let io = &self.io_ident.clone();
				let rest_ident = Self::var_ident(*rest_var, "rest");
				let wire = self.target.wire();
				let rest_ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				let prev_vars = self.vars.clone();
				self.vars.insert(
					*rest_var,
					VarInfo {
						ident: rest_ident.clone(),
						ty: rest_ty,
					},
				);
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.vars = prev_vars;
				let ret_ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let rest_ident = &rest_ident;
				let setup = match wire {
					Wire::Bytes => quote! {
						const $at = $io.offset;
						const $rest_ident = $io.copy_bytes($io.remaining());
						$io.rewind($at);
						$stmts
						const $res = $(ret.tokens);
						$io.read_bytes(Number($res[1]));
					},
					Wire::Bits => {
						let bits_mod = self.ctx.core.runtime("bits");
						quote! {
							const $at = $io.offset;
							const __rem = $io.remaining();
							const __pout = new $bits_mod.Output();
							let __pleft = __rem;
							while (__pleft > 0) {
								const __ptake = Math.min(__pleft, 64);
								__pout.write_u64($io.read_u64(__ptake), __ptake);
								__pleft -= __ptake;
							}
							$io.rewind($at);
							const $rest_ident = { bytes: __pout.into_inner(), len: __rem };
							$stmts
							const $res = $(ret.tokens);
							$io.skip(Number($res[1]));
						}
					}
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res[0]),
						ty: ret_ty,
					},
				))
			}
			Op::ReadBytes(len) => {
				let l_num = self.emit_js_number(len)?;
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.copy_bytes($l_num)),
						ty: IrType::Bytes,
					},
				))
			}
			Op::ReadRestBytes => {
				let io = &self.io_ident;
				Ok((
					quote!(),
					Val {
						tokens: quote!($io.copy_bytes($io.remaining())),
						ty: IrType::Bytes,
					},
				))
			}
			Op::ReadFixed { scalar, endian } => {
				let io = &self.io_ident;
				let le = matches!(endian, Endian::Le);
				let (ty, tok) = match scalar {
					Scalar::U8 => (IrType::U8, quote!($io.read())),
					Scalar::I8 => (
						IrType::Int(IntRange::I8),
						quote!((($io.read() << 24) >> 24)),
					),
					Scalar::U16 => (
						IrType::U16,
						quote!(new DataView($io.copy_bytes(2).buffer).getUint16(0, $(le.to_string()))),
					),
					Scalar::I16 => (
						IrType::Int(IntRange::I16),
						quote!(new DataView($io.copy_bytes(2).buffer).getInt16(0, $(le.to_string()))),
					),
					Scalar::U32 => (
						IrType::U32,
						quote!(new DataView($io.copy_bytes(4).buffer).getUint32(0, $(le.to_string()))),
					),
					Scalar::I32 => (
						IrType::Int(IntRange::I32),
						quote!(new DataView($io.copy_bytes(4).buffer).getInt32(0, $(le.to_string()))),
					),
					Scalar::U64 => (
						IrType::U64,
						quote!(new DataView($io.copy_bytes(8).buffer).getBigUint64(0, $(le.to_string()))),
					),
					Scalar::I64 => (
						IrType::Int(IntRange::I64),
						quote!(new DataView($io.copy_bytes(8).buffer).getBigInt64(0, $(le.to_string()))),
					),
					Scalar::F32 => (
						IrType::Float(FloatTy::F32),
						quote!(new DataView($io.copy_bytes(4).buffer).getFloat32(0, $(le.to_string()))),
					),
					Scalar::F64 => (
						IrType::Float(FloatTy::F64),
						quote!(new DataView($io.copy_bytes(8).buffer).getFloat64(0, $(le.to_string()))),
					),
					other => bail!("unsupported ReadFixed scalar {other:?}"),
				};
				Ok((quote!(), Val { tokens: tok, ty }))
			}
			Op::Utf8Decode(e) => {
				let v = self.emit_expr(e)?;
				let dec = self.ctx.core.runtime("utf8_decode");
				Ok((
					quote!(),
					Val {
						tokens: quote!($dec($(v.tokens))),
						ty: IrType::String,
					},
				))
			}
			Op::ReadBits(count) => {
				let c_num = self.emit_js_number(count)?;
				let res_r = self.op_range(op);
				let res_ti = TsInt::from_range(res_r);
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						let io = &self.io_ident;
						let tok = match res_ti {
							TsInt::Number => quote!(Number($io.read_u64($c_num))),
							TsInt::BigInt => quote!($io.read_u64($c_num)),
						};
						Ok((
							quote!(),
							Val {
								tokens: tok,
								ty: IrType::Int(res_r),
							},
						))
					}
					WireTarget::InlineBits => {
						let data = &format!("{}_data", self.io_ident);
						let end = &format!("{}_end", self.io_ident);
						let pos = &format!("{}_pos", self.io_ident);
						let out = &self.fresh("rb");
						let perror = self.perror();
						let (setup, tok) = if res_r.max <= i32::MAX as i128 {
							(
								quote! {
									let $out = 0;
									{
										const __n = $c_num;
										if (__n > $end - $pos) {
											throw new $perror.NotEnoughData.Error();
										}
										let __left = __n;
										while (__left > 0) {
											const __used = $pos & 7;
											const __take = Math.min(8 - __used, __left);
											const __byte = $data[$pos >> 3];
											const __bits = (__byte >>> (8 - __used - __take)) & ((1 << __take) - 1);
											$out = ($out << __take) | __bits;
											$pos += __take;
											__left -= __take;
										}
									}
								},
								quote!($out),
							)
						} else {
							let final_tok = match res_ti {
								TsInt::Number => quote!(Number($out)),
								TsInt::BigInt => quote!($out),
							};
							(
								quote! {
									let $out = 0n;
									{
										const __n = $c_num;
										if (__n > $end - $pos) {
											throw new $perror.NotEnoughData.Error();
										}
										let __left = __n;
										while (__left > 0) {
											const __used = $pos & 7;
											const __take = Math.min(8 - __used, __left);
											const __byte = $data[$pos >> 3];
											const __bits = (__byte >>> (8 - __used - __take)) & ((1 << __take) - 1);
											$out = ($out << BigInt(__take)) | BigInt(__bits);
											$pos += __take;
											__left -= __take;
										}
									}
								},
								final_tok,
							)
						};
						Ok((
							setup,
							Val {
								tokens: tok,
								ty: IrType::Int(res_r),
							},
						))
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("ReadBits on Bytes wire outside DecodeFrom(Bits)")
					}
				}
			}
			Op::ReadRestBits => {
				let io = &self.io_ident.clone();
				let bits_mod = self.ctx.core.runtime("bits");
				let res = &self.fresh("rbits");
				let setup = quote! {
					const __rrem = $io.remaining();
					const __rout = new $bits_mod.Output();
					let __rleft = __rrem;
					while (__rleft > 0) {
						const __rtake = Math.min(__rleft, 64);
						__rout.write_u64($io.read_u64(__rtake), __rtake);
						__rleft -= __rtake;
					}
					const $res = { bytes: __rout.into_inner(), len: __rrem };
				};
				Ok((
					setup,
					Val {
						tokens: quote!($res),
						ty: IrType::Bits,
					},
				))
			}
			Op::ChooseBitPattern(patterns) => {
				let io = &self.io_ident.clone();
				let bits_mod = &self.ctx.core.runtime("bits");
				let res_r = IntRange::new(0, patterns.len().saturating_sub(1) as i128);
				if patterns.is_empty() {
					let perror = self.perror();
					return Ok((
						quote!(throw new $perror.NoArmMatched.Error();),
						Val {
							tokens: quote!(0),
							ty: IrType::Int(res_r),
						},
					));
				}
				let all_same_lh = patterns.iter().all(|p| p.lh == patterns[0].lh);
				if all_same_lh {
					let f = if patterns[0].lh { "choose_lh" } else { "choose" };
					let lits: Vec<js::Tokens> =
						patterns.iter().map(ts_bit_pattern_literal).collect();
					Ok((
						quote!(),
						Val {
							tokens: quote!($bits_mod.csn1.$f($io, [$(for l in lits join(, ) => $l)])),
							ty: IrType::Int(res_r),
						},
					))
				} else {
					let idx = &self.fresh("chosen");
					let perror = self.perror();
					let mut branches = Vec::with_capacity(patterns.len());
					for (i, pat) in patterns.iter().enumerate() {
						let acc = if pat.lh { "accept_lh" } else { "accept" };
						let lit = ts_bit_pattern_literal(pat);
						let kw = if i == 0 { "if" } else { "else if" };
						branches.push(quote! {
							$kw ($bits_mod.csn1.$acc($io, $lit)) {
								$idx = $(i.to_string());
							}
						});
					}
					let setup = quote! {
						let $idx: number;
						$(for b in branches join($['\r']) => $b)
						else {
							throw new $perror.NoArmMatched.Error();
						}
					};
					Ok((
						setup,
						Val {
							tokens: quote!($idx),
							ty: IrType::Int(res_r),
						},
					))
				}
			}
			Op::Extern { op, .. } => {
				bail!(
					"extern codec op `{}` is not supported by ts_codec emitter",
					op.name()
				)
			}
			other => {
				let stmt = self.emit_op_stmt(other)?;
				Ok((
					stmt,
					Val {
						tokens: quote!(undefined),
						ty: IrType::Unit,
					},
				))
			}
		}
	}

	fn emit_match_stmt(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		assign_to: Option<&str>,
	) -> Result<js::Tokens> {
		let sv = self.emit_expr(scrutinee)?;
		let sv_str = sv.tokens.to_string().unwrap_or_default();
		let sv_trimmed = sv_str.trim();
		let reuse_scr = self.immut_idents.contains(sv_trimmed);
		let scr_ident_owned;
		let scr_ident: &str = if reuse_scr {
			sv_trimmed
		} else {
			scr_ident_owned = self.fresh("scr");
			self.immut_idents.insert(scr_ident_owned.clone());
			&scr_ident_owned
		};
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let mut branches = Vec::new();
		for (i, (pat, blk)) in arms.iter().enumerate() {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut conds = Vec::new();
			let mut binds = Vec::new();
			self.emit_pattern(
				pat,
				quote!($scr_ident),
				&scr_ty,
				&mut conds,
				&mut binds,
			)?;
			let body_tok = if let Some(target) = assign_to {
				if block_diverges(blk) {
					self.emit_block_stmts(blk)?
				} else {
					let (stmts, ret) = self.emit_block_parts(blk)?;
					quote! {
						$stmts
						$target = $(ret.tokens);
					}
				}
			} else {
				self.emit_block_stmts(blk)?
			};
			self.vars = prev_vars;
			self.range_env = saved_env;

			let is_irrefutable = conds.is_empty();
			let cond_tok = if conds.len() == 1 {
				conds.into_iter().next().unwrap()
			} else {
				quote!($(for c in conds join( && ) => ($c)))
			};
			if i == 0 {
				if is_irrefutable {
					branches.push(quote! {
						{
							$(for b in binds join($['\r']) => $b)
							$body_tok
						}
					});
					break;
				}
				branches.push(quote! {
					if ($cond_tok) {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
			} else if is_irrefutable {
				branches.push(quote! {
					else {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
				break;
			} else {
				branches.push(quote! {
					else if ($cond_tok) {
						$(for b in binds join($['\r']) => $b)
						$body_tok
					}
				});
			}
		}
		if reuse_scr {
			Ok(quote!($(for b in branches join($['\r']) => $b)))
		} else {
			Ok(quote! {
				{
					const $scr_ident = $(sv.tokens);
					$(for b in branches join($['\r']) => $b)
				}
			})
		}
	}

	fn emit_pattern(
		&mut self,
		pat: &IrPattern,
		subject: js::Tokens,
		scr_ty: &IrType,
		conds: &mut Vec<js::Tokens>,
		binds: &mut Vec<js::Tokens>,
	) -> Result<()> {
		match pat {
			IrPattern::Wildcard => Ok(()),
			IrPattern::Bind(var, ty) => {
				let ident = Self::var_ident(*var, "p");
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
					|| matches!(scr_ty, IrType::Int(_) | IrType::Float(_))
				{
					scr_ty.clone()
				} else {
					ty.clone()
				};
				if let IrType::Int(r) = actual_ty {
					self.range_env.set_var(*var, r);
				} else if let IrType::Pds(id) = actual_ty {
					self.range_env.set_pds_var(*var, id);
				}
				let subj_str = subject.to_string().unwrap_or_default();
				let subj_trimmed = subj_str.trim();
				if self.immut_idents.contains(subj_trimmed) {
					self.vars.insert(
						*var,
						VarInfo {
							ident: subj_trimmed.to_owned(),
							ty: actual_ty,
						},
					);
				} else {
					self.immut_idents.insert(ident.clone());
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: actual_ty,
						},
					);
					binds.push(quote!(const $ident = $subject;));
				}
				Ok(())
			}
			IrPattern::At(var, ty, inner) => {
				let ident = Self::var_ident(*var, "at");
				let actual_ty = if matches!(ty, IrType::Pds(id) if !id.is_valid())
					|| matches!(scr_ty, IrType::Int(_) | IrType::Float(_))
				{
					scr_ty.clone()
				} else {
					ty.clone()
				};
				self.emit_pattern(inner, subject.clone(), scr_ty, conds, binds)?;
				if let IrType::Int(r) = actual_ty {
					self.range_env.set_var(*var, r);
				} else if let IrType::Pds(id) = actual_ty {
					self.range_env.set_pds_var(*var, id);
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
					},
				);
				binds.push(quote!(const $ident = $subject;));
				Ok(())
			}
			IrPattern::Const(c) => {
				if let IrConst::Int(n) = c {
					let scr_ti = match scr_ty {
						IrType::Int(r) => TsInt::from_range(*r),
						IrType::Pds(id) if id.is_valid() => {
							if matches!(
								scalar_of(self.ctx.core.types, self.unwrap_transparent(*id)),
								Some(Scalar::U64 | Scalar::I64)
							) {
								TsInt::BigInt
							} else {
								TsInt::Number
							}
						}
						_ => TsInt::from_range(IntRange::exact(*n)),
					};
					if scr_ti == TsInt::Number && !IntRange::JS_SAFE.contains(*n) {
						conds.push(quote!(false));
					} else {
						let lit = Self::emit_int_lit(*n, scr_ti);
						conds.push(quote!($subject === $lit));
					}
					return Ok(());
				}
				let cv = self.emit_const(c)?;
				let eq = self.ctx.core.runtime("equal");
				match c {
					IrConst::Bool(_) | IrConst::Float(_) | IrConst::String(_) => {
						conds.push(quote!($subject === $(cv.tokens)));
					}
					_ => {
						conds.push(quote!($eq($subject, $(cv.tokens))));
					}
				}
				Ok(())
			}
			IrPattern::Lit(e) => {
				let ev = self.emit_expr(e)?;
				let eq = self.ctx.core.runtime("equal");
				conds.push(quote!($eq($subject, $(ev.tokens))));
				Ok(())
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				conds.push(quote!($(&subject) !== null));
				self.emit_pattern(inner, subject, &inner_ty, conds, binds)
			}
			IrPattern::None => {
				conds.push(quote!($subject === null));
				Ok(())
			}
			IrPattern::Wrap(inner) => {
				let IrType::Pds(id) = scr_ty else {
					return self.emit_pattern(inner, subject, scr_ty, conds, binds);
				};
				let resolved = resolve_alias(self.ctx.core.types, *id);
				let sir = self.struct_ir(resolved);
				if let Some((value, slot)) = sir.ty.as_option_ref() {
					conds.push(quote!($(&subject) !== null));
					let slot_ident = Ident::new(slot);
					let unwrapped = if self.ctx.core.names.boxed(resolved, &slot_ident) {
						quote!(($subject).value)
					} else {
						subject
					};
					self.emit_pattern(inner, unwrapped, &IrType::Pds(value), conds, binds)
				} else if let Some(inner_id) = sir.ty.as_transparent() {
					self.emit_pattern(inner, subject, &IrType::Pds(inner_id), conds, binds)
				} else {
					self.emit_pattern(inner, subject, scr_ty, conds, binds)
				}
			}
			IrPattern::Variant { name, payloads } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("variant pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let sir = self.struct_ir(resolved);
				match &sir.ty {
					StructType::Sum {
						repr: SumRepr::Option,
						..
					} if name.as_str() == "none" => {
						conds.push(quote!($subject === null));
						Ok(())
					}
					StructType::Sum {
						variants,
						repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
						..
					} if !variants.is_empty() => {
						let allow_ts_bool = *repr == SumRepr::Tagged;
						let ts_untagged = *repr == SumRepr::UntaggedTs;
						if allow_ts_bool
							&& let Some(truthy) = &self.ctx.core.types[resolved].ts_bool
						{
							let expected = (*truthy == *name).to_string();
							conds.push(quote!($subject === $expected));
							return Ok(());
						}
						let variant = variants
							.iter()
							.find(|v| v.name == *name)
							.ok_or_else(|| {
								anyhow!(
									"variant {name:?} not found in {:?}",
									self.ctx.core.types[resolved].name
								)
							})?;
						let vinfo = variant.payload_info().ok_or_else(|| {
							anyhow!("unsupported variant payload in {:?}", variant.name)
						})?;
						let kind = self.ctx.core.names.variant(resolved, variant.name.as_str());
						if ts_untagged {
							if payloads.is_empty() {
								conds.push(quote!($subject === $(quoted(kind))));
								return Ok(());
							}
							conds.push(quote!(typeof $(&subject) !== "string"));
							if let Some(p) = payloads.first() {
								let pty = IrType::Pds(
									vinfo.payload_tys.first().copied().unwrap_or_default(),
								);
								self.emit_pattern(
									p,
									subject,
									&pty,
									conds,
									binds,
								)?;
							}
							return Ok(());
						}
						conds.push(quote!(($(&subject)).kind === $(quoted(kind))));
						let last_idx = payloads.len().saturating_sub(1);
						let boxed_last = vinfo
							.slot
							.is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
						for (i, p) in payloads.iter().enumerate() {
							let pty = IrType::Pds(
								vinfo.payload_tys.get(i).copied().unwrap_or_default(),
							);
							let fname = vinfo
								.ts_fields
								.get(i)
								.copied()
								.unwrap_or("value");
							let mut field_expr = quote!(($(&subject)).$fname);
							if i == last_idx && boxed_last {
								field_expr = quote!(($field_expr).value);
							}
							self.emit_pattern(
								p,
								field_expr,
								&pty,
								conds,
								binds,
							)?;
						}
						Ok(())
					}
					other => bail!("variant pattern on {other:?}"),
				}
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let rec_fields: Vec<(Ident, TypeId)> = self
					.struct_ir(resolved)
					.ty
					.record_fields()
					.unwrap_or_else(|| match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => {
							n.fields.iter().map(|(n, t)| (n.clone(), t.target)).collect()
						}
						_ => vec![],
					});
				for (fname, fpat) in fields {
					let fty = IrType::Pds(
						rec_fields
							.iter()
							.find(|(n, _)| n == fname)
							.map(|(_, t)| *t)
							.unwrap_or_default(),
					);
					let rf = self.ctx.core.names.field(resolved, fname.as_str());
					let mut field_expr = quote!(($(&subject)).$rf);
					if self.ctx.core.names.boxed(resolved, fname) {
						field_expr = quote!(($field_expr).value);
					}
					self.emit_pattern(
						fpat,
						field_expr,
						&fty,
						conds,
						binds,
					)?;
				}
				Ok(())
			}
		}
	}

	fn emit_const(&self, c: &IrConst) -> Result<Val> {
		Ok(match c {
			IrConst::Int(n) => {
				let r = IntRange::exact(*n);
				let ti = TsInt::from_range(r);
				Val {
					tokens: Self::emit_int_lit(*n, ti),
					ty: IrType::Int(r),
				}
			}
			IrConst::Float(f) => Val {
				tokens: quote!($(format!("{f:?}"))),
				ty: IrType::Float(FloatTy::F64),
			},
			IrConst::Bool(b) => Val {
				tokens: quote!($(b.to_string())),
				ty: IrType::Bool,
			},
			IrConst::Bytes(bs) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bs.len().to_string())),
						ty: IrType::Bytes,
					}
				} else {
					let elems: Vec<String> = bs.iter().map(|b| b.to_string()).collect();
					Val {
						tokens: quote!(new Uint8Array([$(for e in elems join(, ) => $e)])),
						ty: IrType::Bytes,
					}
				}
			}
			IrConst::Bits(bits) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bits.len().to_string())),
						ty: IrType::Bits,
					}
				} else {
					let mut bytes = Vec::with_capacity(bits.len().div_ceil(8));
					for chunk in 0..bits.len().div_ceil(8) {
						let mut b = 0u8;
						for bit_i in 0..8 {
							let idx = chunk * 8 + bit_i;
							if idx < bits.len() && bits.get(idx).unwrap_or(false) {
								b |= 1 << (7 - bit_i);
							}
						}
						bytes.push(b.to_string());
					}
					Val {
						tokens: quote!({ bytes: new Uint8Array([$(for e in bytes join(, ) => $e)]), len: $(bits.len().to_string()) }),
						ty: IrType::Bits,
					}
				}
			}
			IrConst::String(s) => Val {
				tokens: quote!($(quoted(s.as_str()))),
				ty: IrType::String,
			},
			IrConst::Discriminant(n) => Val {
				tokens: quote!($(quoted(n.as_str()))),
				ty: IrType::String,
			},
			IrConst::None(t) => Val {
				tokens: quote!(null),
				ty: IrType::Option(Box::new(t.clone())),
			},
			IrConst::EmptyList(t) => Val {
				tokens: quote!([]),
				ty: IrType::List(Box::new(t.clone())),
			},
			IrConst::Unit => Val {
				tokens: quote!(undefined),
				ty: IrType::Unit,
			},
			IrConst::Pds(cv) => {
				let expr = cv.clone().into_expr();
				if cv.ty.is_none()
					&& let crate::mir::Expr::Const(v) = &expr
				{
					match v {
						crate::mir::Value::Signed(n) => return self.emit_const(&IrConst::Int(*n)),
						crate::mir::Value::Unsigned(n) => {
							return self.emit_const(&IrConst::Int(i128::try_from(*n)?));
						}
						crate::mir::Value::Float(f) => return self.emit_const(&IrConst::Float(*f)),
						crate::mir::Value::Bool(b) => return self.emit_const(&IrConst::Bool(*b)),
						crate::mir::Value::String(s) => {
							return self.emit_const(&IrConst::String(s.clone()));
						}
						crate::mir::Value::Bytes(bs) => {
							return self.emit_const(&IrConst::Bytes(bs.clone()));
						}
						crate::mir::Value::UnionDescriminator(d) => {
							return self.emit_const(&IrConst::Discriminant(d.clone()));
						}
						_ => {}
					}
				}
				let toks = (self.ctx.core.lower)(&expr, false)?;
				Val {
					tokens: toks,
					ty: IrType::Pds(cv.ty.unwrap_or_default()),
				}
			}
		})
	}

	fn emit_expr(&mut self, expr: &IrExpr) -> Result<Val> {
		match expr {
			IrExpr::Var(v) => {
				let info = self
					.vars
					.get(v)
					.ok_or_else(|| anyhow!("unbound IR variable {v:?}"))?;
				Ok(Val {
					tokens: quote!($(info.ident.as_str())),
					ty: info.ty.clone(),
				})
			}
			IrExpr::Param(name) => {
				let arg_ident = self.ctx.core.arg(name.as_str());
				let param_ty = self
					.ctx
					.core
					.params
					.iter()
					.find(|(n, _)| n == name)
					.map(|(_, t)| *t)
					.unwrap_or_default();
				if !param_ty.is_valid() {
					return Ok(Val {
						tokens: quote!($arg_ident),
						ty: IrType::Int(TsInt::JS_LEN),
					});
				}
				Ok(Val {
					tokens: quote!($arg_ident),
					ty: IrType::Pds(param_ty),
				})
			}
			IrExpr::SelfVal => Ok(Val {
				tokens: quote!(_0),
				ty: IrType::Pds(self.ctx.core.id),
			}),
			IrExpr::Const(c) => self.emit_const(c),
			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind),
			IrExpr::Number { ty, val } => {
				if !ty.is_valid() {
					return self.emit_expr(val);
				}
				let resolved = self.unwrap_transparent(*ty);
				let vr = self.expr_range(val);
				let inner = match self.struct_ir(resolved).ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(val)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						quote!(($(v.tokens) !== $zero))
					}
					Some(Scalar::I64) => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						if vr.fits(IntRange::I64) {
							vt
						} else {
							quote!(BigInt.asIntN(64, $vt))
						}
					}
					Some(Scalar::U64) => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						if vr.fits(IntRange::U64) {
							vt
						} else {
							quote!(BigInt.asUintN(64, $vt))
						}
					}
					Some(s) if IntRange::from_scalar(s).is_some() => {
						let sr = IntRange::from_scalar(s).unwrap();
						if vr.fits(sr) {
							self.emit_js_number(val)?
						} else {
							let v = self.emit_expr(val)?;
							match Self::val_ts_int(&v) {
								Some(TsInt::BigInt) => {
									let vt = v.tokens;
									match s {
										Scalar::I8 => quote!(Number(BigInt.asIntN(8, $vt))),
										Scalar::U8 => quote!(Number(BigInt.asUintN(8, $vt))),
										Scalar::I16 => quote!(Number(BigInt.asIntN(16, $vt))),
										Scalar::U16 => quote!(Number(BigInt.asUintN(16, $vt))),
										Scalar::I32 => quote!(Number(BigInt.asIntN(32, $vt))),
										Scalar::U32 => quote!(Number(BigInt.asUintN(32, $vt))),
										_ => quote!(Number($vt)),
									}
								}
								_ => {
									let vt = js_atom(v.tokens);
									match s {
										Scalar::I8 => quote!(($vt << 24) >> 24),
										Scalar::U8 => quote!($vt & 0xff),
										Scalar::I16 => quote!(($vt << 16) >> 16),
										Scalar::U16 => quote!($vt & 0xffff),
										Scalar::I32 => quote!($vt | 0),
										Scalar::U32 => quote!($vt >>> 0),
										_ => vt,
									}
								}
							}
						}
					}
					_ => self.emit_js_number(val)?,
				};
				let tokens = self.brand_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::FloatVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::StringVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::BytesVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::BoolVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let tokens = self.brand_nominal(*ty, v.tokens);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
				})
			}
			IrExpr::RecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("RecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let fty = match self.struct_ir(resolved).ty.record_fields() {
					Some(fields) => fields
						.iter()
						.find(|(n, _)| n == field)
						.map(|(_, t)| *t)
						.unwrap_or_default(),
					None => match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => n
							.fields
							.iter()
							.find(|(n, _)| n == field)
							.map(|(_, t)| t.target)
							.unwrap_or_default(),
						_ => TypeId::default(),
					},
				};
				let fname = self.ctx.core.names.field(resolved, field.as_str());
				let bt = js_atom(bv.tokens);
				let mut tok = quote!($bt.$fname);
				if self.ctx.core.names.boxed(resolved, field) {
					tok = quote!($tok.value);
				}
				Ok(Val {
					tokens: tok,
					ty: IrType::Pds(fty),
				})
			}
			IrExpr::OptRecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("OptRecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let sir = self.struct_ir(resolved);
				let fshape = sir.ty.find_sparse_field(field).ok_or_else(|| {
					anyhow!(
						"sparse field {field:?} not found on {:?}",
						self.ctx.core.types[resolved].name
					)
				})?;
				let bt = js_atom(bv.tokens);
				match fshape {
					SparseField::Direct { ty: fty, .. } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
					SparseField::Optional { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf ?? null),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
					SparseField::Repeated { ty: fty } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($bt.$rf ?? null),
							ty: IrType::Option(Box::new(IrType::List(Box::new(IrType::Pds(
								fty,
							))))),
						})
					}
					SparseField::Oneof { group, ty: fty } => {
						let gf = self.ctx.core.names.field(resolved, group.as_str());
						let vname = self.ctx.core.names.variant(resolved, field.as_str());
						Ok(Val {
							tokens: quote!($(&bt).$(&gf)?.kind === $(quoted(vname)) ? $bt.$gf.value : null),
							ty: IrType::Option(Box::new(IrType::Pds(fty))),
						})
					}
				}
			}
			IrExpr::VirtualCall {
				ty,
				name,
				base,
				body,
			} => {
				let resolved = resolve_alias(self.ctx.core.types, *ty);
				let has_virt_fn = match &self.ctx.core.types[resolved].kind {
					TypeKind::Native(n) => n.virtual_fields.iter().any(|(v, _)| v == name),
					_ => false,
				};
				if has_virt_fn {
					let vty = match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => n
							.virtual_fields
							.iter()
							.find(|(v, _)| v == name)
							.map(|(_, t)| t.target)
							.unwrap_or_default(),
						_ => TypeId::default(),
					};
					let bv = self.emit_expr(base)?;
					let vfn = self
						.ctx
						.core
						.names
						.item(resolved, &format!("virtual_{}", name.as_str()));
					return Ok(Val {
						tokens: quote!($vfn($(bv.tokens))),
						ty: IrType::Pds(vty),
					});
				}
				self.emit_expr(body)
			}
			IrExpr::Unwrap(e) => {
				let v = self.emit_expr(e)?;
				let inner_ty = match &v.ty {
					IrType::Pds(id) if id.is_valid() => {
						let resolved = resolve_alias(self.ctx.core.types, *id);
						match self.struct_ir(resolved).ty.as_transparent() {
							Some(inner) => IrType::Pds(inner),
							None => v.ty.clone(),
						}
					}
					_ => v.ty.clone(),
				};
				Ok(Val {
					tokens: v.tokens,
					ty: inner_ty,
				})
			}
			IrExpr::AsInt(e) => {
				let v = self.emit_expr(e)?;
				match &v.ty {
					IrType::Int(_) => Ok(v),
					IrType::Bool => Ok(Val {
						tokens: quote!(($(v.tokens) ? 1 : 0)),
						ty: IrType::Int(IntRange::BOOL),
					}),
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(*id);
						let scalar = self
							.struct_ir(unwrapped)
							.ty
							.as_scalar()
							.or_else(|| scalar_of(self.ctx.core.types, unwrapped));
						match scalar {
							Some(Scalar::Bool) => Ok(Val {
								tokens: quote!(($(v.tokens) ? 1 : 0)),
								ty: IrType::Int(IntRange::BOOL),
							}),
							Some(s) if IntRange::from_scalar(s).is_some() => Ok(Val {
								tokens: v.tokens,
								ty: IrType::Int(IntRange::from_scalar(s).unwrap()),
							}),
							_ => Ok(Val {
								tokens: quote!(BigInt($(v.tokens))),
								ty: IrType::INT,
							}),
						}
					}
					_ => Ok(Val {
						tokens: quote!(BigInt($(v.tokens))),
						ty: IrType::INT,
					}),
				}
			}
			IrExpr::AsFloat(e) => {
				let v = self.emit_expr(e)?;
				let tok = match v.ty {
					IrType::Float(_) => v.tokens,
					IrType::Pds(id)
						if id.is_valid()
							&& matches!(
								scalar_of(self.ctx.core.types, self.unwrap_transparent(id)),
								Some(Scalar::F32 | Scalar::F64)
							) =>
					{
						v.tokens
					}
					_ => quote!(Number($(v.tokens))),
				};
				Ok(Val {
					tokens: tok,
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::AsBool(e) => {
				let v = self.emit_expr(e)?;
				let is_already_bool = matches!(v.ty, IrType::Bool)
					|| matches!(v.ty, IrType::Pds(id) if id.is_valid() && self.struct_ir(self.unwrap_transparent(id)).ty.as_scalar() == Some(Scalar::Bool));
				let tokens = if is_already_bool {
					v.tokens
				} else {
					quote!(Boolean($(v.tokens)))
				};
				Ok(Val {
					tokens,
					ty: IrType::Bool,
				})
			}
			IrExpr::AsBytes(e) => {
				let is_real = self.is_real_bytes(e);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size && !is_real {
					let len = self.bytes_len_in_size(v);
					return Ok(Val {
						tokens: len,
						ty: IrType::Bytes,
					});
				}
				match &v.ty {
					IrType::Bytes => Ok(v),
					IrType::String => {
						let enc = self.ctx.core.runtime("utf8_encode");
						Ok(Val {
							tokens: quote!($enc($(v.tokens))),
							ty: IrType::Bytes,
						})
					}
					IrType::Pds(id) if id.is_valid() => {
						match self.struct_ir(resolve_alias(self.ctx.core.types, *id)).ty.as_scalar() {
							Some(Scalar::String) => {
								let enc = self.ctx.core.runtime("utf8_encode");
								Ok(Val {
									tokens: quote!($enc($(v.tokens))),
									ty: IrType::Bytes,
								})
							}
							_ => Ok(Val {
								tokens: v.tokens,
								ty: IrType::Bytes,
							}),
						}
					}
					_ => Ok(v),
				}
			}
			IrExpr::AsString(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: v.tokens,
					ty: IrType::String,
				})
			}
			IrExpr::AsList(e) => self.emit_expr(e),
			IrExpr::WrapScalar { val, scalar } => {
				let sr = IntRange::from_scalar(*scalar).unwrap_or(IntRange::I128);
				match scalar {
					Scalar::I64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						Ok(Val {
							tokens: quote!(BigInt.asIntN(64, $vt)),
							ty: IrType::Int(sr),
						})
					}
					Scalar::U64 => {
						let vt = self.emit_int_as(val, TsInt::BigInt)?;
						Ok(Val {
							tokens: quote!(BigInt.asUintN(64, $vt)),
							ty: IrType::Int(sr),
						})
					}
					Scalar::Bool => {
						let v = self.emit_expr(val)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						Ok(Val {
							tokens: quote!(($(v.tokens) !== $zero ? 1 : 0)),
							ty: IrType::Int(IntRange::BOOL),
						})
					}
					Scalar::I8 | Scalar::U8 | Scalar::I16 | Scalar::U16 | Scalar::I32 | Scalar::U32 => {
						let v = self.emit_expr(val)?;
						let tok = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => {
								let vt = v.tokens;
								match scalar {
									Scalar::I8 => quote!(Number(BigInt.asIntN(8, $vt))),
									Scalar::U8 => quote!(Number(BigInt.asUintN(8, $vt))),
									Scalar::I16 => quote!(Number(BigInt.asIntN(16, $vt))),
									Scalar::U16 => quote!(Number(BigInt.asUintN(16, $vt))),
									Scalar::I32 => quote!(Number(BigInt.asIntN(32, $vt))),
									Scalar::U32 => quote!(Number(BigInt.asUintN(32, $vt))),
									_ => unreachable!(),
								}
							}
							_ => {
								let vt = js_atom(v.tokens);
								match scalar {
									Scalar::I8 => quote!(($vt << 24) >> 24),
									Scalar::U8 => quote!($vt & 0xff),
									Scalar::I16 => quote!(($vt << 16) >> 16),
									Scalar::U16 => quote!($vt & 0xffff),
									Scalar::I32 => quote!($vt | 0),
									Scalar::U32 => quote!($vt >>> 0),
									_ => unreachable!(),
								}
							}
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(sr),
						})
					}
					_ => self.emit_expr(val),
				}
			}
			IrExpr::Coerce { val, ty } => {
				let v = self.emit_expr(val)?;
				self.coerce_ts_val(v, *ty)
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = match op {
					BinOp::Add => "+",
					BinOp::Sub => "-",
					BinOp::Mul => "*",
					BinOp::Div => "/",
					_ => bail!("unsupported float binop {op:?}"),
				};
				Ok(Val {
					tokens: quote!($(js_atom(a.tokens)) $sym $(js_atom(b.tokens))),
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = ts_cmp_sym(*op);
				Ok(Val {
					tokens: quote!($(js_atom(a.tokens)) $sym $(js_atom(b.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::FloatToInt(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!(BigInt(Math.trunc($(v.tokens)))),
					ty: IrType::INT,
				})
			}
			IrExpr::IntToFloat(e) => {
				let tok = self.emit_js_number(e)?;
				Ok(Val {
					tokens: tok,
					ty: IrType::Float(FloatTy::F64),
				})
			}
			IrExpr::IntBin { op, lhs, rhs } => {
				let lr = self.expr_range(lhs);
				let rr = self.expr_range(rhs);
				let res_r = self.expr_range(expr);
				let can_number = match op {
					IntBinOp::Add
					| IntBinOp::Sub
					| IntBinOp::Mul
					| IntBinOp::Div
					| IntBinOp::Rem
					| IntBinOp::NextMultipleOf
					| IntBinOp::DivCeil => {
						lr.fits(IntRange::JS_SAFE)
							&& rr.fits(IntRange::JS_SAFE)
							&& res_r.fits(IntRange::JS_SAFE)
					}
					IntBinOp::BitAnd | IntBinOp::BitOr | IntBinOp::BitXor => {
						(lr.fits(IntRange::I32)
							&& rr.fits(IntRange::I32)
							&& res_r.fits(IntRange::I32))
							|| (lr.fits(IntRange::U32)
								&& rr.fits(IntRange::U32)
								&& res_r.fits(IntRange::U32))
					}
					IntBinOp::Shl => {
						rr.min >= 0
							&& rr.max < 32
							&& ((lr.fits(IntRange::I32) && res_r.fits(IntRange::I32))
								|| (lr.fits(IntRange::U32) && res_r.fits(IntRange::U32)))
					}
					IntBinOp::Shr => {
						rr.min >= 0
							&& rr.max < 32
							&& (lr.fits(IntRange::U32) || lr.fits(IntRange::I32))
					}
				};
				if can_number {
					let at = js_atom(self.emit_int_as(lhs, TsInt::Number)?);
					let bt = js_atom(self.emit_int_as(rhs, TsInt::Number)?);
					let tok = match op {
						IntBinOp::Add => quote!($at + $bt),
						IntBinOp::Sub => quote!($at - $bt),
						IntBinOp::Mul => quote!($at * $bt),
						IntBinOp::Div => quote!(Math.trunc($at / $bt)),
						IntBinOp::Rem => quote!($at % $bt),
						IntBinOp::NextMultipleOf => {
							quote!(((__a: number, __b: number) => { const __r = __a % __b; return __r === 0 ? __a : __a + (__b - __r); })($at, $bt))
						}
						IntBinOp::DivCeil => {
							if lr.min >= 0 && rr.min >= 1 {
								quote!(Math.ceil($at / $bt))
							} else {
								quote!(((__a: number, __b: number) => __a <= 0 ? 0 : Math.ceil(__a / __b))($at, $bt))
							}
						}
						IntBinOp::BitAnd => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at & $bt) >>> 0)
							} else {
								quote!($at & $bt)
							}
						}
						IntBinOp::BitOr => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at | $bt) >>> 0)
							} else {
								quote!($at | $bt)
							}
						}
						IntBinOp::BitXor => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at ^ $bt) >>> 0)
							} else {
								quote!($at ^ $bt)
							}
						}
						IntBinOp::Shl => {
							if res_r.max > i32::MAX as i128 {
								quote!(($at << $bt) >>> 0)
							} else {
								quote!($at << $bt)
							}
						}
						IntBinOp::Shr => {
							if lr.min >= 0 {
								quote!($at >>> $bt)
							} else {
								quote!($at >> $bt)
							}
						}
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::Int(res_r),
					})
				} else {
					let at = js_atom(self.emit_int_as(lhs, TsInt::BigInt)?);
					let bt = js_atom(self.emit_int_as(rhs, TsInt::BigInt)?);
					let tok = match op {
						IntBinOp::Add => quote!($at + $bt),
						IntBinOp::Sub => quote!($at - $bt),
						IntBinOp::Mul => quote!($at * $bt),
						IntBinOp::Div => quote!($at / $bt),
						IntBinOp::Rem => quote!($at % $bt),
						IntBinOp::NextMultipleOf => {
							quote!(((__a: bigint, __b: bigint) => { const __r = __a % __b; return __r === 0n ? __a : __a + (__b - __r); })($at, $bt))
						}
						IntBinOp::DivCeil => {
							quote!(((__a: bigint, __b: bigint) => __a <= 0n ? 0n : (__a + __b - 1n) / __b)($at, $bt))
						}
						IntBinOp::BitAnd => quote!($at & $bt),
						IntBinOp::BitOr => quote!($at | $bt),
						IntBinOp::BitXor => quote!($at ^ $bt),
						IntBinOp::Shl => quote!($at << $bt),
						IntBinOp::Shr => quote!($at >> $bt),
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::INT,
					})
				}
			}
			IrExpr::IntNeg(e) => {
				let res_r = self.expr_range(expr);
				let target = TsInt::from_range(res_r);
				let tok = js_atom(self.emit_int_as(e, target)?);
				Ok(Val {
					tokens: quote!(-$tok),
					ty: IrType::Int(target.range()),
				})
			}
			IrExpr::SignExtend { val, bits } => {
				let target_r = IntRange::signed_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					return self.emit_expr(val);
				}
				if *bits <= 32 {
					let v = self.emit_expr(val)?;
					let tok = match Self::val_ts_int(&v) {
						Some(TsInt::BigInt) => {
							quote!(Number(BigInt.asIntN($(bits.to_string()), $(v.tokens))))
						}
						_ => {
							let vt = js_atom(v.tokens);
							let shift = 32 - *bits;
							if shift == 0 {
								quote!($vt | 0)
							} else {
								quote!(($vt << $(shift.to_string())) >> $(shift.to_string()))
							}
						}
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target_r),
					});
				}
				let vt = self.emit_int_as(val, TsInt::BigInt)?;
				let raw = quote!(BigInt.asIntN($(bits.to_string()), $vt));
				if TsInt::from_range(target_r) == TsInt::Number {
					Ok(Val {
						tokens: quote!(Number($raw)),
						ty: IrType::Int(target_r),
					})
				} else {
					Ok(Val {
						tokens: raw,
						ty: IrType::Int(target_r),
					})
				}
			}
			IrExpr::MaskBits { val, bits } => {
				let target_r = IntRange::unsigned_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					return self.emit_expr(val);
				}
				if *bits <= 32 {
					let v = self.emit_expr(val)?;
					let tok = match Self::val_ts_int(&v) {
						Some(TsInt::BigInt) => {
							quote!(Number(BigInt.asUintN($(bits.to_string()), $(v.tokens))))
						}
						_ if *bits == 32 => quote!($(js_atom(v.tokens)) >>> 0),
						_ => {
							let mask = (1u32 << *bits) - 1;
							quote!($(js_atom(v.tokens)) & $(format!("{mask:#x}")))
						}
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target_r),
					});
				}
				let vt = self.emit_int_as(val, TsInt::BigInt)?;
				let raw = quote!(BigInt.asUintN($(bits.to_string()), $vt));
				if TsInt::from_range(target_r) == TsInt::Number {
					Ok(Val {
						tokens: quote!(Number($raw)),
						ty: IrType::Int(target_r),
					})
				} else {
					Ok(Val {
						tokens: raw,
						ty: IrType::Int(target_r),
					})
				}
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let sym = ts_cmp_sym(*op);
				let (at, bt) = match (const_int_of(lhs), const_int_of(rhs)) {
					(None, Some(rc)) => {
						let a = self.emit_expr(lhs)?;
						let a_ti = Self::val_ts_int(&a).unwrap_or(TsInt::BigInt);
						let target = if a_ti == TsInt::Number && IntRange::JS_SAFE.contains(rc) {
							TsInt::Number
						} else {
							TsInt::BigInt
						};
						(self.cast_val_to_int(a, target), Self::emit_int_lit(rc, target))
					}
					(Some(lc), None) => {
						let b = self.emit_expr(rhs)?;
						let b_ti = Self::val_ts_int(&b).unwrap_or(TsInt::BigInt);
						let target = if b_ti == TsInt::Number && IntRange::JS_SAFE.contains(lc) {
							TsInt::Number
						} else {
							TsInt::BigInt
						};
						(Self::emit_int_lit(lc, target), self.cast_val_to_int(b, target))
					}
					_ => {
						let a = self.emit_expr(lhs)?;
						let b = self.emit_expr(rhs)?;
						let common = TsInt::common(
							Self::val_ts_int(&a).unwrap_or(TsInt::BigInt),
							Self::val_ts_int(&b).unwrap_or(TsInt::BigInt),
						);
						(self.cast_val_to_int(a, common), self.cast_val_to_int(b, common))
					}
				};
				Ok(Val {
					tokens: quote!($(js_atom(at)) $sym $(js_atom(bt))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Eq(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let eq = self.ctx.core.runtime("equal");
				Ok(Val {
					tokens: quote!($eq($(a.tokens), $(b.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::And(lhs, rhs) => {
				match (
					self.range_env
						.eval_bool(lhs, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(rhs, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
					(Some(true), _) => return self.emit_expr(rhs),
					(_, Some(true)) => return self.emit_expr(lhs),
					_ => {}
				}
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let at = if is_logic_operand(lhs) { a.tokens } else { js_atom(a.tokens) };
				let bt = if is_logic_operand(rhs) { b.tokens } else { js_atom(b.tokens) };
				Ok(Val {
					tokens: quote!($at && $bt),
					ty: IrType::Bool,
				})
			}
			IrExpr::Or(lhs, rhs) => {
				match (
					self.range_env
						.eval_bool(lhs, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(rhs, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
					(Some(false), _) => return self.emit_expr(rhs),
					(_, Some(false)) => return self.emit_expr(lhs),
					_ => {}
				}
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let at = if is_logic_operand(lhs) { a.tokens } else { js_atom(a.tokens) };
				let bt = if is_logic_operand(rhs) { b.tokens } else { js_atom(b.tokens) };
				Ok(Val {
					tokens: quote!($at || $bt),
					ty: IrType::Bool,
				})
			}
			IrExpr::Not(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!(!$(js_atom(v.tokens))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				let c = self.emit_expr(cond)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let t = self.emit_expr(then_val)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let e = self.emit_expr(else_val)?;
				self.range_env = saved_env;
				let (ty, tt, et) = match (Self::val_ts_int(&t), Self::val_ts_int(&e)) {
					(Some(a), Some(b)) => {
						let target = TsInt::common(a, b);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(t, target),
							self.cast_val_to_int(e, target),
						)
					}
					_ => (t.ty, t.tokens, e.tokens),
				};
				Ok(Val {
					tokens: quote!(($(c.tokens) ? $tt : $et)),
					ty,
				})
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let sv = self.emit_expr(scrutinee)?;
				let scr_ident = &self.fresh("mscr");
				let scr_ty = sv.ty.clone();
				let scr_var = match scrutinee.as_ref() {
					IrExpr::Var(v) => Some(*v),
					_ => None,
				};
				struct PendingArm {
					conds: Vec<js::Tokens>,
					binds: Vec<js::Tokens>,
					val: Val,
				}
				let mut pending = Vec::with_capacity(arms.len());
				let mut common_int: Option<TsInt> = None;
				let mut any_non_int = false;
				let mut first_non_int_ty: Option<IrType> = None;
				for (pat, rhs) in arms {
					let prev_vars = self.vars.clone();
					let saved_env = self.range_env.clone();
					if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
						self.range_env.set_var(v, IntRange::exact(*n));
					}
					let mut conds = Vec::new();
					let mut binds = Vec::new();
					self.emit_pattern(
						pat,
						quote!($scr_ident),
						&scr_ty,
						&mut conds,
						&mut binds,
					)?;
					let rv = self.emit_expr(rhs)?;
					if let Some(ti) = Self::val_ts_int(&rv) {
						common_int = Some(match common_int {
							Some(prev) => TsInt::common(prev, ti),
							None => ti,
						});
					} else {
						any_non_int = true;
						if first_non_int_ty.is_none() {
							first_non_int_ty = Some(rv.ty.clone());
						}
					}
					self.vars = prev_vars;
					self.range_env = saved_env;
					let is_catchall = conds.is_empty();
					pending.push(PendingArm {
						conds,
						binds,
						val: rv,
					});
					if is_catchall {
						break;
					}
				}
				let unified_int = if !any_non_int { common_int } else { None };
				let ty = if let Some(ti) = unified_int {
					IrType::Int(ti.range())
				} else {
					first_non_int_ty.unwrap_or(IrType::Unit)
				};
				let mut branches = Vec::with_capacity(pending.len());
				for arm in pending {
					let rtok = if let Some(ti) = unified_int {
						self.cast_val_to_int(arm.val, ti)
					} else {
						arm.val.tokens
					};
					let binds = arm.binds;
					if arm.conds.is_empty() {
						branches.push(quote! {
							{
								$(for b in binds join($['\r']) => $b)
								return $rtok;
							}
						});
					} else {
						let conds = arm.conds;
						let cond_tok = if conds.len() == 1 {
							conds.into_iter().next().unwrap()
						} else {
							quote!($(for c in conds join( && ) => ($c)))
						};
						branches.push(quote! {
							if ($cond_tok) {
								$(for b in binds join($['\r']) => $b)
								return $rtok;
							}
						});
					}
				}
				Ok(Val {
					tokens: quote! {
						(() => {
							const $scr_ident = $(sv.tokens);
							$(for b in branches join($['\r']) => $b)
							throw new Error("non-exhaustive match");
						})()
					},
					ty,
				})
			}
			IrExpr::LetExpr {
				var,
				ty,
				val,
				body,
			} => {
				let v_r = self.expr_range(val);
				let v = self.emit_expr(val)?;
				let ident = Self::var_ident(*var, "l");
				let actual_ty = if matches!(v.ty, IrType::Int(_) | IrType::Float(_)) {
					v.ty.clone()
				} else {
					ty.clone()
				};
				let prev = self.vars.clone();
				let saved_env = self.range_env.clone();
				if let IrType::Int(decl_r) = ty {
					self.range_env
						.set_var(*var, v_r.intersect(*decl_r).unwrap_or(v_r));
				} else if let IrType::Pds(id) = &actual_ty {
					self.range_env.set_pds_var(*var, *id);
				}
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
					},
				);
				let b = self.emit_expr(body)?;
				self.vars = prev;
				self.range_env = saved_env;
				let b_ty = b.ty.clone();
				Ok(Val {
					tokens: quote! {
						(() => {
							const $ident = $(v.tokens);
							return $(b.tokens);
						})()
					},
					ty: b_ty,
				})
			}
			IrExpr::Len(e) => {
				let is_real = self.is_real_bytes(e);
				let len_r = self.expr_range(expr);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size && !is_real && matches!(v.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: v.tokens,
						ty: IrType::Int(len_r),
					});
				}
				let recv = js_atom(v.tokens);
				if matches!(v.ty, IrType::Bits) {
					return Ok(Val {
						tokens: quote!($recv.len),
						ty: IrType::Int(len_r),
					});
				}
				if self.is_map_type(&v.ty) {
					return Ok(Val {
						tokens: quote!($recv.size),
						ty: IrType::Int(len_r),
					});
				}
				Ok(Val {
					tokens: quote!($recv.length),
					ty: IrType::Int(len_r),
				})
			}
			IrExpr::Index { target, index } => {
				let tv = self.emit_expr(target)?;
				let idx_num = self.emit_js_number(index)?;
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(0),
						ty: IrType::U8,
					});
				}
				let recv = js_atom(tv.tokens);
				match &tv.ty {
					IrType::Bytes => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: IrType::U8,
					}),
					IrType::List(inner) => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: (**inner).clone(),
					}),
					_ => Ok(Val {
						tokens: quote!($recv[$idx_num]),
						ty: IrType::Unit,
					}),
				}
			}
			IrExpr::Slice { target, start, end } => {
				let tv = self.emit_expr(target)?;
				let s_num = self.emit_js_number(start)?;
				let e_num = self.emit_js_number(end)?;
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(Math.max(0, $(js_atom(e_num)) - $(js_atom(s_num)))),
						ty: tv.ty,
					});
				}
				let ty = tv.ty.clone();
				let recv = js_atom(tv.tokens);
				Ok(Val {
					tokens: quote!($recv.slice($s_num, $e_num)),
					ty,
				})
			}
			IrExpr::Concat(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				if self.mode == Mode::Size && matches!(a.ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(($(a.tokens) + $(b.tokens))),
						ty: IrType::Bytes,
					});
				}
				let ty = a.ty.clone();
				Ok(Val {
					tokens: quote! {
						((__a: Uint8Array, __b: Uint8Array) => {
							const __c = new Uint8Array(__a.length + __b.length);
							__c.set(__a, 0);
							__c.set(__b, __a.length);
							return __c;
						})($(a.tokens), $(b.tokens))
					},
					ty,
				})
			}
			IrExpr::StartsWith { bytes, prefix } => {
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				let pv = self.emit_expr(prefix)?;
				Ok(Val {
					tokens: quote! {
						((__b: Uint8Array, __p: Uint8Array) => {
							if (__b.length < __p.length) return false;
							for (let __i = 0; __i < __p.length; __i++) {
								if (__b[__i] !== __p[__i]) return false;
							}
							return true;
						})($(bv.tokens), $(pv.tokens))
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyNonZero(bytes) => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((__b) => __b !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
					});
				}
				let bv = self.emit_expr(bytes)?;
				let m = format!("{mask:#x}");
				Ok(Val {
					tokens: quote!($(js_atom(bv.tokens)).some((__b) => (__b & $m) !== 0)),
					ty: IrType::Bool,
				})
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let bv = self.emit_expr(bytes)?;
				if self.mode == Mode::Size {
					return Ok(bv);
				}
				let idx_num = self.emit_js_number(index)?;
				let val_num = self.emit_js_number(val)?;
				Ok(Val {
					tokens: quote! {
						((__b: Uint8Array, __i: number, __v: number) => {
							const __c = __b.slice();
							__c[__i] = __v & 0xff;
							return __c;
						})($(bv.tokens), $idx_num, $val_num)
					},
					ty: IrType::Bytes,
				})
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let sym = ts_cmp_sym(*op);
				Ok(Val {
					tokens: quote! {
						(((__a: Uint8Array, __b: Uint8Array) => {
							const __n = Math.min(__a.length, __b.length);
							for (let __i = 0; __i < __n; __i++) {
								if (__a[__i] !== __b[__i]) return __a[__i] - __b[__i];
							}
							return __a.length - __b.length;
						})($(a.tokens), $(b.tokens)) $sym 0)
					},
					ty: IrType::Bool,
				})
			}
			IrExpr::ZeroBytes(len) => {
				let l_num = self.emit_js_number(len)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: l_num,
						ty: IrType::Bytes,
					});
				}
				Ok(Val {
					tokens: quote!(new Uint8Array($l_num)),
					ty: IrType::Bytes,
				})
			}
			IrExpr::MakeList { elem_ty, items } => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					toks.push(self.emit_expr(item)?.tokens);
				}
				Ok(Val {
					tokens: quote!([$(for t in toks join(, ) => $t)]),
					ty: IrType::List(Box::new(elem_ty.clone())),
				})
			}
			IrExpr::ListPush { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let ty = lv.ty.clone();
				Ok(Val {
					tokens: quote!([...$(lv.tokens), $(iv.tokens)]),
					ty,
				})
			}
			IrExpr::ListContains { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let eq = self.ctx.core.runtime("equal");
				Ok(Val {
					tokens: quote!($(js_atom(lv.tokens)).some((__x) => $eq(__x, $(iv.tokens)))),
					ty: IrType::Bool,
				})
			}
			IrExpr::Tuple(items) => {
				let mut toks = Vec::with_capacity(items.len());
				let mut tys = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					tys.push(iv.ty);
					toks.push(iv.tokens);
				}
				Ok(Val {
					tokens: quote!([$(for t in toks join(, ) => $t)] as const),
					ty: IrType::Tuple(tys),
				})
			}
			IrExpr::TupleGet { tuple, index } => {
				let tv = self.emit_expr(tuple)?;
				let elem_ty = match &tv.ty {
					IrType::Tuple(ts) => ts.get(*index).cloned().unwrap_or(IrType::Unit),
					_ => IrType::Unit,
				};
				Ok(Val {
					tokens: quote!($(js_atom(tv.tokens))[$(index.to_string())]),
					ty: elem_ty,
				})
			}
			IrExpr::Some(e) => {
				let v = self.emit_expr(e)?;
				let ty = IrType::Option(Box::new(v.ty));
				Ok(Val {
					tokens: v.tokens,
					ty,
				})
			}
			IrExpr::IsSome(e) => {
				let v = self.emit_expr(e)?;
				Ok(Val {
					tokens: quote!($(js_atom(v.tokens)) !== null),
					ty: IrType::Bool,
				})
			}
			IrExpr::UnwrapOr { opt, default } => {
				let ov = self.emit_expr(opt)?;
				let dv = self.emit_expr(default)?;
				let ty = dv.ty;
				Ok(Val {
					tokens: quote!($(js_atom(ov.tokens)) ?? $(js_atom(dv.tokens))),
					ty,
				})
			}
			IrExpr::Utf8Encode(e) => {
				let v = self.emit_expr(e)?;
				let enc = self.ctx.core.runtime("utf8_encode");
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($enc($(v.tokens)).length),
						ty: IrType::Bytes,
					});
				}
				Ok(Val {
					tokens: quote!($enc($(v.tokens))),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BitsToBytes(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(Math.ceil(($(v.tokens)) / 8)),
						ty: IrType::Bytes,
					});
				}
				Ok(Val {
					tokens: quote!(($(v.tokens)).bytes),
					ty: IrType::Bytes,
				})
			}
			IrExpr::BytesToBits(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(($(v.tokens)) * 8),
						ty: IrType::Bits,
					});
				}
				Ok(Val {
					tokens: quote!(((__bs: Uint8Array) => ({ bytes: __bs, len: __bs.length * 8 }))($(v.tokens))),
					ty: IrType::Bits,
				})
			}
			IrExpr::PdsList(e) => self.emit_expr(e),
		}
	}

	fn emit_construct(&mut self, ty: TypeId, kind: &ConstructKind) -> Result<Val> {
		let resolved = resolve_alias(self.ctx.core.types, ty);
		let sir = self.struct_ir(resolved);
		let inner = match kind {
			ConstructKind::Literal(e) => {
				if !ty.is_valid() {
					return self.emit_expr(e);
				}
				match sir.ty.as_scalar() {
					Some(Scalar::Bool) => {
						let v = self.emit_expr(e)?;
						let zero = match Self::val_ts_int(&v) {
							Some(TsInt::BigInt) => quote!(0n),
							_ => quote!(0),
						};
						quote!(($(v.tokens) !== $zero))
					}
					Some(Scalar::I64 | Scalar::U64) => self.emit_int_as(e, TsInt::BigInt)?,
					Some(s) if s.is_number() && !matches!(s, Scalar::F32 | Scalar::F64) => {
						self.emit_js_number(e)?
					}
					_ => self.emit_expr(e)?.tokens,
				}
			}
			ConstructKind::Wrap(e) => {
				let v = self.emit_expr(e)?;
				if let Some((_, slot)) = sir.ty.as_option_ref() {
					let slot_ident = Ident::new(slot);
					self.ctx.core.names.slot_new(resolved, &slot_ident, v.tokens)
				} else {
					v.tokens
				}
			}
			ConstructKind::Record(fields) => {
				if sir.is_unit() {
					quote!(null)
				} else {
					let mut parts = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						let val_tok = self.ctx.core.names.slot_new(resolved, fname, v.tokens);
						let rf = self.ctx.core.names.field(resolved, fname.as_str());
						parts.push(quote!($rf: $val_tok));
					}
					quote!({ $(for p in parts join(, ) => $p) })
				}
			}
			ConstructKind::SparseRecord(entries) => {
				let ty_name = self.ctx.core.names.ty(resolved);
				let msg = self.fresh("msg");
				let msg_ref = &msg;
				let mut stmts = Vec::with_capacity(entries.len() + 2);
				stmts.push(quote!(const $msg_ref: Partial<$(&ty_name)> = {};));
				for (fname, fexpr) in entries {
					let Some(fshape) = sir.ty.find_sparse_field(fname) else {
						bail!(
							"sparse field {fname:?} not found on {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let v = self.emit_expr(fexpr)?;
					let vt = v.tokens;
					match fshape {
						SparseField::Direct {
							ty: fty,
							default: Some(def),
						} => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							let default_variant = match def {
								FieldDefault::Variant(v) => Some(v),
								FieldDefault::Zero => None,
							};
							let zero = self.ts_zero_default(fty, default_variant);
							stmts.push(quote! {
								{
									const __v = $vt;
									$msg_ref.$rf = __v !== null ? __v : $zero;
								}
							});
						}
						SparseField::Direct { default: None, .. }
						| SparseField::Optional { .. }
						| SparseField::Repeated { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							stmts.push(quote! {
								{
									const __v = $vt;
									if (__v !== null) {
										$msg_ref.$rf = __v;
									}
								}
							});
						}
						SparseField::Oneof { group, .. } => {
							let gf = self.ctx.core.names.field(resolved, group.as_str());
							let vname = self.ctx.core.names.variant(resolved, fname.as_str());
							stmts.push(quote! {
								{
									const __v = $vt;
									if (__v !== null) {
										$msg_ref.$gf = { kind: $(quoted(vname)), value: __v };
									}
								}
							});
						}
					}
				}
				stmts.push(quote!(return $msg_ref as $ty_name;));
				quote! {
					(() => {
						$(for s in stmts join($['\r']) => $s)
					})()
				}
			}
			ConstructKind::Variant(name, payloads) => match &sir.ty {
				StructType::Sum {
					repr: SumRepr::Option,
					..
				} if name.as_str() == "none" => quote!(null),
				StructType::Sum { variants, .. } if variants.is_empty() => {
					for p in payloads {
						let pv = self.emit_expr(p)?;
						if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, pid)).is_never()) {
							return Ok(Val {
								tokens: pv.tokens,
								ty: IrType::Pds(ty),
							});
						}
					}
					quote!(((() => { throw new Error("unreachable"); })() as never))
				}
				StructType::Sum {
					variants,
					repr: repr @ (SumRepr::Tagged | SumRepr::UntaggedTs),
					..
				} => {
					let allow_ts_bool = *repr == SumRepr::Tagged;
					let ts_untagged = *repr == SumRepr::UntaggedTs;
					if allow_ts_bool
						&& let Some(truthy) = &self.ctx.core.types[resolved].ts_bool
					{
						let b = (*truthy == *name).to_string();
						return Ok(Val {
							tokens: quote!($b),
							ty: IrType::Pds(ty),
						});
					}
					let Some(variant) = variants.iter().find(|v| v.name == *name) else {
						for p in payloads {
							let pv = self.emit_expr(p)?;
							if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && self.struct_ir(resolve_alias(self.ctx.core.types, pid)).is_never()) {
								return Ok(Val {
									tokens: pv.tokens,
									ty: IrType::Pds(ty),
								});
							}
						}
						bail!(
							"variant {name:?} not found in {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let vinfo = variant.payload_info().ok_or_else(|| {
						anyhow!("unsupported variant payload in {:?}", variant.name)
					})?;
					let kind = self.ctx.core.names.variant(resolved, variant.name.as_str());
					if ts_untagged {
						if payloads.is_empty() {
							quote!($(quoted(kind)))
						} else {
							self.emit_expr(&payloads[0])?.tokens
						}
					} else {
						let mut parts = vec![quote!(kind: $(quoted(kind)))];
						let last_idx = payloads.len().saturating_sub(1);
						for (i, p) in payloads.iter().enumerate() {
							let pv = self.emit_expr(p)?;
							let mut tok = pv.tokens;
							if i == last_idx
								&& let Some(elem) = vinfo.ts_list_elem
								&& let Some(ta) = typed_array(self.ctx.core.names, elem)
							{
								tok = quote!(new $ta($tok));
							}
							if i == last_idx
								&& let Some(slot) = vinfo.slot
							{
								tok = self.ctx.core.names.slot_new(resolved, slot, tok);
							}
							let fname = vinfo.ts_fields.get(i).copied().unwrap_or("value");
							parts.push(quote!($fname: $tok));
						}
						quote!({ $(for p in parts join(, ) => $p) })
					}
				}
				other => bail!("ConstructKind::Variant on {other:?}"),
			},
			ConstructKind::List(items) => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					toks.push(self.emit_expr(item)?.tokens);
				}
				self.finish_list_construct(&sir, quote!([$(for t in toks join(, ) => $t)]))
			}
			ConstructKind::ListExpr(e) => {
				let v = self.emit_expr(e)?;
				self.finish_list_construct(&sir, v.tokens)
			}
		};
		let tokens = self.brand_nominal(ty, inner);
		Ok(Val {
			tokens,
			ty: IrType::Pds(ty),
		})
	}

	fn finish_list_construct(&self, sir: &StructIr, arr_tok: js::Tokens) -> js::Tokens {
		if let Some(elem) = sir
			.ty
			.as_list()
			.or_else(|| sir.ty.as_fixed_array().map(|(e, _, _)| e))
		{
			match typed_array(self.ctx.core.names, elem) {
				Some(ta) => quote!(new $ta($arr_tok)),
				None => arr_tok,
			}
		} else if sir.ty.as_map().is_some() {
			quote!(new Map($arr_tok))
		} else {
			arr_tok
		}
	}

	fn brand_nominal(&self, ty: TypeId, inner: js::Tokens) -> js::Tokens {
		if ty.is_valid() && self.ctx.core.types[ty].nominal {
			let nty = self.ctx.core.names.ty(ty);
			quote!(($inner as $nty))
		} else {
			inner
		}
	}

	fn ts_zero_default(&self, ty: TypeId, default_variant: Option<&Ident>) -> js::Tokens {
		let resolved = resolve_alias(self.ctx.core.types, ty);
		let raw = if let Some(s) = scalar_of(self.ctx.core.types, resolved) {
			match s {
				Scalar::Bool => quote!(false),
				Scalar::String => quote!($(quoted(""))),
				Scalar::Bytes => quote!(new Uint8Array(0)),
				Scalar::I64 | Scalar::U64 => quote!(0n),
				_ => quote!(0),
			}
		} else if let Some(v) = default_variant {
			let vname = self.ctx.core.names.variant(resolved, v.as_str());
			quote!($(quoted(vname)))
		} else {
			let wide = match &self.struct_ir(resolved).ty {
				StructType::Sum {
					variants,
					repr: SumRepr::Tagged | SumRepr::UntaggedTs,
					..
				} => variants
					.last()
					.and_then(|v| v.payload_info())
					.and_then(|vi| vi.payload_tys.first().copied())
					.and_then(|t| scalar_of(self.ctx.core.types, t))
					.is_some_and(|s| matches!(s, Scalar::I64 | Scalar::U64)),
				_ => false,
			};
			if wide { quote!(0n) } else { quote!(0) }
		};
		self.brand_nominal(ty, raw)
	}

	fn coerce_ts_val(&self, v: Val, target_ty: TypeId) -> Result<Val> {
		if !target_ty.is_valid() {
			return Ok(v);
		}
		let dst_scalar = scalar_of(self.ctx.core.types, self.unwrap_transparent(target_ty));
		let dst_wide = matches!(dst_scalar, Some(Scalar::I64 | Scalar::U64));
		let src_wide = match v.ty {
			IrType::Int(r) => TsInt::from_range(r) == TsInt::BigInt,
			IrType::Pds(s) if s.is_valid() => {
				matches!(
					scalar_of(self.ctx.core.types, self.unwrap_transparent(s)),
					Some(Scalar::I64 | Scalar::U64)
				)
			}
			_ => false,
		};
		let tok = if dst_wide && !src_wide {
			quote!(BigInt($(v.tokens)))
		} else if !dst_wide
			&& src_wide
			&& dst_scalar.is_some_and(|s| s.is_number())
		{
			quote!(Number($(v.tokens)))
		} else {
			v.tokens
		};
		let tok = self.brand_nominal(target_ty, tok);
		Ok(Val {
			tokens: tok,
			ty: IrType::Pds(target_ty),
		})
	}

	fn emit_negated_bool(&mut self, expr: &IrExpr) -> Result<js::Tokens> {
		match expr {
			IrExpr::Not(inner) => Ok(self.emit_expr(inner)?.tokens),
			IrExpr::IntCmp { op, lhs, rhs } => {
				let neg = IrExpr::IntCmp {
					op: negate_cmp(*op),
					lhs: lhs.clone(),
					rhs: rhs.clone(),
				};
				Ok(self.emit_expr(&neg)?.tokens)
			}
			IrExpr::IsSome(inner) => {
				let v = self.emit_expr(inner)?;
				Ok(quote!($(js_atom(v.tokens)) === null))
			}
			IrExpr::And(a, b) => {
				match (
					self.range_env
						.eval_bool(a, self.ctx.core.types, self.ctx.core.elab.reg),
					self.range_env
						.eval_bool(b, self.ctx.core.types, self.ctx.core.elab.reg),
				) {
					(Some(true), _) => return self.emit_negated_bool(b),
					(_, Some(true)) => return self.emit_negated_bool(a),
					_ => {}
				}
				if can_negate_cleanly(a) && can_negate_cleanly(b) {
					let na = self.emit_negated_bool(a)?;
					let nb = self.emit_negated_bool(b)?;
					Ok(quote!($na || $nb))
				} else {
					let c = self.emit_expr(expr)?;
					Ok(quote!(!$(js_atom(c.tokens))))
				}
			}
			_ => {
				let c = self.emit_expr(expr)?;
				Ok(quote!(!$(js_atom(c.tokens))))
			}
		}
	}

	fn bytes_len_in_size(&self, v: Val) -> js::Tokens {
		match &v.ty {
			IrType::Bytes | IrType::Bits => v.tokens,
			_ => quote!($(js_atom(v.tokens)).length),
		}
	}
}

fn js_atom(t: js::Tokens) -> js::Tokens {
	let s = t.to_string().unwrap_or_default();
	if is_atomic_expr(&s, false) {
		t
	} else {
		quote!(($t))
	}
}

fn const_int_of(expr: &IrExpr) -> Option<i128> {
	match expr {
		IrExpr::Const(IrConst::Int(n)) => Some(*n),
		IrExpr::Const(IrConst::Pds(cv)) => cv.unwrap_transparent().as_int(),
		IrExpr::AsInt(inner) | IrExpr::Unwrap(inner) => const_int_of(inner),
		_ => None,
	}
}

fn ts_bit_pattern_literal(pat: &BitPattern) -> js::Tokens {
	let text: String = pat
		.bits
		.iter()
		.map(|b| if b { '1' } else { '0' })
		.collect();
	if pat.len() <= 31 {
		quote!($(format!("0b1_{text}")))
	} else {
		quote!($(format!("0b1_{text}n")))
	}
}

fn scalar_byte_width(s: Scalar) -> Result<usize> {
	Ok(match s {
		Scalar::I8 | Scalar::U8 | Scalar::Bool => 1,
		Scalar::I16 | Scalar::U16 => 2,
		Scalar::I32 | Scalar::U32 | Scalar::F32 => 4,
		Scalar::I64 | Scalar::U64 | Scalar::F64 => 8,
		other => bail!("no fixed byte width for {other:?}"),
	})
}

fn ts_cmp_sym(op: CmpOp) -> &'static str {
	match op {
		CmpOp::Eq => "===",
		CmpOp::Ne => "!==",
		CmpOp::Lt => "<",
		CmpOp::Le => "<=",
		CmpOp::Gt => ">",
		CmpOp::Ge => ">=",
	}
}

fn block_calls_bits_codec(blk: &Block) -> bool {
	struct Finder(bool);
	impl IrVisitor for Finder {
		fn visit_op(&mut self, op: &Op) {
			if self.0 {
				return;
			}
			match op {
				Op::CallEncode { codec: "bits", .. }
				| Op::CallDecode { codec: "bits", .. }
				| Op::WriteBitPattern(_)
				| Op::ChooseBitPattern(_)
				| Op::WriteCsn1Padding { .. }
				| Op::WriteZeroBits(_)
				| Op::SkipBits(_)
				| Op::ReadRestBits => {
					self.0 = true;
				}
				_ => walk_op(self, op),
			}
		}
	}
	let mut f = Finder(false);
	blk.accept(&mut f);
	f.0
}
