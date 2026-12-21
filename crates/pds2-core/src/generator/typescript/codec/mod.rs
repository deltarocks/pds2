mod expr;
mod op;
mod pat;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;
use genco::prelude::*;

use crate::codec::{
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, IntRange, IrExpr, IrType, Op, RangeEnv,
	VarId, block_diverges, collect_byte_inspected_vars, const_int_of,
};
use crate::generator::common::{is_atomic_expr, resolve_alias};
use crate::hir::TypeId;
use crate::lang::js;
use crate::specializer::{CodecCx, TsCodecCx, Wire};
use crate::struct_ir::{StructIr, resolve_struct_ir};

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
	let ser_body = if is_never {
		quote!(return _0;)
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
		quote!(return _0;)
	} else {
		let mut em = TsEmitter::new(ctx, Mode::Size, &ir.encode);
		if let Some(expr) = em.try_emit_simple_size(&ir.encode)? {
			quote!(return $expr;)
		} else {
			let body = em.emit_block_stmts(&ir.encode)?;
			quote! {
				let __size = 0;
				$body
				return __size;
			}
		}
	};

	let out_param = if ts_tokens_mention_ident(&ser_body, "output") {
		"output"
	} else {
		"_output"
	};
	let in_param = if ts_tokens_mention_ident(&de_body, "input") {
		quote!(input: $pinput)
	} else {
		quote!(_input: $pinput)
	};
	let de_params = ctx.de_params(in_param);

	Ok(quote! {
		export function $(ctx.func("serialize"))(_0: Ty, $out_param: $poutput): void {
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
			.map(|c| {
				if c.is_ascii_alphanumeric() || c == '_' {
					c
				} else {
					'_'
				}
			})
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
	fn try_emit_simple_size(&mut self, blk: &Block) -> Result<Option<js::Tokens>> {
		use crate::codec::Stmt;
		match blk.stmts.as_slice() {
			[] => Ok(Some(quote!(0))),
			[Stmt::Do(Op::WriteZeroBits(count))] | [Stmt::Do(Op::WriteBits { count, .. })] => {
				Ok(Some(self.emit_js_number(count)?))
			}
			[Stmt::Do(Op::WriteBitPattern(pat))] => Ok(Some(quote!($(pat.len().to_string())))),
			[Stmt::Do(Op::CallEncode { ty, codec, val, .. })] => {
				let (call_ty, actual_val) = match val {
					IrExpr::Coerce { val: inner, ty: cty }
						if cty.is_valid() && self.ctx.core.types[*cty].nominal =>
					{
						(*cty, inner.as_ref())
					}
					IrExpr::Coerce { val: inner, .. } => (*ty, inner.as_ref()),
					_ => (*ty, val),
				};
				if self.ctx.core.types.is_void(call_ty) {
					return Ok(Some(quote!(0)));
				}
				let v = self.emit_expr(actual_val)?;
				let v = self.coerce_ts_val(v, call_ty)?;
				let vt = v.tokens;
				let sz = if *codec == self.ctx.codec() {
					self.ctx.core.names.sized(call_ty, vt)
				} else {
					let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
					quote!($f($vt))
				};
				Ok(Some(sz))
			}
			_ => Ok(None),
		}
	}
}

fn ts_tokens_mention_ident(tokens: &js::Tokens, ident: &str) -> bool {
	let s = tokens.to_string().unwrap_or_default();
	s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
		.any(|w| w == ident)
}

fn js_atom(t: js::Tokens) -> js::Tokens {
	let s = t.to_string().unwrap_or_default();
	if is_atomic_expr(&s, false) {
		t
	} else {
		quote!(($t))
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
