mod expr;
mod op;
mod pat;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::codec::{
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, FloatTy, IntRange, IrConst, IrExpr, IrType,
	Op, RangeEnv, VarId, collect_byte_inspected_vars, collect_multi_use_vars, const_int_of,
};
use crate::generator::common::{is_atomic_expr, is_bin_operand, resolve_alias};
use crate::hir::TypeId;
use crate::specializer::{CodecCx, RustCodecCx, Scalar, Wire};
use crate::struct_ir::{StructIr, resolve_struct_ir};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
	Encode,
	Decode,
	Size,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WireTarget {
	/// Using the current `output` (`&mut Output`) or `input` (`&mut Input`) directly.
	Outer(Wire),
	/// Inside an inline bit-buffer (no `pds::bits` crate dependency, e.g. `protodef::Bitfield`).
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

/// Fixed-width Rust integer type selected from cross-platform `IntRange`.
/// Deliberately has NO `Usize` variant — `usize` only appears at Rust stdlib FFI boundaries.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RustInt {
	U8,
	U16,
	U32,
	U64,
	I8,
	I16,
	I32,
	I64,
	I128,
}

impl RustInt {
	const fn range(self) -> IntRange {
		match self {
			Self::U8 => IntRange::U8,
			Self::U16 => IntRange::U16,
			Self::U32 => IntRange::U32,
			Self::U64 => IntRange::U64,
			Self::I8 => IntRange::I8,
			Self::I16 => IntRange::I16,
			Self::I32 => IntRange::I32,
			Self::I64 => IntRange::I64,
			Self::I128 => IntRange::I128,
		}
	}

	const fn name(self) -> &'static str {
		match self {
			Self::U8 => "u8",
			Self::U16 => "u16",
			Self::U32 => "u32",
			Self::U64 => "u64",
			Self::I8 => "i8",
			Self::I16 => "i16",
			Self::I32 => "i32",
			Self::I64 => "i64",
			Self::I128 => "i128",
		}
	}

	const fn bit_width(self) -> u32 {
		match self {
			Self::U8 | Self::I8 => 8,
			Self::U16 | Self::I16 => 16,
			Self::U32 | Self::I32 => 32,
			Self::U64 | Self::I64 => 64,
			Self::I128 => 128,
		}
	}

	const fn is_signed(self) -> bool {
		matches!(
			self,
			Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128
		)
	}

	const fn from_scalar(s: Scalar) -> Option<Self> {
		Some(match s {
			Scalar::U8 => Self::U8,
			Scalar::U16 => Self::U16,
			Scalar::U32 => Self::U32,
			Scalar::U64 => Self::U64,
			Scalar::I8 => Self::I8,
			Scalar::I16 => Self::I16,
			Scalar::I32 => Self::I32,
			Scalar::I64 => Self::I64,
			_ => return None,
		})
	}

	const fn from_range(r: IntRange) -> Self {
		if r.min >= 0 {
			if r.max <= u8::MAX as i128 {
				Self::U8
			} else if r.max <= u16::MAX as i128 {
				Self::U16
			} else if r.max <= u32::MAX as i128 {
				Self::U32
			} else if r.max <= u64::MAX as i128 {
				Self::U64
			} else {
				Self::I128
			}
		} else if r.min >= i8::MIN as i128 && r.max <= i8::MAX as i128 {
			Self::I8
		} else if r.min >= i16::MIN as i128 && r.max <= i16::MAX as i128 {
			Self::I16
		} else if r.min >= i32::MIN as i128 && r.max <= i32::MAX as i128 {
			Self::I32
		} else if r.min >= i64::MIN as i128 && r.max <= i64::MAX as i128 {
			Self::I64
		} else {
			Self::I128
		}
	}

	const fn from_unsigned_range(r: IntRange) -> Option<Self> {
		if r.max <= u8::MAX as i128 {
			Some(Self::U8)
		} else if r.max <= u16::MAX as i128 {
			Some(Self::U16)
		} else if r.max <= u32::MAX as i128 {
			Some(Self::U32)
		} else if r.max <= u64::MAX as i128 {
			Some(Self::U64)
		} else {
			None
		}
	}

	const fn common(a: Self, b: Self) -> Self {
		Self::from_range(a.range().union(b.range()))
	}

	/// Widen `self` so that shifting by `max_shift` never overflows Rust's shift width check.
	const fn widen_for_shift(self, max_shift: i128) -> Self {
		let mut ty = self;
		while (ty.bit_width() as i128) <= max_shift {
			ty = match ty {
				Self::U8 => Self::U16,
				Self::U16 => Self::U32,
				Self::U32 => Self::U64,
				Self::U64 => Self::I128,
				Self::I8 => Self::I16,
				Self::I16 => Self::I32,
				Self::I32 => Self::I64,
				Self::I64 | Self::I128 => return Self::I128,
			};
		}
		ty
	}
}

#[derive(Clone)]
struct Val {
	tokens: rust::Tokens,
	ty: IrType,
	is_ref: bool,
}

#[derive(Clone)]
struct VarInfo {
	ident: String,
	ty: IrType,
	is_ref: bool,
}

pub fn emit_functions(ctx: &RustCodecCx) -> Result<rust::Tokens> {
	let rt = CodecRuntime::new(ctx.core.elab);
	let ir = rt.lower(ctx.core.id, ctx.codec())?;
	let sir = resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let is_never = sir.is_never();

	let (_, poutput, presult) = ctx.io();
	let (poutput, presult) = (&poutput, &presult);
	let lt = &ctx.lt();
	let this = &ctx.this();

	let ser_body = if is_never {
		quote!(match *_0 {})
	} else {
		let mut em = RustEmitter::new(ctx, Mode::Encode, &ir.encode);
		let body = em.emit_block_stmts(&ir.encode)?;
		if em.block_diverges(&ir.encode) {
			body
		} else {
			quote! {
				$body
				Ok(())
			}
		}
	};

	let de_body = {
		let mut em = RustEmitter::new(ctx, Mode::Decode, &ir.decode);
		if em.block_diverges(&ir.decode) {
			em.emit_block_stmts(&ir.decode)?
		} else {
			let (stmts, ret) = em.emit_block_parts(&ir.decode)?;
			let ret_owned = em.as_owned(ret)?;
			quote! {
				$stmts
				Ok($ret_owned)
			}
		}
	};

	let size_body = if is_never {
		quote!(match *_0 {})
	} else {
		let mut em = RustEmitter::new(ctx, Mode::Size, &ir.encode);
		if let Some(expr) = em.try_emit_simple_size(&ir.encode)? {
			expr
		} else {
			let body = em.emit_block_stmts(&ir.encode)?;
			quote! {
				let mut __size: usize = 0;
				$body
				__size
			}
		}
	};

	let out_param = if tokens_mention_ident(&ser_body, "output") {
		"output"
	} else {
		"_output"
	};
	let in_param = if tokens_mention_ident(&de_body, "input") {
		quote!(input: &mut $(ctx.input()))
	} else {
		quote!(_input: &mut $(ctx.input()))
	};
	let de_params = ctx.de_params(in_param);

	Ok(quote! {
		pub fn $(ctx.func("serialize"))$lt$(ctx.ser_generics())(_0: &$this, $out_param: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
			$ser_body
		}

		pub fn $(ctx.func("deserialize"))$lt$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
			$de_body
		}

		pub fn $(ctx.func("size_of"))$lt$(ctx.size_generics())(_0: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
			$size_body
		}
	})
}

struct RustEmitter<'c, 'a> {
	ctx: &'c RustCodecCx<'c, 'a>,
	mode: Mode,
	target: WireTarget,
	vars: BTreeMap<VarId, VarInfo>,
	/// Variables read multiple times (or across loop iterations), so non-Copy values borrow instead of moving.
	multi_use_vars: BTreeSet<VarId>,
	/// Variables bound to `(&K, &V)` tuples (from `BTreeMap::iter()`), whose fields are already references.
	tuple_of_refs: BTreeSet<VarId>,
	/// Variables whose values derive from `IrExpr::Param` in Encode/Size mode (where no `args` exist).
	param_vars: BTreeSet<VarId>,
	/// Variables whose byte contents (not just length) are inspected in `root`.
	byte_inspected_vars: BTreeSet<VarId>,
	/// Variables in `Mode::Size` that actually hold a `Vec<u8>` (not a `usize` byte count).
	real_bytes_vars: BTreeSet<VarId>,
	/// Immutable local identifiers (excluding `LetMut`, `tuple_of_refs`, `real_bytes_vars`) safe to alias directly.
	immut_idents: BTreeSet<String>,
	/// Override size context passed to `sized_from` in `Mode::Size` (used when computing lengths inside `Mode::Encode`).
	size_ctx: Option<rust::Tokens>,
	/// Stack of active `output` / `input` variable names.
	io_ident: String,
	/// Counter for fresh temporaries.
	tmp: usize,
	/// Flow-sensitive integer range environment for fixed-width int selection and guard elision.
	range_env: RangeEnv,
}

impl<'c, 'a> RustEmitter<'c, 'a> {
	fn new(ctx: &'c RustCodecCx<'c, 'a>, mode: Mode, root: &Block) -> Self {
		let io_ident = match mode {
			Mode::Encode => "output".to_owned(),
			Mode::Decode => "input".to_owned(),
			Mode::Size => "__size".to_owned(),
		};
		let multi_use_vars = collect_multi_use_vars(root);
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
			multi_use_vars,
			tuple_of_refs: BTreeSet::new(),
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
		self.range_env
			.expr_range(expr, self.ctx.core.types, self.ctx.core.elab.reg)
	}

	fn op_range(&self, op: &Op) -> IntRange {
		self.range_env
			.op_range(op, self.ctx.core.types, self.ctx.core.elab.reg)
	}

	fn val_rust_int(v: &Val) -> Option<RustInt> {
		match v.ty {
			IrType::Int(r) => Some(RustInt::from_range(r)),
			_ => None,
		}
	}

	fn emit_int_lit(n: i128, target: RustInt, unsuffixed: bool) -> rust::Tokens {
		if unsuffixed {
			quote!($(n.to_string()))
		} else {
			quote!($(format!("{n}{}", target.name())))
		}
	}

	fn cast_val_to_int(&self, v: Val, target: RustInt) -> Result<rust::Tokens> {
		let cur = Self::val_rust_int(&v);
		let owned = self.as_owned(v)?;
		if cur == Some(target) {
			Ok(owned)
		} else {
			let tname = target.name();
			Ok(quote!($(rust_atom(owned)) as $tname))
		}
	}

	fn emit_int_as(
		&mut self,
		expr: &IrExpr,
		target: RustInt,
		unsuffixed_const: bool,
	) -> Result<rust::Tokens> {
		if let Some(n) = const_int_of(expr)
			&& target.range().contains(n)
		{
			return Ok(Self::emit_int_lit(n, target, unsuffixed_const));
		}
		let v = self.emit_expr(expr)?;
		self.cast_val_to_int(v, target)
	}

	fn emit_usize_len(&mut self, expr: &IrExpr, fallible: bool) -> Result<rust::Tokens> {
		if let Some(n) = const_int_of(expr)
			&& n >= 0
			&& n <= u32::MAX as i128
		{
			return Ok(quote!($(n.to_string())usize));
		}
		let r = self.expr_range(expr);
		let v = self.emit_expr(expr)?;
		let owned = self.as_owned(v)?;
		if r.min >= 0 && r.max <= u32::MAX as i128 {
			Ok(quote!($(rust_atom(owned)) as usize))
		} else if fallible {
			let err = rust::import("crate::pds", "Error");
			let kind = rust::import("crate::pds", "InvalidLength");
			Ok(quote!(usize::try_from($owned).map_err(|_| $err::from($kind {}))?))
		} else {
			Ok(quote!($(rust_atom(owned)) as usize))
		}
	}

	fn emit_float_as(&mut self, expr: &IrExpr, target: FloatTy) -> Result<rust::Tokens> {
		if let IrExpr::Const(IrConst::Float(f)) = expr {
			let suffix = match target {
				FloatTy::F32 => "f32",
				FloatTy::F64 => "f64",
			};
			return Ok(quote!($(format!("{f:?}{suffix}"))));
		}
		let v = self.emit_expr(expr)?;
		let cur = match v.ty {
			IrType::Float(ft) => Some(ft),
			_ => None,
		};
		let owned = self.as_owned(v)?;
		if cur == Some(target) {
			Ok(owned)
		} else {
			let fty = match target {
				FloatTy::F32 => "f32",
				FloatTy::F64 => "f64",
			};
			Ok(quote!($(rust_atom(owned)) as $fty))
		}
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

	fn is_copy_ir(&self, ty: &IrType) -> bool {
		match ty {
			IrType::Int(_) | IrType::Float(_) | IrType::Bool | IrType::Unit => true,
			IrType::Bytes | IrType::Bits => self.mode == Mode::Size,
			IrType::String | IrType::List(_) => false,
			IrType::Option(inner) => self.is_copy_ir(inner),
			IrType::Tuple(ts) => ts.iter().all(|t| self.is_copy_ir(t)),
			IrType::Pds(id) => {
				if !id.is_valid() {
					return true;
				}
				if self.ctx.core.types[*id].nominal {
					return false;
				}
				let sir = self.struct_ir(*id);
				if sir.is_unit() || sir.is_never() {
					return true;
				}
				if let Some(inner) = sir.ty.as_transparent() {
					return self.is_copy_ir(&IrType::Pds(inner));
				}
				sir.ty
					.as_scalar()
					.is_some_and(|s| s.is_number() || s == Scalar::Bool)
			}
		}
	}

	fn rust_ty(&self, ty: &IrType) -> rust::Tokens {
		match ty {
			IrType::Int(r) => quote!($(RustInt::from_range(*r).name())),
			IrType::Float(FloatTy::F32) => quote!(f32),
			IrType::Float(FloatTy::F64) => quote!(f64),
			IrType::Bool => quote!(bool),
			IrType::Bytes => {
				if self.mode == Mode::Size {
					quote!(usize)
				} else {
					quote!(Vec<u8>)
				}
			}
			IrType::Bits => {
				if self.mode == Mode::Size {
					quote!(usize)
				} else {
					quote!((Vec<u8>, usize))
				}
			}
			IrType::String => quote!(String),
			IrType::List(inner) => quote!(Vec<$(self.rust_ty(inner))>),
			IrType::Option(inner) => quote!(Option<$(self.rust_ty(inner))>),
			IrType::Tuple(ts) => match ts.as_slice() {
				[] => quote!(()),
				[t] => quote!(($(self.rust_ty(t)),)),
				_ => quote!(($(for t in ts join(, ) => $(self.rust_ty(t))))),
			},
			IrType::Unit => quote!(()),
			IrType::Pds(id) => {
				if !id.is_valid() {
					quote!(())
				} else {
					self.ctx.core.names.ty(*id)
				}
			}
		}
	}

	fn as_ref(&self, v: Val) -> rust::Tokens {
		if v.is_ref {
			v.tokens
		} else {
			quote!(&$(rust_atom(v.tokens)))
		}
	}

	fn as_owned(&self, v: Val) -> Result<rust::Tokens> {
		if !v.is_ref {
			return Ok(v.tokens);
		}
		if self.is_copy_ir(&v.ty) {
			let t = rust_atom(v.tokens);
			Ok(quote!(*$t))
		} else {
			let t = rust_recv(v.tokens);
			Ok(quote!($t.clone()))
		}
	}

	/// Receiver tokens for a method call (`.len()`, `.iter()`, etc.) without superfluous `&` or parens.
	fn emit_recv(&mut self, expr: &IrExpr) -> Result<(rust::Tokens, IrType)> {
		if let IrExpr::Var(v) = expr
			&& let Some(info) = self.vars.get(v)
		{
			return Ok((quote!($(info.ident.as_str())), info.ty.clone()));
		}
		let v = self.emit_expr(expr)?;
		let ty = v.ty.clone();
		Ok((rust_recv(v.tokens), ty))
	}

	fn is_map_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(id) if self.struct_ir(*id).ty.as_map().is_some())
	}

	fn pds_error(&self, name: &str) -> rust::Tokens {
		let err = rust::import("crate::pds", "Error");
		let kind = rust::import("crate::pds", name);
		quote!($err::from($kind {}).into())
	}

	fn emit_error(&mut self, err: &CodecError) -> Result<rust::Tokens> {
		Ok(match err {
			CodecError::Runtime { name, fields, .. } => {
				let err_ty = rust::import("crate::pds", "Error");
				let kind = rust::import("crate::pds", *name);
				if fields.is_empty() {
					quote!($err_ty::from($kind {}).into())
				} else {
					let mut field_toks = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						let owned = self.as_owned(v)?;
						let cast = if *fname == "remaining" {
							quote!($(rust_atom(owned)) as u64)
						} else if *fname == "value" {
							quote!($(rust_atom(owned)) as i64)
						} else {
							owned
						};
						field_toks.push(quote!($(*fname): $cast));
					}
					quote!($err_ty::from($kind { $(for f in field_toks join(, ) => $f) }).into())
				}
			}
			CodecError::Thrown { ty, value, .. } => {
				if let Some(val_expr) = value {
					let v = self.emit_expr(val_expr)?;
					let owned = self.as_owned(v)?;
					quote!($(rust_atom(owned)).into())
				} else {
					let err_ty = self.ctx.core.names.ty(*ty);
					quote!($err_ty {}.into())
				}
			}
			CodecError::VirtualFieldMismatch { .. } => self.pds_error("VirtualFieldMismatch"),
			CodecError::Message(msg) => {
				// Fallback when a CodecLowering used an untyped message error
				let _ = msg;
				self.pds_error("InvalidLength")
			}
		})
	}
	fn try_emit_simple_size(&mut self, blk: &Block) -> Result<Option<rust::Tokens>> {
		use crate::codec::Stmt;
		match blk.stmts.as_slice() {
			[] => Ok(Some(quote!(0))),
			[Stmt::Do(Op::WriteZeroBits(count))] | [Stmt::Do(Op::WriteBits { count, .. })] => {
				Ok(Some(self.emit_usize_len(count, false)?))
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
				let v = self.coerce_rust_val(v, call_ty)?;
				let v_ref = self.as_ref(v);
				let sz = if *codec == self.ctx.codec() {
					self.ctx.core.names.sized(call_ty, v_ref)
				} else {
					let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
					quote!($f($v_ref))
				};
				Ok(Some(sz))
			}
			_ => Ok(None),
		}
	}
}

fn tokens_mention_ident(tokens: &rust::Tokens, ident: &str) -> bool {
	let s = tokens.to_string().unwrap_or_default();
	s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
		.any(|w| w == ident)
}

fn rust_atom(t: rust::Tokens) -> rust::Tokens {
	let s = t.to_string().unwrap_or_default();
	if is_atomic_expr(&s, true) {
		t
	} else {
		quote!(($t))
	}
}

/// Strip a leading `&` from simple local place expressions (`&__v0`, `&__v0.1`, `&_0.root`)
/// when used as a method/field receiver so `(&__v0.1).len()` becomes `__v0.1.len()`.
fn rust_recv(t: rust::Tokens) -> rust::Tokens {
	let s = t.to_string().unwrap_or_default();
	let trimmed = s.trim();
	if let Some(rest) = trimmed.strip_prefix('&')
		&& !rest.is_empty()
		&& !rest.starts_with(|c: char| c.is_ascii_uppercase())
		&& rest
			.bytes()
			.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
		&& !rest.contains("..")
	{
		return quote!($rest);
	}
	if is_atomic_expr(trimmed, true) {
		t
	} else {
		quote!(($t))
	}
}

fn rust_bin(t: rust::Tokens) -> rust::Tokens {
	let s = t.to_string().unwrap_or_default();
	if is_bin_operand(&s, true) {
		t
	} else {
		quote!(($t))
	}
}

fn rust_block(body: rust::Tokens) -> rust::Tokens {
	crate::generator::layout::block(vec![body])
}

fn rust_bit_pattern_literal(pat: &BitPattern) -> rust::Tokens {
	let text: String = pat
		.bits
		.iter()
		.map(|b| if b { '1' } else { '0' })
		.collect();
	quote!($(rust::import("crate::pds::bits", "bits"))!($(quoted(text))))
}

fn rust_scalar_ty(s: Scalar) -> Result<&'static str> {
	Ok(match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		other => bail!("non-numeric scalar {other:?}"),
	})
}

fn cmp_sym(op: CmpOp) -> &'static str {
	match op {
		CmpOp::Eq => "==",
		CmpOp::Ne => "!=",
		CmpOp::Lt => "<",
		CmpOp::Le => "<=",
		CmpOp::Gt => ">",
		CmpOp::Ge => ">=",
	}
}
