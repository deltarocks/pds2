use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::{BinOp, Ident};
use crate::codec::{
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, ConstructKind, Endian, FloatTy, IntBinOp,
	IntRange, IrConst, IrExpr, IrPattern, IrType, IrVisitor, Op, RangeEnv, Stmt, VarId, walk_expr,
	walk_op, walk_stmt,
};
use crate::codec::opt::is_pure_expr;
use crate::generator::common::{
	block_diverges, block_is_fail, can_negate_cleanly, collect_byte_inspected_vars,
	collect_pattern_vars, expr_uses_param, is_atomic_expr, is_bin_operand, is_logic_operand,
	match_len_encode_stmt, negate_cmp, repeat_decode_min_size, resolve_alias, resolve_data_shape,
	scalar_of, var_used_in_size_stmts, var_used_in_stmts_or_expr,
};
use crate::hir::TypeId;
use crate::mir::TypeKind;
use crate::specializer::{
	CodecCx, DataShape, Direction, EncodeCheck, EnumVariantShape, Scalar, SparseFieldKind, Wire,
};
use crate::specializer::RustCodecCx;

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
		matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128)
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
	let shape = resolve_data_shape(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let is_never = matches!(shape, DataShape::Never);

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
		let body = em.emit_block_stmts(&ir.encode)?;
		quote! {
			let mut __size: usize = 0;
			$body
			__size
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
			.map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
			.collect();
		if clean.is_empty() {
			format!("__v{}", var.0)
		} else {
			format!("__v{}_{clean}", var.0)
		}
	}

	fn shape(&self, id: TypeId) -> DataShape {
		resolve_data_shape(self.ctx.core.types, self.ctx.core.elab.reg, id)
	}

	fn unwrap_transparent(&self, mut id: TypeId) -> TypeId {
		for _ in 0..16 {
			let r = resolve_alias(self.ctx.core.types, id);
			if let DataShape::Transparent(inner) = self.shape(r) {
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
				match self.shape(*id) {
					DataShape::Unit | DataShape::Never => true,
					DataShape::Scalar(s) => s.is_number() || s == Scalar::Bool,
					DataShape::Transparent(inner) => self.is_copy_ir(&IrType::Pds(inner)),
					_ => false,
				}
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
		matches!(ty, IrType::Pds(id) if matches!(self.shape(*id), DataShape::Map { .. }))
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

	fn emit_block_stmts(&mut self, blk: &Block) -> Result<rust::Tokens> {
		let mut out = Vec::new();
		let mut i = 0;
		while i < blk.stmts.len() {
			// Optimize length-delimited `CaptureEncode(Bytes)` in `Mode::Encode` to compute size
			// via `size_of` (using `output.sink_mut()`) and write directly into `output` without
			// allocating a temporary `Output::new()`.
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
						quote!($io.sink_mut())
					};
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Size);
					let prev_ctx = self.size_ctx.replace(sink);
					let sz_body = self.emit_block_stmts(body)?;
					self.size_ctx = prev_ctx;
					self.mode = prev_mode;
					self.io_ident = prev_io;
					let len_rty = self.ctx.core.names.ty(resolve_alias(self.ctx.core.types, len_ty));
					let len_val = self.wrap_nominal(len_ty, quote!($(&sz_ident) as $len_rty));
					let len_ser = if len_codec == self.ctx.codec() {
						self.ctx.core.names.serialize(len_ty)
					} else {
						self.ctx.core.names.codec_fn(len_ty, "serialize", Some(len_codec))
					};
					let io = &self.io_ident;
					let sz_ident_ref = &sz_ident;
					out.push(quote! {
						let mut $sz_ident_ref: usize = 0;
						$sz_body
						$len_ser(&($len_val), $io)?;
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
			if let Stmt::Let { ty, op, .. } = &blk.stmts[i] {
				if self.is_never_type(ty) {
					let val = self.emit_op(op, Some(ty))?;
					let owned = self.as_owned(val)?;
					out.push(quote!(match $owned {}));
					break;
				}
				if self.op_diverges(op) {
					let tok = self.emit_stmt(&Stmt::Do(op.clone()))?;
					if !tok.is_empty() {
						out.push(tok);
					}
					break;
				}
			}
			let tok = self.emit_stmt(&blk.stmts[i])?;
			if !tok.is_empty() {
				out.push(tok);
			}
			i += 1;
		}
		Ok(quote!($(for s in out join($['\r']) => $s)))
	}

	fn is_never_type(&self, ty: &IrType) -> bool {
		matches!(ty, IrType::Pds(pid) if pid.is_valid() && matches!(self.shape(resolve_alias(self.ctx.core.types, *pid)), DataShape::Never))
	}

	fn op_diverges(&self, op: &Op) -> bool {
		match op {
			Op::Fail(_) => true,
			Op::If {
				then_blk, else_blk, ..
			} => self.block_diverges(then_blk) && self.block_diverges(else_blk),
			Op::Match { arms, .. } => {
				!arms.is_empty() && arms.iter().all(|(_, b)| self.block_diverges(b))
			}
			_ => false,
		}
	}

	fn block_diverges(&self, blk: &Block) -> bool {
		blk.stmts.iter().any(|s| match s {
			Stmt::Break(_) | Stmt::Continue => true,
			Stmt::Do(op) => self.op_diverges(op),
			Stmt::Let { ty, op, .. } => self.is_never_type(ty) || self.op_diverges(op),
			_ => false,
		})
	}

	fn emit_block_parts(&mut self, blk: &Block) -> Result<(rust::Tokens, Val)> {
		let stmts = self.emit_block_stmts(blk)?;
		let ret = self.emit_expr(&blk.ret)?;
		Ok((stmts, ret))
	}

	fn emit_block_expr(&mut self, blk: &Block) -> Result<Val> {
		if self.block_diverges(blk) {
			let stmts = self.emit_block_stmts(blk)?;
			return Ok(Val {
				tokens: rust_block(stmts),
				ty: IrType::Unit,
				is_ref: false,
			});
		}
		let (stmts, ret) = self.emit_block_parts(blk)?;
		if stmts.is_empty() {
			return Ok(ret);
		}
		let ty = ret.ty.clone();
		let is_ref = ret.is_ref;
		let ret_tok = ret.tokens;
		Ok(Val {
			tokens: rust_block(quote! {
				$stmts
				$ret_tok
			}),
			ty,
			is_ref,
		})
	}

	fn emit_stmt(&mut self, stmt: &Stmt) -> Result<rust::Tokens> {
		match stmt {
			Stmt::Let { var, name, ty, op } => {
				// In Encode/Size mode (no `args`), if `op` is a pure eval referencing params,
				// mark `var` as param-derived and skip emitting it.
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& let Op::Eval(e) = op
					&& expr_uses_param(e, &self.param_vars)
				{
					self.param_vars.insert(*var);
					return Ok(quote!());
				}
				let ident = Self::var_ident(*var, name);
				// In `Mode::Size`, if this `CaptureEncode(Bytes)` variable's byte contents are
				// inspected (e.g. protobuf implicit scalar zero-checks including `-0.0`), capture
				// real bytes into a local `Output::new()` so the check is exact.
				if self.mode == Mode::Size
					&& self.byte_inspected_vars.contains(var)
					&& let Op::CaptureEncode {
						wire: Wire::Bytes,
						body,
					} = op
				{
					let cap_buf = self.fresh("cap_buf");
					let cap_ident = self.fresh("cap");
					let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
					let prev_mode = std::mem::replace(&mut self.mode, Mode::Encode);
					let prev_target =
						std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.mode = prev_mode;
					self.target = prev_target;
					let presult = self.ctx.core.names.result();
					let cap_buf = &cap_buf;
					let cap_ident = &cap_ident;
					let val_tok = rust_block(quote! {
						let mut $cap_buf = crate::pds::Output::new();
						let _ = (|| -> $presult<()> {
							let $cap_ident = &mut $cap_buf;
							$body_tok
							Ok(())
						})();
						$cap_buf.into_inner()
					});
					self.real_bytes_vars.insert(*var);
					self.vars.insert(
						*var,
						VarInfo {
							ident: ident.clone(),
							ty: IrType::Bytes,
							is_ref: false,
						},
					);
					return Ok(quote!(let $ident = $val_tok;));
				}
				let val = self.emit_op(op, Some(ty))?;
				// Preserve `is_ref` for borrowed views (e.g. `AsList(SelfVal)` / `AsBytes(SelfVal)` / `RecordField`),
				// so we avoid cloning entire collections or structs during `serialize` / `size_of`.
				// For `Int` / `Float` / `Tuple`, keep `val.ty` so `VarInfo` reflects the actual emitted Rust type.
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
				let is_ref = val.is_ref;
				let val_tok = val.tokens;
				if matches!(op, Op::Eval(_)) && (is_ref || self.is_copy_ir(&actual_ty)) {
					let val_str = val_tok.to_string().unwrap_or_default();
					let trimmed = val_str.trim();
					if self.immut_idents.contains(trimmed) {
						self.vars.insert(
							*var,
							VarInfo {
								ident: trimmed.to_owned(),
								ty: actual_ty,
								is_ref,
							},
						);
						return Ok(quote!());
					}
				}
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref,
					},
				);
				Ok(quote!(let $ident = $val_tok;))
			}
			Stmt::LetMut {
				var,
				name,
				ty,
				init,
			} => {
				let ident = Self::var_ident(*var, name);
				let (owned, stored_ty) = match ty {
					IrType::Int(r) => {
						let target = RustInt::from_range(*r);
						let init_tok = self.emit_int_as(init, target, true)?;
						(init_tok, IrType::Int(target.range()))
					}
					IrType::Float(ft) => {
						let init_tok = self.emit_float_as(init, *ft)?;
						(init_tok, IrType::Float(*ft))
					}
					_ => {
						let val = self.emit_expr(init)?;
						(self.as_owned(val)?, ty.clone())
					}
				};
				let rty = self.rust_ty(&stored_ty);
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: stored_ty,
						is_ref: false,
					},
				);
				Ok(quote!(let mut $ident: $rty = $owned;))
			}
			Stmt::Assign { var, val } => {
				let info = self
					.vars
					.get(var)
					.cloned()
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				// Optimize `x = ListPush { list: Var(x), item }` to `x.push(item);`
				if let IrExpr::ListPush { list, item } = val
					&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
				{
					let item_v = self.emit_expr(item)?;
					let item_owned = self.as_owned(item_v)?;
					return Ok(quote!($(info.ident).push($item_owned);));
				}
				let owned = match info.ty {
					IrType::Int(r) => self.emit_int_as(val, RustInt::from_range(r), true)?,
					IrType::Float(ft) => self.emit_float_as(val, ft)?,
					_ => {
						let v = self.emit_expr(val)?;
						self.as_owned(v)?
					}
				};
				Ok(quote!($(info.ident) = $owned;))
			}
			Stmt::Do(op) => {
				let tok = self.emit_op_stmt(op)?;
				Ok(tok)
			}
			Stmt::Break(expr) => {
				let v = self.emit_expr(expr)?;
				if matches!(v.ty, IrType::Unit) {
					Ok(quote!(break;))
				} else {
					let owned = self.as_owned(v)?;
					Ok(quote!(break $owned;))
				}
			}
			Stmt::Continue => Ok(quote!(continue;)),
		}
	}

	fn emit_op_stmt(&mut self, op: &Op) -> Result<rust::Tokens> {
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
					if $neg_cond {
						return Err($e);
					}
				};
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				Ok(guard_stmt)
			}
			Op::Fail(err) => {
				if self.mode == Mode::Size {
					return Ok(quote!(unreachable!();));
				}
				let e = self.emit_error(err)?;
				Ok(quote!(return Err($e);))
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(self.mode, Mode::Encode | Mode::Size)
					&& expr_uses_param(cond, &self.param_vars)
				{
					// Param-dependent validation branch in Encode/Size mode:
					// if one side is Fail, emit the other; if both fail, skip.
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
				let cb = self.as_owned(c)?;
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
						if $cb {
							$tb
						}
					})
				} else {
					Ok(quote! {
						if $cb {
							$tb
						} else {
							$eb
						}
					})
				}
			}
			Op::Match { scrutinee, arms } => {
				// In Encode/Size mode, if scrutinee references a Param (e.g. Union::external tag pattern match),
				// enter the single non-failing arm directly with its pattern vars marked param-derived.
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
				self.emit_match_stmt(scrutinee, arms)
			}
			Op::ForEach {
				list,
				item,
				item_name,
				item_ty,
				index,
				body,
			} => {
				let (list_recv, lv_ty) = self.emit_recv(list)?;
				let is_map = self.is_map_type(&lv_ty);
				let idx_ident = Self::var_ident(*index, "idx");
				let item_ident = Self::var_ident(*item, item_name);
				let len_r = self.expr_range(&IrExpr::Len(Box::new(list.clone())));
				let idx_r = IntRange::new(0, len_r.max.saturating_sub(1).max(0));
				let idx_ri = RustInt::from_range(idx_r);
				let idx_rty = idx_ri.name();
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				if let IrType::Pds(id) = item_ty {
					self.range_env.set_pds_var(*item, *id);
				}
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(idx_ri.range()),
							is_ref: false,
						},
					);
				}
				let (loop_pat, item_binding) = if is_map {
					self.vars.insert(
						*item,
						VarInfo {
							ident: item_ident.clone(),
							ty: item_ty.clone(),
							is_ref: false,
						},
					);
					self.tuple_of_refs.insert(*item);
					(quote!((__k, __v)), quote!(let $item_ident = (__k, __v);))
				} else {
					self.immut_idents.insert(item_ident.clone());
					self.vars.insert(
						*item,
						VarInfo {
							ident: item_ident.clone(),
							ty: item_ty.clone(),
							is_ref: true,
						},
					);
					(quote!($item_ident), quote!())
				};
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					Ok(quote! {
						for (__idx_raw, $loop_pat) in $list_recv.iter().enumerate() {
							let $idx_ident: $idx_rty = __idx_raw as $idx_rty;
							$item_binding
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						for $loop_pat in $list_recv.iter() {
							$item_binding
							$body_tok
						}
					})
				}
			}
			Op::Repeat { count, index, body } => {
				let count_r = self.expr_range(count);
				let lim_val = self.emit_usize_len(count, self.mode != Mode::Size)?;
				let idx_used = var_used_in_stmts_or_expr(*index, &body.stmts, &body.ret);
				let needs_expect = self.mode == Mode::Decode
					&& self.target == WireTarget::Outer(Wire::Bytes)
					&& repeat_decode_min_size(self.ctx.core.elab, self.ctx.codec(), body) > 0;
				let lim_str = lim_val.to_string().unwrap_or_default();
				let inline_lim = !needs_expect && is_atomic_expr(&lim_str, true);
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
						quote!($io.expect($(&lim).saturating_mul($(per.to_string())))?;)
					} else {
						quote!()
					};
					lim_binding = quote!(let $(&lim): usize = $lim_val;);
					lim_ref = quote!($lim);
				}
				let idx_ident = Self::var_ident(*index, "i");
				let idx_r = IntRange::new(0, count_r.max.saturating_sub(1).max(0));
				let idx_ri = RustInt::from_range(idx_r);
				let idx_rty = idx_ri.name();
				let prev_vars = self.vars.clone();
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				self.range_env.set_var(*index, idx_r);
				if idx_used {
					self.immut_idents.insert(idx_ident.clone());
					self.vars.insert(
						*index,
						VarInfo {
							ident: idx_ident.clone(),
							ty: IrType::Int(idx_ri.range()),
							is_ref: false,
						},
					);
				}
				let body_tok = self.emit_block_stmts(body)?;
				self.vars = prev_vars;
				self.range_env = saved_env;
				if idx_used {
					Ok(quote! {
						$lim_binding
						$expect
						for __i_raw in 0usize..$lim_ref {
							let $idx_ident: $idx_rty = __i_raw as $idx_rty;
							$body_tok
						}
					})
				} else {
					Ok(quote! {
						$lim_binding
						$expect
						for _ in 0usize..$lim_ref {
							$body_tok
						}
					})
				}
			}
			Op::While { cond, body } => {
				self.range_env.widen_muts();
				let saved_env = self.range_env.clone();
				let c = self.emit_expr(cond)?;
				let cb = self.as_owned(c)?;
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let body_tok = self.emit_block_stmts(body)?;
				self.range_env = saved_env;
				Ok(quote! {
					while $cb {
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
					loop {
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
				if self.mode == Mode::Size && is_real {
					let (recv, _) = self.emit_recv(e)?;
					return Ok(quote!($(&self.io_ident) += $recv.len();));
				}
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let len = self.bytes_len_in_size(v)?;
					return Ok(quote!($(&self.io_ident) += $len;));
				}
				let r = self.as_ref(v);
				Ok(quote!($(&self.io_ident).write($r);))
			}
			Op::WriteFixed { scalar, endian, val } => {
				let size = scalar_byte_width(*scalar)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(size.to_string());));
				}
				let cast_val = match scalar {
					Scalar::F32 => self.emit_float_as(val, FloatTy::F32)?,
					Scalar::F64 => self.emit_float_as(val, FloatTy::F64)?,
					Scalar::Bool => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						quote!($owned as u8)
					}
					s => {
						let ri = RustInt::from_scalar(*s)
							.ok_or_else(|| anyhow!("non-numeric scalar {s:?}"))?;
						self.emit_int_as(val, ri, false)?
					}
				};
				let method = match endian {
					Endian::Be => "to_be_bytes",
					Endian::Le => "to_le_bytes",
				};
				Ok(quote!($(&self.io_ident).write(&$(rust_atom(cast_val)).$method());))
			}
			Op::WriteBits { val, count } => {
				if self.mode == Mode::Size {
					let c_usize = self.emit_usize_len(count, false)?;
					return Ok(quote!($(&self.io_ident) += $c_usize;));
				}
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let v_u64 = self.emit_int_as(val, RustInt::U64, false)?;
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						Ok(quote!($(&self.io_ident).write($v_u64, $c_u32);))
					}
					WireTarget::InlineBits => {
						let buf = &format!("{}_buf", self.io_ident);
						let len = &format!("{}_len", self.io_ident);
						Ok(quote! {
							{
								let __v: u64 = $v_u64;
								let mut __left: u32 = $c_u32;
								while __left > 0 {
									let __used = ($len % 8) as u32;
									if __used == 0 {
										$buf.push(0);
									}
									let __free = 8 - __used;
									let __take = __free.min(__left);
									let __bits = ((__v >> (__left - __take)) & ((1u64 << __take) - 1)) as u8;
									*$buf.last_mut().unwrap() |= __bits << (__free - __take);
									$len += __take as usize;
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
				let c_usize = self.emit_usize_len(count, self.mode != Mode::Size)?;
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $c_usize;));
				}
				let wz = rust::import("crate::pds::bits::csn1", "write_zeros");
				Ok(quote!($wz($(&self.io_ident), $c_usize);))
			}
			Op::SkipBits(count) => {
				let c_usize = self.emit_usize_len(count, self.mode != Mode::Size)?;
				Ok(quote!($(&self.io_ident).skip($c_usize)?;))
			}
			Op::WriteBitPattern(pat) => {
				if self.mode == Mode::Size {
					return Ok(quote!($(&self.io_ident) += $(pat.len().to_string());));
				}
				let writer = rust::import(
					"crate::pds::bits::csn1",
					if pat.lh { "write_lh" } else { "write_bits" },
				);
				let lit = rust_bit_pattern_literal(pat);
				Ok(quote!($writer($(&self.io_ident), $lit);))
			}
			Op::WriteCsn1Padding { extra_bits } => {
				if self.mode == Mode::Size {
					return match extra_bits {
						None => Ok(quote!($(&self.io_ident) = $(&self.io_ident).next_multiple_of(8);)),
						Some(extra) => {
							let e_usize = self.emit_usize_len(extra, false)?;
							Ok(quote!($(&self.io_ident) += $e_usize;))
						}
					};
				}
				match extra_bits {
					None => {
						let wp = rust::import("crate::pds::bits::csn1", "write_padding");
						Ok(quote!($wp($(&self.io_ident));))
					}
					Some(extra) => {
						let e_usize = self.emit_usize_len(extra, true)?;
						let wpt = rust::import("crate::pds::bits::csn1", "write_padding_to");
						Ok(quote!($wpt($(&self.io_ident), $(&self.io_ident).len() + $e_usize);))
					}
				}
			}
			_ => {
				let v = self.emit_op(op, None)?;
				let t = v.tokens;
				Ok(quote!(let _ = $t;))
			}
		}
	}

	fn emit_call_encode(
		&mut self,
		ty: TypeId,
		codec: &'static str,
		val: &IrExpr,
		args: &[(Ident, IrExpr)],
	) -> Result<rust::Tokens> {
		// Unwrap Coerce if it points to a nominal alias so we call the nominal wrapper's codec directly.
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
		// If `v` is a nominal alias type whose target is `call_ty`, unwrap `.0` as needed.
		let v = self.coerce_rust_val(v, call_ty)?;
		let v_ref = self.as_ref(v);

		if self.mode == Mode::Size {
			let sz = if codec == self.ctx.codec() {
				match &self.size_ctx {
					Some(ctx_tok) => self
						.ctx
						.core
						.names
						.sized_from(call_ty, v_ref, ctx_tok.clone()),
					None => self.ctx.core.names.sized(call_ty, v_ref),
				}
			} else {
				let f = self.ctx.core.names.codec_fn(call_ty, "size_of", Some(codec));
				quote!($f($v_ref))
			};
			return Ok(quote!($(&self.io_ident) += $sz;));
		}

		// Emit caller-side encode check (`check_count` / `debug_assert_tag`) when args are available
		// and don't depend on unavailable `Param`s.
		let mut prefix = Vec::new();
		let target_shape = self.shape(call_ty);
		let encode_check = match &target_shape {
			DataShape::List { check, .. }
			| DataShape::Bytes { check }
			| DataShape::Enum { check, .. } => check.clone(),
			_ => None,
		};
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
				let av = if expected_ty.is_valid() {
					self.coerce_rust_val(av, expected_ty)?
				} else {
					let owned = self.emit_usize_len(arg_expr, true)?;
					Val {
						tokens: owned,
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					}
				};
				let av_ref = self.as_ref(av);
				match check {
					EncodeCheck::CheckCount { .. } => {
						let f = self.ctx.core.names.item(call_ty, "check_count");
						prefix.push(quote!($f($(&v_ref), $av_ref)?;));
					}
					EncodeCheck::AssertTag { .. } => {
						let f = self.ctx.core.names.item(call_ty, "debug_assert_tag");
						prefix.push(quote!($f($(&v_ref), $av_ref);));
					}
				}
			}
		}

		let ser_fn = if codec == self.ctx.codec() {
			self.ctx.core.names.serialize(call_ty)
		} else {
			let name = if self.ctx.core.names.guarded(call_ty) {
				"serialize_guarded"
			} else {
				"serialize"
			};
			self.ctx.core.names.codec_fn(call_ty, name, Some(codec))
		};
		let io = &self.io_ident;
		Ok(quote! {
			$(for p in prefix join($['\r']) => $p)
			$ser_fn($v_ref, $io)?;
		})
	}

	fn emit_op(&mut self, op: &Op, expected_ty: Option<&IrType>) -> Result<Val> {
		match op {
			Op::Eval(e) => self.emit_expr(e),
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				if matches!(cond, IrExpr::Const(IrConst::Bool(true))) {
					return self.emit_block_expr(then_blk);
				}
				let c = self.emit_expr(cond)?;
				let cb = self.as_owned(c)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let tb = self.emit_block_expr(then_blk)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let eb = self.emit_block_expr(else_blk)?;
				self.range_env = saved_env;
				let (ty, t_owned, e_owned) = match (Self::val_rust_int(&tb), Self::val_rust_int(&eb))
				{
					(Some(ti), Some(ei)) => {
						let target = RustInt::common(ti, ei);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(tb, target)?,
							self.cast_val_to_int(eb, target)?,
						)
					}
					_ => {
						let ty = if block_diverges(then_blk) {
							eb.ty.clone()
						} else if block_diverges(else_blk) {
							tb.ty.clone()
						} else {
							expected_ty.cloned().unwrap_or_else(|| tb.ty.clone())
						};
						(ty, self.as_owned(tb)?, self.as_owned(eb)?)
					}
				};
				Ok(Val {
					tokens: quote! {
						if $cb {
							$t_owned
						} else {
							$e_owned
						}
					},
					ty,
					is_ref: false,
				})
			}
			Op::Match { scrutinee, arms } => self.emit_match_expr(scrutinee, arms, expected_ty),
			Op::WithContext { body, .. } => self.emit_block_expr(body),
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => {
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = if block_diverges(body) {
					expected_ty.cloned().unwrap_or(IrType::Unit)
				} else {
					ret.ty.clone()
				};
				let ret_owned = self.as_owned(ret)?;
				let presult = self.ctx.core.names.result();
				let mapped = self.emit_error(new_err)?;
				let check = if *match_runtime == "NotEnoughData" {
					let ce = rust::import("crate::pds", "CodecError");
					quote!($ce::is_not_enough_data(&__e))
				} else {
					quote!(matches!(&__e, __e if format!("{__e:?}").contains($(quoted(*match_runtime)))))
				};
				Ok(Val {
					tokens: quote! {
						(|| -> $presult<$(self.rust_ty(&ret_ty))> {
							$stmts
							Ok($ret_owned)
						})().map_err(|__e| if $check { $mapped } else { __e })?
					},
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::CallDecode {
				ty,
				nominal,
				codec,
				args,
			} => {
				let call_ty = nominal.unwrap_or(*ty);
				if self.ctx.core.types.is_void(call_ty) {
					return Ok(Val {
						tokens: quote!(()),
						ty: IrType::Pds(call_ty),
						is_ref: false,
					});
				}
				let de_fn = if *codec == self.ctx.codec() {
					self.ctx.core.names.deserialize(call_ty)
				} else {
					let name = if self.ctx.core.names.guarded(call_ty) {
						"deserialize_guarded"
					} else {
						"deserialize"
					};
					self.ctx.core.names.codec_fn(call_ty, name, Some(codec))
				};
				let io = self.io_ident.clone();
				let def_params = &self.ctx.core.types[call_ty].params;
				let call = if def_params.is_empty() {
					quote!($de_fn($io)?)
				} else {
					let args_ty = self.ctx.core.names.item(call_ty, "Args");
					let mut fields = Vec::with_capacity(def_params.len());
					for (pname, pty) in def_params {
						let (_, arg_expr) = args
							.iter()
							.find(|(n, _)| n == pname)
							.ok_or_else(|| anyhow!("missing arg {pname:?} for decode call"))?;
						let av = self.emit_expr(arg_expr)?;
						let av = if pty.is_valid() {
							self.coerce_rust_val(av, *pty)?
						} else {
							let owned = self.emit_usize_len(arg_expr, true)?;
							Val {
								tokens: owned,
								ty: IrType::Int(IntRange::U63),
								is_ref: false,
							}
						};
						let av_ref = self.as_ref(av);
						let fname = self.ctx.core.names.arg(call_ty, pname.as_str());
						fields.push(quote!($fname: $av_ref));
					}
					quote!($de_fn($io, $args_ty { $(for f in fields join(, ) => $f) })?)
				};
				Ok(Val {
					tokens: call,
					ty: IrType::Pds(call_ty),
					is_ref: false,
				})
			}
			Op::Remaining => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.remaining() as u64),
					ty: IrType::Int(IntRange::U63),
					is_ref: false,
				})
			}
			Op::SubInput { len, body } => {
				let l_usize = self.emit_usize_len(len, true)?;
				let sub_buf = self.fresh("sub_buf");
				let sub_ident = self.fresh("sub");
				let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
				let (stmts, ret) = self.emit_block_parts(body)?;
				self.io_ident = prev_io;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				let outer = &self.io_ident;
				let sub_buf = &sub_buf;
				let sub_ident = &sub_ident;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut $sub_buf = $outer.take($l_usize)?;
						let $sub_ident = &mut $sub_buf;
						$stmts
						$ret_owned
					}),
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::CaptureEncode { wire, body } => {
				let ty = match wire {
					Wire::Bytes => IrType::Bytes,
					Wire::Bits => IrType::Bits,
				};
				if self.mode == Mode::Size {
					let sz_ident = self.fresh("cap_sz");
					let prev_io = std::mem::replace(&mut self.io_ident, sz_ident.clone());
					let prev_target = std::mem::replace(&mut self.target, WireTarget::Outer(*wire));
					let body_tok = self.emit_block_stmts(body)?;
					self.io_ident = prev_io;
					self.target = prev_target;
					let sz_ident = &sz_ident;
					return Ok(Val {
						tokens: rust_block(quote! {
							let mut $sz_ident: usize = 0;
							$body_tok
							$sz_ident
						}),
						ty,
						is_ref: false,
					});
				}
				match wire {
					Wire::Bytes => {
						if self.ctx.wire == Wire::Bytes {
							self.ctx.requirements.own_io(
								Direction::Output,
								self.ctx.core.types,
								self.ctx.core.id,
							)?;
						}
						let cap_buf = self.fresh("cap_buf");
						let cap_ident = self.fresh("cap");
						let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let body_tok = self.emit_block_stmts(body)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let cap_buf = &cap_buf;
						let cap_ident = &cap_ident;
						Ok(Val {
							tokens: rust_block(quote! {
								let mut $cap_buf = crate::pds::Output::new();
								let $cap_ident = &mut $cap_buf;
								$body_tok
								$cap_buf.into_inner()
							}),
							ty,
							is_ref: false,
						})
					}
					Wire::Bits => {
						let needs_bits_crate =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits_crate {
							let cap_buf = self.fresh("cap_buf");
							let cap_ident = self.fresh("cap");
							let prev_io = std::mem::replace(&mut self.io_ident, cap_ident.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let cap_buf = &cap_buf;
							let cap_ident = &cap_ident;
							Ok(Val {
								tokens: rust_block(quote! {
									let mut $cap_buf = crate::pds::bits::Output::new();
									let $cap_ident = &mut $cap_buf;
									$body_tok
									let __cap_len = $cap_buf.len();
									($cap_buf.into_inner(), __cap_len)
								}),
								ty,
								is_ref: false,
							})
						} else {
							let cap_ident = self.fresh("bits");
							let buf = &format!("{cap_ident}_buf");
							let len = &format!("{cap_ident}_len");
							let prev_io = std::mem::replace(&mut self.io_ident, cap_ident);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let body_tok = self.emit_block_stmts(body)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							Ok(Val {
								tokens: rust_block(quote! {
									let mut $buf: Vec<u8> = Vec::new();
									let mut $len: usize = 0;
									$body_tok
									($buf, $len)
								}),
								ty,
								is_ref: false,
							})
						}
					}
				}
			}
			Op::DecodeFrom { wire, buf, body } => {
				let bv = self.emit_expr(buf)?;
				let b_owned = self.as_owned(bv)?;
				let outer_wire = self.target.wire();
				let outer_io = &self.io_ident.clone();
				let inner_ret_ty = match expected_ty {
					Some(IrType::Tuple(ts)) if !ts.is_empty() => ts[0].clone(),
					_ => IrType::Unit,
				};
				let ret_ty = IrType::Tuple(vec![inner_ret_ty.clone(), IrType::Int(IntRange::U63)]);
				match wire {
					Wire::Bytes => {
						let sub_buf = self.fresh("dec_in_buf");
						let sub_ident = self.fresh("dec_in");
						let buf_ident = self.fresh("dec_buf");
						let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
						let prev_target =
							std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bytes));
						let (stmts, ret) = self.emit_block_parts(body)?;
						let ret_owned = self.as_owned(ret)?;
						self.io_ident = prev_io;
						self.target = prev_target;
						let presult = self.ctx.core.names.result();
						let sub_buf = &sub_buf;
						let sub_ident = &sub_ident;
						let buf_ident = &buf_ident;
						let err_map = if outer_wire == Wire::Bits {
							let ce = rust::import("crate::pds", "CodecError");
							quote!(.map_err(|__e| if $ce::is_not_enough_data(&__e) { $outer_io.short($sub_buf.needed() * 8).into() } else { __e }))
						} else {
							quote!()
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let $buf_ident = $b_owned;
								let mut $sub_buf = crate::pds::Input::new(&$buf_ident);
								let __val = {
									let $sub_ident = &mut $sub_buf;
									(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
										$stmts
										Ok($ret_owned)
									})()
								}$err_map?;
								(__val, $sub_buf.offset() as u64)
							}),
							ty: ret_ty,
							is_ref: false,
						})
					}
					Wire::Bits => {
						let needs_bits_crate =
							self.ctx.wire == Wire::Bits || block_calls_bits_codec(body);
						if needs_bits_crate {
							let sub_buf = self.fresh("dec_in_buf");
							let sub_ident = self.fresh("dec_in");
							let buf_ident = self.fresh("dec_buf");
							let prev_io = std::mem::replace(&mut self.io_ident, sub_ident.clone());
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::Outer(Wire::Bits));
							let (stmts, ret) = self.emit_block_parts(body)?;
							let ret_owned = self.as_owned(ret)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							let presult = self.ctx.core.names.result();
							let sub_buf = &sub_buf;
							let sub_ident = &sub_ident;
							let buf_ident = &buf_ident;
							let err_map = if outer_wire == Wire::Bytes {
								let ce = rust::import("crate::pds", "CodecError");
								quote!(.map_err(|__e| if $ce::is_not_enough_data(&__e) { $outer_io.short($sub_buf.needed().div_ceil(8)).into() } else { __e }))
							} else {
								quote!()
							};
							Ok(Val {
								tokens: rust_block(quote! {
									let $buf_ident = $b_owned;
									let mut $sub_buf = crate::pds::bits::Input::with_len(&$buf_ident.0, $buf_ident.1);
									let __val = {
										let $sub_ident = &mut $sub_buf;
										(|| -> $presult<$(self.rust_ty(&inner_ret_ty))> {
											$stmts
											Ok($ret_owned)
										})()
									}$err_map?;
									(__val, $sub_buf.offset() as u64)
								}),
								ty: ret_ty,
								is_ref: false,
							})
						} else {
							let dec_ident = self.fresh("bits");
							let data = &format!("{dec_ident}_data");
							let end = &format!("{dec_ident}_end");
							let pos = &format!("{dec_ident}_pos");
							let prev_io = std::mem::replace(&mut self.io_ident, dec_ident);
							let prev_target =
								std::mem::replace(&mut self.target, WireTarget::InlineBits);
							let (stmts, ret) = self.emit_block_parts(body)?;
							let ret_owned = self.as_owned(ret)?;
							self.io_ident = prev_io;
							self.target = prev_target;
							Ok(Val {
								tokens: rust_block(quote! {
									let ($data, $end) = $b_owned;
									let mut $pos: usize = 0;
									$stmts
									($ret_owned, $pos as u64)
								}),
								ty: ret_ty,
								is_ref: false,
							})
						}
					}
				}
			}
			Op::MeasureWriteLen { body } => {
				let start = &self.fresh("start");
				let io = &self.io_ident.clone();
				let body_tok = self.emit_block_stmts(body)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io;
							$body_tok
							($io - $start) as u64
						}),
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: rust_block(quote! {
						let $start = $io.len();
						$body_tok
						($io.len() - $start) as u64
					}),
					ty: IrType::Int(IntRange::U63),
					is_ref: false,
				})
			}
			Op::MeasureRead { body } => {
				let start = &self.fresh("start");
				let end = &self.fresh("end");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_owned = self.as_owned(ret)?;
				let ret_ty = expected_ty
					.cloned()
					.unwrap_or_else(|| IrType::Tuple(vec![IrType::Unit, IrType::Bytes]));
				let ret_str = ret_owned.to_string().unwrap_or_default();
				let (val_bind, val_ref) = if self.immut_idents.contains(ret_str.trim()) {
					(quote!(), ret_owned)
				} else {
					(quote!(let __val = $ret_owned;), quote!(__val))
				};
				match self.target.wire() {
					Wire::Bytes => Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io.offset();
							$stmts
							$val_bind
							let $end = $io.offset();
							$io.rewind($start);
							let __consumed = $io.u8_slice($end - $start)?.to_vec();
							($val_ref, __consumed)
						}),
						ty: ret_ty,
						is_ref: false,
					}),
					Wire::Bits => Ok(Val {
						tokens: rust_block(quote! {
							let $start = $io.offset();
							$stmts
							$val_bind
							let $end = $io.offset();
							$io.rewind($start);
							let mut __consumed_out = crate::pds::bits::Output::new();
							let mut __left = $end - $start;
							while __left > 0 {
								let __take = __left.min(64) as u32;
								__consumed_out.write($io.read(__take)?, __take);
								__left -= __take as usize;
							}
							($val_ref, (__consumed_out.into_inner(), $end - $start))
						}),
						ty: ret_ty,
						is_ref: false,
					}),
				}
			}
			Op::TryCommit { body } => {
				let start = &self.fresh("at");
				let io = &self.io_ident.clone();
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_ty = expected_ty.cloned().unwrap_or_else(|| ret.ty.clone());
				let ret_owned = self.as_owned(ret)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let $start = $io.offset();
						$stmts
						let __res = $ret_owned;
						if !__res.0 {
							$io.rewind($start);
						}
						__res
					}),
					ty: ret_ty,
					is_ref: false,
				})
			}
			Op::PeekAndConsume { rest_var, body } => {
				let at = &self.fresh("at");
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
						is_ref: false,
					},
				);
				let (stmts, ret) = self.emit_block_parts(body)?;
				let ret_owned = self.as_owned(ret)?;
				self.vars = prev_vars;
				let ret_ty = expected_ty.cloned().unwrap_or(IrType::Unit);
				let rest_ident = &rest_ident;
				match wire {
					Wire::Bytes => Ok(Val {
						tokens: rust_block(quote! {
							let $at = $io.offset();
							let $rest_ident: Vec<u8> = $io.rest().to_vec();
							$io.rewind($at);
							$stmts
							let (__val, __consume) = $ret_owned;
							$io.u8_slice(__consume as usize)?;
							__val
						}),
						ty: ret_ty,
						is_ref: false,
					}),
					Wire::Bits => Ok(Val {
						tokens: rust_block(quote! {
							let $at = $io.offset();
							let __rem = $io.remaining();
							let mut __peek_out = crate::pds::bits::Output::new();
							let mut __left = __rem;
							while __left > 0 {
								let __take = __left.min(64) as u32;
								__peek_out.write($io.read(__take)?, __take);
								__left -= __take as usize;
							}
							$io.rewind($at);
							let $rest_ident: (Vec<u8>, usize) = (__peek_out.into_inner(), __rem);
							$stmts
							let (__val, __consume) = $ret_owned;
							$io.skip(__consume as usize)?;
							__val
						}),
						ty: ret_ty,
						is_ref: false,
					}),
				}
			}
			Op::ReadBytes(len) => {
				let l_usize = self.emit_usize_len(len, true)?;
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.u8_slice($l_usize)?.to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			Op::ReadRestBytes => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: quote!($io.rest().to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			Op::ReadFixed { scalar, endian } => {
				let io = &self.io_ident;
				let rty = rust_scalar_ty(*scalar)?;
				let method = match endian {
					Endian::Be => "from_be_bytes",
					Endian::Le => "from_le_bytes",
				};
				let (ty, tok) = match scalar {
					Scalar::F32 => (
						IrType::Float(FloatTy::F32),
						quote!(f32::$method($io.exact()?)),
					),
					Scalar::F64 => (
						IrType::Float(FloatTy::F64),
						quote!(f64::$method($io.exact()?)),
					),
					Scalar::Bool => (
						IrType::Bool,
						quote!(u8::$method($io.exact()?) != 0),
					),
					s => {
						let ri = RustInt::from_scalar(*s)
							.ok_or_else(|| anyhow!("non-numeric scalar {s:?}"))?;
						(
							IrType::Int(ri.range()),
							quote!($rty::$method($io.exact()?)),
						)
					}
				};
				Ok(Val {
					tokens: tok,
					ty,
					is_ref: false,
				})
			}
			Op::Utf8Decode(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				let err = rust::import("crate::pds", "Error");
				let kind = rust::import("crate::pds", "InvalidUtf8");
				Ok(Val {
					tokens: quote!(String::from_utf8($owned).map_err(|_| $err::from($kind {}))?),
					ty: IrType::String,
					is_ref: false,
				})
			}
			Op::ReadBits(count) => {
				let c_u32 = self.emit_int_as(count, RustInt::U32, true)?;
				let res_r = self.op_range(op);
				let res_ri = RustInt::from_range(res_r);
				let res_name = res_ri.name();
				match self.target {
					WireTarget::Outer(Wire::Bits) => {
						let io = &self.io_ident;
						let tok = if res_ri == RustInt::U64 {
							quote!($io.read($c_u32)?)
						} else {
							quote!($io.read($c_u32)? as $res_name)
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(res_ri.range()),
							is_ref: false,
						})
					}
					WireTarget::InlineBits => {
						let data = &format!("{}_data", self.io_ident);
						let end = &format!("{}_end", self.io_ident);
						let pos = &format!("{}_pos", self.io_ident);
						let short = self.pds_error("NotEnoughData");
						let out_expr = if res_ri == RustInt::U64 {
							quote!(__out)
						} else {
							quote!(__out as $res_name)
						};
						Ok(Val {
							tokens: rust_block(quote! {
								let __n: u32 = $c_u32;
								if (__n as usize) > $end.saturating_sub($pos) {
									return Err($short);
								}
								let mut __left = __n;
								let mut __out = 0u64;
								while __left > 0 {
									let __used = ($pos % 8) as u32;
									let __take = (8 - __used).min(__left);
									let __byte = u32::from($data[$pos / 8]);
									let __bits = (__byte >> (8 - __used - __take)) & ((1u32 << __take) - 1);
									__out = (__out << __take) | u64::from(__bits);
									$pos += __take as usize;
									__left -= __take;
								}
								$out_expr
							}),
							ty: IrType::Int(res_ri.range()),
							is_ref: false,
						})
					}
					WireTarget::Outer(Wire::Bytes) => {
						bail!("ReadBits on Bytes wire outside DecodeFrom(Bits)")
					}
				}
			}
			Op::ReadRestBits => {
				let io = &self.io_ident;
				Ok(Val {
					tokens: rust_block(quote! {
						let __rem = $io.remaining();
						let mut __out = crate::pds::bits::Output::new();
						let mut __left = __rem;
						while __left > 0 {
							let __take = __left.min(64) as u32;
							__out.write($io.read(__take)?, __take);
							__left -= __take as usize;
						}
						(__out.into_inner(), __rem)
					}),
					ty: IrType::Bits,
					is_ref: false,
				})
			}
			Op::ChooseBitPattern(patterns) => {
				let io = &self.io_ident;
				let res_r = IntRange::new(0, patterns.len().saturating_sub(1) as i128);
				let res_ri = RustInt::from_range(res_r);
				let res_name = res_ri.name();
				if patterns.is_empty() {
					let err = self.pds_error("NoArmMatched");
					return Ok(Val {
						tokens: quote!((return Err($err))),
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					});
				}
				let all_same_lh = patterns.iter().all(|p| p.lh == patterns[0].lh);
				if all_same_lh {
					let chooser = rust::import(
						"crate::pds::bits::csn1",
						if patterns[0].lh { "choose_lh" } else { "choose" },
					);
					let lits: Vec<rust::Tokens> =
						patterns.iter().map(rust_bit_pattern_literal).collect();
					Ok(Val {
						tokens: quote!($chooser($io, &[$(for l in lits join(, ) => $l)])? as $res_name),
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					})
				} else {
					let mut checks = Vec::with_capacity(patterns.len());
					for (i, pat) in patterns.iter().enumerate() {
						let acc = rust::import(
							"crate::pds::bits::csn1",
							if pat.lh { "accept_lh" } else { "accept" },
						);
						let lit = rust_bit_pattern_literal(pat);
						checks.push(quote! {
							if $acc($io, $lit)? {
								break $(format!("{i}{res_name}"));
							}
						});
					}
					let err = self.pds_error("NoArmMatched");
					Ok(Val {
						tokens: quote! {
							loop {
								$(for c in checks join($['\r']) => $c)
								return Err($err);
							}
						},
						ty: IrType::Int(res_ri.range()),
						is_ref: false,
					})
				}
			}
			Op::Extern { op, .. } => {
				bail!(
					"extern codec op `{}` is not supported by rust_codec emitter",
					op.name()
				)
			}
			other => {
				let stmt = self.emit_op_stmt(other)?;
				Ok(Val {
					tokens: rust_block(stmt),
					ty: IrType::Unit,
					is_ref: false,
				})
			}
		}
	}

	fn emit_match_stmt(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
	) -> Result<rust::Tokens> {
		let sv = self.emit_expr(scrutinee)?;
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let (scr_tok, scr_is_ref) = if !sv.is_ref && !self.is_copy_ir(&scr_ty) {
			(self.as_ref(sv), true)
		} else {
			(sv.tokens, sv.is_ref)
		};

		let mut arm_toks = Vec::new();
		for (pat, blk) in arms {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut guards = Vec::new();
			let mut post_binds = Vec::new();
			let pat_tok =
				self.emit_pattern(pat, &scr_ty, scr_is_ref, &mut guards, &mut post_binds)?;
			let body_tok = self.emit_block_stmts(blk)?;
			self.vars = prev_vars;
			self.range_env = saved_env;
			let guard_tok = if guards.is_empty() {
				quote!()
			} else {
				quote!( if $(for g in guards join( && ) => ($g)))
			};
			arm_toks.push(quote! {
				$pat_tok$guard_tok => {
					$(for b in post_binds join($['\r']) => $b)
					$body_tok
				}
			});
		}
		// Ensure exhaustiveness for non-exhaustive int/enum matches (e.g. if a default/wildcard is missing)
		let has_wild = arms.iter().any(|(p, _)| matches!(p, IrPattern::Wildcard | IrPattern::Bind(..)));
		if !has_wild && !self.is_exhaustive_enum_match(&scr_ty, arms.iter().map(|(p, _)| p)) {
			arm_toks.push(quote!(_ => {}));
		}
		Ok(quote! {
			match $scr_tok {
				$(for a in arm_toks join($['\r']) => $a)
			}
		})
	}

	fn emit_match_expr(
		&mut self,
		scrutinee: &IrExpr,
		arms: &[(IrPattern, Block)],
		expected_ty: Option<&IrType>,
	) -> Result<Val> {
		let sv = self.emit_expr(scrutinee)?;
		let scr_ty = sv.ty.clone();
		let scr_var = match scrutinee {
			IrExpr::Var(v) => Some(*v),
			_ => None,
		};
		let (scr_tok, scr_is_ref) = if !sv.is_ref && !self.is_copy_ir(&scr_ty) {
			(self.as_ref(sv), true)
		} else {
			(sv.tokens, sv.is_ref)
		};

		struct PendingArm {
			pat_tok: rust::Tokens,
			guards: Vec<rust::Tokens>,
			post_binds: Vec<rust::Tokens>,
			stmts: rust::Tokens,
			ret: Option<Val>,
		}
		let mut pending = Vec::with_capacity(arms.len());
		let mut common_int: Option<RustInt> = None;
		let mut any_non_int = false;
		let mut first_non_int_ty: Option<IrType> = None;

		for (pat, blk) in arms {
			let prev_vars = self.vars.clone();
			let saved_env = self.range_env.clone();
			if let (Some(v), IrPattern::Const(IrConst::Int(n))) = (scr_var, pat) {
				self.range_env.set_var(v, IntRange::exact(*n));
			}
			let mut guards = Vec::new();
			let mut post_binds = Vec::new();
			let pat_tok =
				self.emit_pattern(pat, &scr_ty, scr_is_ref, &mut guards, &mut post_binds)?;
			let (stmts, ret) = if block_diverges(blk) {
				(self.emit_block_stmts(blk)?, None)
			} else {
				let (s, r) = self.emit_block_parts(blk)?;
				if let Some(ri) = Self::val_rust_int(&r) {
					common_int = Some(match common_int {
						Some(prev) => RustInt::common(prev, ri),
						None => ri,
					});
				} else {
					any_non_int = true;
					if first_non_int_ty.is_none() {
						first_non_int_ty = Some(r.ty.clone());
					}
				}
				(s, Some(r))
			};
			self.vars = prev_vars;
			self.range_env = saved_env;
			pending.push(PendingArm {
				pat_tok,
				guards,
				post_binds,
				stmts,
				ret,
			});
		}

		let unified_int = if !any_non_int { common_int } else { None };
		let out_ty = if let Some(ri) = unified_int {
			IrType::Int(ri.range())
		} else {
			first_non_int_ty
				.or_else(|| expected_ty.cloned())
				.unwrap_or(IrType::Unit)
		};

		let mut arm_toks = Vec::with_capacity(pending.len() + 1);
		for arm in pending {
			let body_tok = match arm.ret {
				None => arm.stmts,
				Some(ret) => {
					let ret_owned = if let Some(ri) = unified_int {
						self.cast_val_to_int(ret, ri)?
					} else {
						self.as_owned(ret)?
					};
					let stmts = arm.stmts;
					quote! {
						$stmts
						$ret_owned
					}
				}
			};
			let pat_tok = arm.pat_tok;
			let post_binds = arm.post_binds;
			let guard_tok = if arm.guards.is_empty() {
				quote!()
			} else {
				let guards = arm.guards;
				quote!( if $(for g in guards join( && ) => ($g)))
			};
			arm_toks.push(quote! {
				$pat_tok$guard_tok => {
					$(for b in post_binds join($['\r']) => $b)
					$body_tok
				}
			});
		}
		let has_wild = arms
			.iter()
			.any(|(p, _)| matches!(p, IrPattern::Wildcard | IrPattern::Bind(..)));
		if !has_wild && !self.is_exhaustive_enum_match(&scr_ty, arms.iter().map(|(p, _)| p)) {
			arm_toks.push(quote!(_ => unreachable!()));
		}
		Ok(Val {
			tokens: quote! {
				match $scr_tok {
					$(for a in arm_toks join($['\r']) => $a)
				}
			},
			ty: out_ty,
			is_ref: false,
		})
	}

	fn is_exhaustive_enum_match<'p>(
		&self,
		scr_ty: &IrType,
		pats: impl Iterator<Item = &'p IrPattern>,
	) -> bool {
		let pats: Vec<_> = pats.collect();
		match scr_ty {
			IrType::Option(_) => {
				pats.iter().any(|p| matches!(p, IrPattern::Some(_)))
					&& pats.iter().any(|p| matches!(p, IrPattern::None))
			}
			IrType::Pds(id) if id.is_valid() => match self.shape(*id) {
				DataShape::Enum { variants, .. } => {
					let matched: BTreeSet<&str> = pats
						.iter()
						.filter_map(|p| match p {
							IrPattern::Variant { name, .. } => Some(name.as_str()),
							_ => None,
						})
						.collect();
					variants.iter().all(|v| matched.contains(v.name.as_str()))
				}
				DataShape::Option { .. } => {
					pats.iter().any(|p| matches!(p, IrPattern::Wrap(_)))
						&& pats.iter().any(|p| matches!(p, IrPattern::Variant { .. } | IrPattern::None))
				}
				_ => false,
			},
			_ => false,
		}
	}

	fn emit_pattern(
		&mut self,
		pat: &IrPattern,
		scr_ty: &IrType,
		scr_is_ref: bool,
		guards: &mut Vec<rust::Tokens>,
		post_binds: &mut Vec<rust::Tokens>,
	) -> Result<rust::Tokens> {
		match pat {
			IrPattern::Wildcard => Ok(quote!(_)),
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
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref: scr_is_ref,
					},
				);
				Ok(quote!($ident))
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
				let inner_tok = self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds)?;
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
						is_ref: scr_is_ref,
					},
				);
				Ok(quote!($ident @ $inner_tok))
			}
			IrPattern::Const(c) => match c {
				IrConst::Int(n) => {
					if let IrType::Int(r) = scr_ty {
						if !RustInt::from_range(*r).range().contains(*n) {
							let bind = &self.fresh("m");
							guards.push(quote!(false));
							return Ok(quote!($bind));
						}
					}
					Ok(quote!($(n.to_string())))
				}
				IrConst::Bool(b) => Ok(quote!($(b.to_string()))),
				IrConst::Unit => Ok(quote!(())),
				IrConst::Pds(cv) => {
					let lit = (self.ctx.core.lower)(&cv.clone().into_expr(), false)?;
					let bind = &self.fresh("m");
					if scr_is_ref {
						guards.push(quote!(*$bind == $lit));
					} else {
						guards.push(quote!($bind == $lit));
					}
					Ok(quote!($bind))
				}
				other => {
					let bind = &self.fresh("m");
					let cv = self.emit_const(other)?;
					let c_ref = self.as_ref(cv);
					let b_ref = if scr_is_ref {
						quote!($bind)
					} else {
						quote!(&$bind)
					};
					guards.push(quote!($b_ref == $c_ref));
					Ok(quote!($bind))
				}
			},
			IrPattern::Lit(e) => {
				let bind = &self.fresh("lit");
				let ev = self.emit_expr(e)?;
				let e_ref = self.as_ref(ev);
				let b_ref = if scr_is_ref {
					quote!($bind)
				} else {
					quote!(&$bind)
				};
				guards.push(quote!($b_ref == $e_ref));
				Ok(quote!($bind))
			}
			IrPattern::Some(inner) => {
				let inner_ty = match scr_ty {
					IrType::Option(t) => (**t).clone(),
					_ => IrType::Unit,
				};
				let inner_tok =
					self.emit_pattern(inner, &inner_ty, scr_is_ref, guards, post_binds)?;
				Ok(quote!(Some($inner_tok)))
			}
			IrPattern::None => Ok(quote!(None)),
			IrPattern::Wrap(inner) => {
				let IrType::Pds(id) = scr_ty else {
					return self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds);
				};
				let resolved = resolve_alias(self.ctx.core.types, *id);
				match self.shape(resolved) {
					DataShape::Option { value, slot } => {
						let slot_ident = Ident::new(slot);
						let boxed = self.ctx.core.names.boxed(resolved, &slot_ident);
						if boxed {
							let raw = &self.fresh("box");
							let deref_expr = if scr_is_ref {
								quote!(&**$raw)
							} else {
								quote!(*$raw)
							};
							self.bind_unboxed_pattern(
								inner,
								&IrType::Pds(value),
								scr_is_ref,
								deref_expr,
								guards,
								post_binds,
							)?;
							Ok(quote!(Some($raw)))
						} else {
							let inner_tok = self.emit_pattern(
								inner,
								&IrType::Pds(value),
								scr_is_ref,
								guards,
								post_binds,
							)?;
							Ok(quote!(Some($inner_tok)))
						}
					}
					DataShape::Transparent(inner_id) => {
						self.emit_pattern(inner, &IrType::Pds(inner_id), scr_is_ref, guards, post_binds)
					}
					_ => self.emit_pattern(inner, scr_ty, scr_is_ref, guards, post_binds),
				}
			}
			IrPattern::Variant { name, payloads } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("variant pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				match self.shape(resolved) {
					DataShape::Option { .. } if name.as_str() == "none" => Ok(quote!(None)),
					DataShape::Enum { variants, .. } => {
						let vshape = variants
							.iter()
							.find(|v| v.name == *name)
							.ok_or_else(|| {
								anyhow!(
									"variant {name:?} not found in {:?}",
									self.ctx.core.types[resolved].name
								)
							})?;
						let vname = rust_variant_name(self.ctx, resolved, vshape);
						let ty_path = self.ctx.core.names.item(resolved, "Ty");
						if payloads.is_empty() {
							Ok(quote!($ty_path::$vname))
						} else {
							let last_idx = payloads.len() - 1;
							let boxed_last = vshape
								.slot
								.as_ref()
								.is_some_and(|s| self.ctx.core.names.boxed(resolved, s));
							let mut p_toks = Vec::with_capacity(payloads.len());
							for (i, p) in payloads.iter().enumerate() {
								let pty = IrType::Pds(
									vshape.payload_tys.get(i).copied().unwrap_or_default(),
								);
								if i == last_idx && boxed_last {
									if matches!(p, IrPattern::Wildcard) {
										p_toks.push(quote!(_));
									} else {
										let raw = &self.fresh("box");
										let deref_expr = if scr_is_ref {
											quote!(&**$raw)
										} else {
											quote!(*$raw)
										};
										self.bind_unboxed_pattern(
											p,
											&pty,
											scr_is_ref,
											deref_expr,
											guards,
											post_binds,
										)?;
										p_toks.push(quote!($raw));
									}
								} else {
									p_toks.push(self.emit_pattern(
										p,
										&pty,
										scr_is_ref,
										guards,
										post_binds,
									)?);
								}
							}
							Ok(quote!($ty_path::$vname($(for p in p_toks join(, ) => $p))))
						}
					}
					other => bail!("variant pattern on {other:?}"),
				}
			}
			IrPattern::Record { fields } => {
				let IrType::Pds(id) = scr_ty else {
					bail!("record pattern on non-PDS type {scr_ty:?}");
				};
				let resolved = self.unwrap_transparent(*id);
				let ty_path = self.ctx.core.names.item(resolved, "Ty");
				let rec_fields: Vec<(Ident, TypeId)> = match self.shape(resolved) {
					DataShape::Record { fields } => fields,
					_ => match &self.ctx.core.types[resolved].kind {
						TypeKind::Native(n) => {
							n.fields.iter().map(|(n, t)| (n.clone(), t.target)).collect()
						}
						_ => vec![],
					},
				};
				let mut f_toks = Vec::with_capacity(fields.len());
				for (fname, fpat) in fields {
					let fty = IrType::Pds(
						rec_fields
							.iter()
							.find(|(n, _)| n == fname)
							.map(|(_, t)| *t)
							.unwrap_or_default(),
					);
					let rf = self.ctx.core.names.field(resolved, fname.as_str());
					let boxed = self.ctx.core.names.boxed(resolved, fname);
					if boxed && !matches!(fpat, IrPattern::Wildcard) {
						let raw = &self.fresh("box");
						let deref_expr = if scr_is_ref {
							quote!(&**$raw)
						} else {
							quote!(*$raw)
						};
						self.bind_unboxed_pattern(
							fpat,
							&fty,
							scr_is_ref,
							deref_expr,
							guards,
							post_binds,
						)?;
						f_toks.push(quote!($rf: $raw));
					} else {
						let pt = self.emit_pattern(
							fpat,
							&fty,
							scr_is_ref,
							guards,
							post_binds,
						)?;
						f_toks.push(quote!($rf: $pt));
					}
				}
				Ok(quote!($ty_path { $(for f in f_toks join(, ) => $f), .. }))
			}
		}
	}

	fn bind_unboxed_pattern(
		&mut self,
		pat: &IrPattern,
		ty: &IrType,
		is_ref: bool,
		deref_expr: rust::Tokens,
		guards: &mut Vec<rust::Tokens>,
		post_binds: &mut Vec<rust::Tokens>,
	) -> Result<()> {
		match pat {
			IrPattern::Wildcard => Ok(()),
			IrPattern::Bind(var, bty) => {
				let ident = Self::var_ident(*var, "p");
				let actual_ty = if matches!(bty, IrType::Pds(id) if !id.is_valid()) {
					ty.clone()
				} else {
					bty.clone()
				};
				self.immut_idents.insert(ident.clone());
				self.vars.insert(
					*var,
					VarInfo {
						ident: ident.clone(),
						ty: actual_ty,
						is_ref,
					},
				);
				post_binds.push(quote!(let $ident = $deref_expr;));
				Ok(())
			}
			_ => {
				let mut sub_post = Vec::new();
				let pat_tok = self.emit_pattern(pat, ty, is_ref, guards, &mut sub_post)?;
				post_binds.push(quote!(let $pat_tok = $deref_expr else { unreachable!() };));
				post_binds.extend(sub_post);
				Ok(())
			}
		}
	}

	fn emit_const(&self, c: &IrConst) -> Result<Val> {
		Ok(match c {
			IrConst::Int(n) => {
				let ri = RustInt::from_range(IntRange::exact(*n));
				Val {
					tokens: Self::emit_int_lit(*n, ri, false),
					ty: IrType::Int(ri.range()),
					is_ref: false,
				}
			}
			IrConst::Float(f) => Val {
				tokens: quote!($(format!("{f:?}f64"))),
				ty: IrType::Float(FloatTy::F64),
				is_ref: false,
			},
			IrConst::Bool(b) => Val {
				tokens: quote!($(b.to_string())),
				ty: IrType::Bool,
				is_ref: false,
			},
			IrConst::Bytes(bs) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bs.len().to_string())usize),
						ty: IrType::Bytes,
						is_ref: false,
					}
				} else {
					let elems: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
					Val {
						tokens: quote!(vec![$(for e in elems join(, ) => $e)]),
						ty: IrType::Bytes,
						is_ref: false,
					}
				}
			}
			IrConst::Bits(bits) => {
				if self.mode == Mode::Size {
					Val {
						tokens: quote!($(bits.len().to_string())usize),
						ty: IrType::Bits,
						is_ref: false,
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
						bytes.push(format!("{b}u8"));
					}
					Val {
						tokens: quote!((vec![$(for e in bytes join(, ) => $e)], $(bits.len().to_string())usize)),
						ty: IrType::Bits,
						is_ref: false,
					}
				}
			}
			IrConst::String(s) => Val {
				tokens: quote!(String::from($(quoted(s.as_str())))),
				ty: IrType::String,
				is_ref: false,
			},
			IrConst::Discriminant(n) => Val {
				tokens: quote!($(quoted(n.as_str()))),
				ty: IrType::String,
				is_ref: false,
			},
			IrConst::None(t) => Val {
				tokens: quote!(None::<$(self.rust_ty(t))>),
				ty: IrType::Option(Box::new(t.clone())),
				is_ref: false,
			},
			IrConst::EmptyList(t) => Val {
				tokens: quote!(Vec::<$(self.rust_ty(t))>::new()),
				ty: IrType::List(Box::new(t.clone())),
				is_ref: false,
			},
			IrConst::Unit => Val {
				tokens: quote!(()),
				ty: IrType::Unit,
				is_ref: false,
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
					is_ref: false,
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
				if !info.is_ref
					&& !self.tuple_of_refs.contains(v)
					&& self.multi_use_vars.contains(v)
					&& (!self.is_copy_ir(&info.ty) || self.real_bytes_vars.contains(v))
				{
					return Ok(Val {
						tokens: quote!(&$(info.ident.as_str())),
						ty: info.ty.clone(),
						is_ref: true,
					});
				}
				Ok(Val {
					tokens: quote!($(info.ident.as_str())),
					ty: info.ty.clone(),
					is_ref: info.is_ref,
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
				let ty = if param_ty.is_valid() {
					IrType::Pds(param_ty)
				} else {
					IrType::Int(IntRange::U63)
				};
				if !param_ty.is_valid() {
					return Ok(Val {
						tokens: quote!((*args.$arg_ident as u64)),
						ty: IrType::Int(IntRange::U63),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!(args.$arg_ident),
					ty,
					is_ref: true,
				})
			}
			IrExpr::SelfVal => Ok(Val {
				tokens: quote!(_0),
				ty: IrType::Pds(self.ctx.core.id),
				is_ref: true,
			}),
			IrExpr::Const(c) => self.emit_const(c),
			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind),
			IrExpr::Number { ty, val } => {
				if !ty.is_valid() {
					let v = self.emit_expr(val)?;
					let v_ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty: v_ty,
						is_ref: false,
					});
				}
				let resolved = self.unwrap_transparent(*ty);
				let inner = match self.shape(resolved) {
					DataShape::Scalar(Scalar::Bool) => {
						let v = self.emit_expr(val)?;
						let owned = rust_bin(self.as_owned(v)?);
						quote!($owned != 0)
					}
					DataShape::Scalar(s) if RustInt::from_scalar(s).is_some() => {
						let target = RustInt::from_scalar(s).unwrap();
						self.emit_int_as(val, target, false)?
					}
					_ => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						let rty = self.ctx.core.names.ty(resolved);
						quote!($owned as $rty)
					}
				};
				let tokens = self.wrap_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::FloatVal { ty, val } => {
				let resolved = self.unwrap_transparent(*ty);
				let inner = match scalar_of(self.ctx.core.types, resolved) {
					Some(Scalar::F32) => self.emit_float_as(val, FloatTy::F32)?,
					Some(Scalar::F64) => self.emit_float_as(val, FloatTy::F64)?,
					_ => {
						let v = self.emit_expr(val)?;
						let owned = rust_atom(self.as_owned(v)?);
						let rty = self.ctx.core.names.ty(resolved);
						quote!($owned as $rty)
					}
				};
				let tokens = self.wrap_nominal(*ty, inner);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::StringVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::BytesVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::BoolVal { ty, val } => {
				let v = self.emit_expr(val)?;
				let owned = self.as_owned(v)?;
				let tokens = self.wrap_nominal(*ty, owned);
				Ok(Val {
					tokens,
					ty: IrType::Pds(*ty),
					is_ref: false,
				})
			}
			IrExpr::RecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("RecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let fty = match self.shape(resolved) {
					DataShape::Record { fields } => fields
						.iter()
						.find(|(n, _)| n == field)
						.map(|(_, t)| *t)
						.unwrap_or_default(),
					_ => match &self.ctx.core.types[resolved].kind {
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
				let boxed = self.ctx.core.names.boxed(resolved, field);
				let bt = rust_atom(bv.tokens);
				if bv.is_ref {
					if !boxed && self.is_copy_ir(&IrType::Pds(fty)) {
						Ok(Val {
							tokens: quote!($bt.$fname),
							ty: IrType::Pds(fty),
							is_ref: false,
						})
					} else {
						let tok = if boxed {
							quote!(&*$bt.$fname)
						} else {
							quote!(&$bt.$fname)
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Pds(fty),
							is_ref: true,
						})
					}
				} else {
					let tok = if boxed {
						quote!(*$bt.$fname)
					} else {
						quote!($bt.$fname)
					};
					Ok(Val {
						tokens: tok,
						ty: IrType::Pds(fty),
						is_ref: false,
					})
				}
			}
			IrExpr::OptRecordField { base, field } => {
				let bv = self.emit_expr(base)?;
				let IrType::Pds(owner) = bv.ty else {
					bail!("OptRecordField on non-PDS type {:?}", bv.ty);
				};
				let resolved = self.unwrap_transparent(owner);
				let DataShape::SparseRecord { fields } = self.shape(resolved) else {
					bail!(
						"OptRecordField on non-SparseRecord {:?}",
						self.ctx.core.types[resolved].name
					);
				};
				let fshape = fields.iter().find(|f| f.name == *field).ok_or_else(|| {
					anyhow!(
						"sparse field {field:?} not found on {:?}",
						self.ctx.core.types[resolved].name
					)
				})?;
				let bt = rust_recv(bv.tokens);
				let boxed = self.ctx.core.names.boxed(resolved, field);
				match &fshape.kind {
					SparseFieldKind::Required | SparseFieldKind::Implicit { .. } => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						let tok = if boxed {
							quote!(Some(&*$bt.$rf))
						} else {
							quote!(Some(&$bt.$rf))
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Option(Box::new(IrType::Pds(fshape.ty))),
							is_ref: true,
						})
					}
					SparseFieldKind::Optional => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						let tok = if boxed {
							quote!($bt.$rf.as_deref())
						} else {
							quote!($bt.$rf.as_ref())
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Option(Box::new(IrType::Pds(fshape.ty))),
							is_ref: true,
						})
					}
					SparseFieldKind::Repeated => {
						let rf = self.ctx.core.names.field(resolved, field.as_str());
						Ok(Val {
							tokens: quote!(Some(&$bt.$rf)),
							ty: IrType::Option(Box::new(IrType::List(Box::new(IrType::Pds(
								fshape.ty,
							))))),
							is_ref: true,
						})
					}
					SparseFieldKind::Oneof { group } => {
						let gf = self.ctx.core.names.field(resolved, group.as_str());
						let gty = self.ctx.core.names.item(
							resolved,
							&self.ctx.core.names.member_type(resolved, group.as_str()),
						);
						let vname = self.ctx.core.names.variant(resolved, field.as_str());
						let inner = if boxed { quote!(&**__v) } else { quote!(__v) };
						Ok(Val {
							tokens: quote!(match &$bt.$gf { Some($gty::$vname(__v)) => Some($inner), _ => None }),
							ty: IrType::Option(Box::new(IrType::Pds(fshape.ty))),
							is_ref: true,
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
				// Prefer calling the declared `virtual_<name>(&base)` helper when present (clean & fast),
				// falling back to lowering `body` directly.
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
					let b_ref = self.as_ref(bv);
					let vfn = self
						.ctx
						.core
						.names
						.item(resolved, &format!("virtual_{}", name.as_str()));
					return Ok(Val {
						tokens: quote!($vfn($b_ref)),
						ty: IrType::Pds(vty),
						is_ref: false,
					});
				}
				self.emit_expr(body)
			}
			IrExpr::Unwrap(e) => {
				let v = self.emit_expr(e)?;
				let inner_ty = match &v.ty {
					IrType::Pds(id) if id.is_valid() => {
						let resolved = resolve_alias(self.ctx.core.types, *id);
						match self.shape(resolved) {
							DataShape::Transparent(inner) => IrType::Pds(inner),
							_ => v.ty.clone(),
						}
					}
					_ => v.ty.clone(),
				};
				Ok(Val {
					tokens: v.tokens,
					ty: inner_ty,
					is_ref: v.is_ref,
				})
			}
			IrExpr::AsInt(e) => {
				let v = self.emit_expr(e)?;
				if matches!(v.ty, IrType::Int(_)) {
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				if matches!(v.ty, IrType::Bool) {
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: quote!(($owned) as u8),
						ty: IrType::Int(IntRange::U8),
						is_ref: false,
					});
				}
				let inner = self.unwrap_nominal_val(v);
				let scalar = match inner.ty {
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(id);
						match self.shape(unwrapped) {
							DataShape::Scalar(s) => Some(s),
							_ => scalar_of(self.ctx.core.types, unwrapped),
						}
					}
					_ => None,
				};
				let owned = self.as_owned(inner)?;
				match scalar {
					Some(Scalar::Bool) => Ok(Val {
						tokens: quote!(($owned) as u8),
						ty: IrType::Int(IntRange::U8),
						is_ref: false,
					}),
					Some(s) if RustInt::from_scalar(s).is_some() => {
						let ri = RustInt::from_scalar(s).unwrap();
						Ok(Val {
							tokens: owned,
							ty: IrType::Int(ri.range()),
							is_ref: false,
						})
					}
					_ => Ok(Val {
						tokens: quote!(($owned) as i128),
						ty: IrType::INT,
						is_ref: false,
					}),
				}
			}
			IrExpr::AsFloat(e) => {
				let v = self.emit_expr(e)?;
				if matches!(v.ty, IrType::Float(_)) {
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				let inner = self.unwrap_nominal_val(v);
				let scalar = match inner.ty {
					IrType::Pds(id) if id.is_valid() => {
						let unwrapped = self.unwrap_transparent(id);
						match self.shape(unwrapped) {
							DataShape::Scalar(s) => Some(s),
							_ => scalar_of(self.ctx.core.types, unwrapped),
						}
					}
					_ => None,
				};
				let owned = self.as_owned(inner)?;
				match scalar {
					Some(Scalar::F32) => Ok(Val {
						tokens: owned,
						ty: IrType::Float(FloatTy::F32),
						is_ref: false,
					}),
					Some(Scalar::F64) => Ok(Val {
						tokens: owned,
						ty: IrType::Float(FloatTy::F64),
						is_ref: false,
					}),
					_ => Ok(Val {
						tokens: quote!(($owned) as f64),
						ty: IrType::Float(FloatTy::F64),
						is_ref: false,
					}),
				}
			}
			IrExpr::AsBool(e) => {
				let v = self.emit_expr(e)?;
				let inner = self.unwrap_nominal_val(v);
				let owned = self.as_owned(inner)?;
				Ok(Val {
					tokens: owned,
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AsBytes(e) => {
				let is_real = self.is_real_bytes(e);
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size && !is_real {
					let len = self.bytes_len_in_size(v)?;
					return Ok(Val {
						tokens: len,
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				match &v.ty {
					IrType::Bytes => Ok(v),
					IrType::String => {
						let r = self.as_ref(v);
						Ok(Val {
							tokens: quote!(($r).as_bytes().to_vec()),
							ty: IrType::Bytes,
							is_ref: false,
						})
					}
					IrType::Pds(id) if id.is_valid() => {
						let id = *id;
						let inner = self.unwrap_nominal_val(v);
						match self.shape(resolve_alias(self.ctx.core.types, id)) {
							DataShape::String | DataShape::Scalar(Scalar::String) => {
								let r = self.as_ref(inner);
								Ok(Val {
									tokens: quote!(($r).as_bytes().to_vec()),
									ty: IrType::Bytes,
									is_ref: false,
								})
							}
							_ => Ok(Val {
								tokens: inner.tokens,
								ty: IrType::Bytes,
								is_ref: inner.is_ref,
							}),
						}
					}
					_ => Ok(v),
				}
			}
			IrExpr::AsString(e) => {
				let v = self.emit_expr(e)?;
				let inner = self.unwrap_nominal_val(v);
				Ok(Val {
					tokens: inner.tokens,
					ty: IrType::String,
					is_ref: inner.is_ref,
				})
			}
			IrExpr::AsList(e) => {
				let v = self.emit_expr(e)?;
				Ok(v)
			}
			IrExpr::WrapScalar { val, scalar } => {
				let target = RustInt::from_scalar(*scalar).unwrap_or(RustInt::U8);
				if let IrExpr::IntBin {
					op: op @ (IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul),
					lhs,
					rhs,
				} = val.as_ref()
				{
					let ao = rust_atom(self.emit_int_as(lhs, target, false)?);
					let bo = self.emit_int_as(rhs, target, true)?;
					let tok = match op {
						IntBinOp::Add => quote!($ao.wrapping_add($bo)),
						IntBinOp::Sub => quote!($ao.wrapping_sub($bo)),
						IntBinOp::Mul => quote!($ao.wrapping_mul($bo)),
						_ => unreachable!(),
					};
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let tok = self.emit_int_as(val, target, false)?;
				Ok(Val {
					tokens: tok,
					ty: IrType::Int(target.range()),
					is_ref: false,
				})
			}
			IrExpr::Coerce { val, ty } => {
				if ty.is_valid()
					&& let Some(n) = const_int_of(val)
					&& let Some(ds) = scalar_of(self.ctx.core.types, self.unwrap_transparent(*ty))
					&& let Some(dst_ri) = RustInt::from_scalar(ds)
					&& dst_ri.range().contains(n)
				{
					let lit = Self::emit_int_lit(n, dst_ri, false);
					return Ok(Val {
						tokens: self.wrap_nominal(*ty, lit),
						ty: IrType::Pds(*ty),
						is_ref: false,
					});
				}
				let v = self.emit_expr(val)?;
				self.coerce_rust_val(v, *ty)
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ft = match (&a.ty, &b.ty) {
					(IrType::Float(FloatTy::F32), IrType::Float(FloatTy::F32)) => FloatTy::F32,
					_ => FloatTy::F64,
				};
				let ao = if a.ty == IrType::Float(ft) {
					self.as_owned(a)?
				} else {
					let o = self.as_owned(a)?;
					quote!(($o) as f64)
				};
				let bo = if b.ty == IrType::Float(ft) {
					self.as_owned(b)?
				} else {
					let o = self.as_owned(b)?;
					quote!(($o) as f64)
				};
				let sym = match op {
					BinOp::Add => "+",
					BinOp::Sub => "-",
					BinOp::Mul => "*",
					BinOp::Div => "/",
					_ => bail!("unsupported float binop {op:?}"),
				};
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Float(ft),
					is_ref: false,
				})
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ft = match (&a.ty, &b.ty) {
					(IrType::Float(FloatTy::F32), IrType::Float(FloatTy::F32)) => FloatTy::F32,
					_ => FloatTy::F64,
				};
				let ao = if a.ty == IrType::Float(ft) {
					self.as_owned(a)?
				} else {
					let o = self.as_owned(a)?;
					quote!($(rust_atom(o)) as f64)
				};
				let bo = if b.ty == IrType::Float(ft) {
					self.as_owned(b)?
				} else {
					let o = self.as_owned(b)?;
					quote!($(rust_atom(o)) as f64)
				};
				let sym = cmp_sym(*op);
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::FloatToInt(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!($(rust_atom(owned)).trunc() as i128),
					ty: IrType::INT,
					is_ref: false,
				})
			}
			IrExpr::IntToFloat(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!($(rust_atom(owned)) as f64),
					ty: IrType::Float(FloatTy::F64),
					is_ref: false,
				})
			}
			IrExpr::IntBin { op, lhs, rhs } => {
				let lr = self.expr_range(lhs);
				let rr = self.expr_range(rhs);
				let res_r = self.expr_range(expr);
				match op {
					IntBinOp::NextMultipleOf | IntBinOp::DivCeil => {
						let method = match op {
							IntBinOp::NextMultipleOf => "next_multiple_of",
							IntBinOp::DivCeil => "div_ceil",
							_ => unreachable!(),
						};
						let combined = lr.union(rr).union(res_r);
						if combined.min >= 0
							&& let Some(op_ty) = RustInt::from_unsigned_range(combined)
						{
							let ao = rust_atom(self.emit_int_as(lhs, op_ty, false)?);
							let bo = self.emit_int_as(rhs, op_ty, true)?;
							Ok(Val {
								tokens: quote!($ao.$method($bo)),
								ty: IrType::Int(op_ty.range()),
								is_ref: false,
							})
						} else {
							let ao = rust_atom(self.emit_int_as(lhs, RustInt::I128, false)?);
							let bo = rust_atom(self.emit_int_as(rhs, RustInt::I128, false)?);
							Ok(Val {
								tokens: quote!(($ao as u128).$method($bo as u128) as i128),
								ty: IrType::INT,
								is_ref: false,
							})
						}
					}
					IntBinOp::Shl | IntBinOp::Shr => {
						let base_ty = RustInt::from_range(lr.union(res_r));
						let op_ty = base_ty.widen_for_shift(rr.max.max(0));
						let ao = rust_bin(self.emit_int_as(lhs, op_ty, false)?);
						let bo = if let Some(n) = const_int_of(rhs)
							&& n >= 0
						{
							quote!($(n.to_string()))
						} else {
							let bv = self.emit_expr(rhs)?;
							match Self::val_rust_int(&bv) {
								Some(RustInt::U8 | RustInt::U16 | RustInt::U32) => {
									rust_bin(self.as_owned(bv)?)
								}
								_ => rust_bin(self.cast_val_to_int(bv, RustInt::U32)?),
							}
						};
						let sym = match op {
							IntBinOp::Shl => "<<",
							IntBinOp::Shr => ">>",
							_ => unreachable!(),
						};
						Ok(Val {
							tokens: quote!($ao $sym $bo),
							ty: IrType::Int(op_ty.range()),
							is_ref: false,
						})
					}
					IntBinOp::Add
					| IntBinOp::Sub
					| IntBinOp::Mul
					| IntBinOp::Div
					| IntBinOp::Rem
					| IntBinOp::BitAnd
					| IntBinOp::BitOr
					| IntBinOp::BitXor => {
						let op_ty = RustInt::from_range(lr.union(rr).union(res_r));
						let lhs_const = const_int_of(lhs).is_some();
						let rhs_const = const_int_of(rhs).is_some();
						let use_wrapping = op_ty == RustInt::I128
							&& matches!(op, IntBinOp::Add | IntBinOp::Sub | IntBinOp::Mul);
						let (lhs_unsuffixed, rhs_unsuffixed) = if use_wrapping {
							(false, true)
						} else if !lhs_const && rhs_const {
							(false, true)
						} else if lhs_const && !rhs_const {
							(true, false)
						} else {
							(false, true)
						};
						let ao = self.emit_int_as(lhs, op_ty, lhs_unsuffixed)?;
						let bo = self.emit_int_as(rhs, op_ty, rhs_unsuffixed)?;
						let tok = if use_wrapping {
							let ao = rust_atom(ao);
							match op {
								IntBinOp::Add => quote!($ao.wrapping_add($bo)),
								IntBinOp::Sub => quote!($ao.wrapping_sub($bo)),
								IntBinOp::Mul => quote!($ao.wrapping_mul($bo)),
								_ => unreachable!(),
							}
						} else {
							let sym = match op {
								IntBinOp::Add => "+",
								IntBinOp::Sub => "-",
								IntBinOp::Mul => "*",
								IntBinOp::Div => "/",
								IntBinOp::Rem => "%",
								IntBinOp::BitAnd => "&",
								IntBinOp::BitOr => "|",
								IntBinOp::BitXor => "^",
								_ => unreachable!(),
							};
							quote!($(rust_bin(ao)) $sym $(rust_bin(bo)))
						};
						Ok(Val {
							tokens: tok,
							ty: IrType::Int(op_ty.range()),
							is_ref: false,
						})
					}
				}
			}
			IrExpr::IntNeg(e) => {
				let res_r = self.expr_range(expr);
				let op_ty = RustInt::from_range(res_r);
				let owned = rust_atom(self.emit_int_as(e, op_ty, false)?);
				let tok = if op_ty == RustInt::I128 {
					quote!($owned.wrapping_neg())
				} else {
					quote!(-$owned)
				};
				Ok(Val {
					tokens: tok,
					ty: IrType::Int(op_ty.range()),
					is_ref: false,
				})
			}
			IrExpr::SignExtend { val, bits } => {
				let target_r = IntRange::signed_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					let v = self.emit_expr(val)?;
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				let target = RustInt::from_range(target_r);
				if *bits == target.bit_width() {
					let tok = self.emit_int_as(val, target, false)?;
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let owned = rust_bin(self.emit_int_as(val, target, false)?);
				let shift = target.bit_width().saturating_sub(*bits);
				Ok(Val {
					tokens: quote!(($owned << $(shift.to_string())) >> $(shift.to_string())),
					ty: IrType::Int(target.range()),
					is_ref: false,
				})
			}
			IrExpr::MaskBits { val, bits } => {
				let target_r = IntRange::unsigned_bits(*bits);
				let vr = self.expr_range(val);
				if vr.fits(target_r) {
					let v = self.emit_expr(val)?;
					let ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty,
						is_ref: false,
					});
				}
				// Fuse `MaskBits(Shl(lhs, rhs), 64)` when `rhs` is in `0..=63`:
				// Rust `u64 << rhs` naturally truncates bits >= 64 without needing `i128`.
				if *bits == 64
					&& let IrExpr::IntBin {
						op: IntBinOp::Shl,
						lhs,
						rhs,
					} = val.as_ref()
				{
					let rr = self.expr_range(rhs);
					if rr.min >= 0 && rr.max < 64 {
						let ao = rust_bin(self.emit_int_as(lhs, RustInt::U64, false)?);
						let bo = if let Some(n) = const_int_of(rhs) {
							quote!($(n.to_string()))
						} else {
							let bv = self.emit_expr(rhs)?;
							match Self::val_rust_int(&bv) {
								Some(RustInt::U8 | RustInt::U16 | RustInt::U32) => {
									rust_bin(self.as_owned(bv)?)
								}
								_ => rust_bin(self.cast_val_to_int(bv, RustInt::U32)?),
							}
						};
						return Ok(Val {
							tokens: quote!($ao << $bo),
							ty: IrType::Int(IntRange::U64),
							is_ref: false,
						});
					}
				}
				if matches!(*bits, 8 | 16 | 32 | 64) {
					let target = RustInt::from_range(target_r);
					let tok = self.emit_int_as(val, target, false)?;
					return Ok(Val {
						tokens: tok,
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				if *bits < 64 {
					let target = RustInt::from_range(target_r);
					let owned = rust_bin(self.emit_int_as(val, target, false)?);
					let mask = (1u64 << *bits) - 1;
					return Ok(Val {
						tokens: quote!($owned & $(format!("{mask:#x}"))),
						ty: IrType::Int(target.range()),
						is_ref: false,
					});
				}
				let v = self.emit_expr(val)?;
				let owned = rust_atom(self.as_owned(v)?);
				let mask = if *bits >= 128 {
					u128::MAX
				} else {
					(1u128 << *bits) - 1
				};
				Ok(Val {
					tokens: quote!((($owned as u128) & $(format!("{mask:#x}u128"))) as i128),
					ty: IrType::INT,
					is_ref: false,
				})
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let sym = cmp_sym(*op);
				let (ao, bo) = match (const_int_of(lhs), const_int_of(rhs)) {
					(None, Some(rc)) => {
						let a = self.emit_expr(lhs)?;
						let a_ri = Self::val_rust_int(&a).unwrap_or(RustInt::I128);
						if a_ri.range().contains(rc) {
							(self.as_owned(a)?, Self::emit_int_lit(rc, a_ri, true))
						} else {
							let common =
								RustInt::common(a_ri, RustInt::from_range(IntRange::exact(rc)));
							(
								self.cast_val_to_int(a, common)?,
								Self::emit_int_lit(rc, common, true),
							)
						}
					}
					(Some(lc), None) => {
						let b = self.emit_expr(rhs)?;
						let b_ri = Self::val_rust_int(&b).unwrap_or(RustInt::I128);
						if b_ri.range().contains(lc) {
							(Self::emit_int_lit(lc, b_ri, true), self.as_owned(b)?)
						} else {
							let common =
								RustInt::common(RustInt::from_range(IntRange::exact(lc)), b_ri);
							(
								Self::emit_int_lit(lc, common, true),
								self.cast_val_to_int(b, common)?,
							)
						}
					}
					_ => {
						let a = self.emit_expr(lhs)?;
						let b = self.emit_expr(rhs)?;
						let a_ri = Self::val_rust_int(&a).unwrap_or(RustInt::I128);
						let b_ri = Self::val_rust_int(&b).unwrap_or(RustInt::I128);
						let common = RustInt::common(a_ri, b_ri);
						(
							self.cast_val_to_int(a, common)?,
							self.cast_val_to_int(b, common)?,
						)
					}
				};
				Ok(Val {
					tokens: quote!($(rust_bin(ao)) $sym $(rust_bin(bo))),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Eq(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				let ar = self.as_ref(a);
				let br = self.as_ref(b);
				Ok(Val {
					tokens: quote!($ar == $br),
					ty: IrType::Bool,
					is_ref: false,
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
				let ao = self.as_owned(a)?;
				let bo = self.as_owned(b)?;
				let ao = if is_logic_operand(lhs) { ao } else { rust_bin(ao) };
				let bo = if is_logic_operand(rhs) { bo } else { rust_bin(bo) };
				Ok(Val {
					tokens: quote!($ao && $bo),
					ty: IrType::Bool,
					is_ref: false,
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
				let ao = self.as_owned(a)?;
				let bo = self.as_owned(b)?;
				let ao = if is_logic_operand(lhs) { ao } else { rust_bin(ao) };
				let bo = if is_logic_operand(rhs) { bo } else { rust_bin(bo) };
				Ok(Val {
					tokens: quote!($ao || $bo),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Not(e) => {
				let v = self.emit_expr(e)?;
				let owned = rust_atom(self.as_owned(v)?);
				Ok(Val {
					tokens: quote!(!$owned),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => {
				let c = self.emit_expr(cond)?;
				let co = self.as_owned(c)?;
				let saved_env = self.range_env.clone();
				self.range_env
					.narrow(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let t = self.emit_expr(then_val)?;
				self.range_env = saved_env.clone();
				self.range_env
					.narrow_not(cond, self.ctx.core.types, self.ctx.core.elab.reg);
				let e = self.emit_expr(else_val)?;
				self.range_env = saved_env;
				let (ty, to, eo) = match (Self::val_rust_int(&t), Self::val_rust_int(&e)) {
					(Some(ti), Some(ei)) => {
						let target = RustInt::common(ti, ei);
						(
							IrType::Int(target.range()),
							self.cast_val_to_int(t, target)?,
							self.cast_val_to_int(e, target)?,
						)
					}
					_ => (t.ty.clone(), self.as_owned(t)?, self.as_owned(e)?),
				};
				Ok(Val {
					tokens: quote!(if $co { $to } else { $eo }),
					ty,
					is_ref: false,
				})
			}
			IrExpr::MatchExpr { scrutinee, arms } => {
				let blk_arms: Vec<(IrPattern, Block)> = arms
					.iter()
					.map(|(p, e)| (p.clone(), Block::ret(e.clone())))
					.collect();
				self.emit_match_expr(scrutinee, &blk_arms, None)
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
				let is_ref = v.is_ref;
				let actual_ty = if matches!(v.ty, IrType::Int(_) | IrType::Float(_)) {
					v.ty.clone()
				} else {
					ty.clone()
				};
				let vt = v.tokens;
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
						is_ref,
					},
				);
				let b = self.emit_expr(body)?;
				let b_ty = b.ty.clone();
				let bo = self.as_owned(b)?;
				self.vars = prev;
				self.range_env = saved_env;
				Ok(Val {
					tokens: rust_block(quote! {
						let $ident = $vt;
						$bo
					}),
					ty: b_ty,
					is_ref: false,
				})
			}
			IrExpr::Len(e) => {
				let is_real = self.is_real_bytes(e);
				let len_r = self.expr_range(expr);
				let ri = RustInt::from_range(len_r);
				let rname = ri.name();
				let (recv, v_ty) = self.emit_recv(e)?;
				if self.mode == Mode::Size && !is_real && matches!(v_ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!($recv as $rname),
						ty: IrType::Int(ri.range()),
						is_ref: false,
					});
				}
				if matches!(v_ty, IrType::Bits) {
					return Ok(Val {
						tokens: quote!($recv.1 as $rname),
						ty: IrType::Int(ri.range()),
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($recv.len() as $rname),
					ty: IrType::Int(ri.range()),
					is_ref: false,
				})
			}
			IrExpr::Index { target, index } => {
				let (recv, tv_ty) = self.emit_recv(target)?;
				let idx_usize = self.emit_usize_len(index, false)?;
				if self.mode == Mode::Size && matches!(tv_ty, IrType::Bytes | IrType::Bits) {
					return Ok(Val {
						tokens: quote!(0u8),
						ty: IrType::U8,
						is_ref: false,
					});
				}
				match &tv_ty {
					IrType::Bytes => Ok(Val {
						tokens: quote!($recv[$idx_usize]),
						ty: IrType::U8,
						is_ref: false,
					}),
					IrType::List(inner) => {
						let elem_ty = (**inner).clone();
						Ok(Val {
							tokens: quote!(&$recv[$idx_usize]),
							ty: elem_ty,
							is_ref: true,
						})
					}
					_ => Ok(Val {
						tokens: quote!(&$recv[$idx_usize]),
						ty: IrType::Unit,
						is_ref: true,
					}),
				}
			}
			IrExpr::Slice { target, start, end } => {
				let tv = self.emit_expr(target)?;
				if self.mode == Mode::Size && matches!(tv.ty, IrType::Bytes | IrType::Bits) {
					let sv = self.emit_expr(start)?;
					let ev = self.emit_expr(end)?;
					let common = RustInt::common(
						Self::val_rust_int(&sv).unwrap_or(RustInt::U64),
						Self::val_rust_int(&ev).unwrap_or(RustInt::U64),
					);
					let so = self.cast_val_to_int(sv, common)?;
					let eo = rust_atom(self.cast_val_to_int(ev, common)?);
					let tok = if common.is_signed() {
						quote!($eo.saturating_sub($so).max(0) as usize)
					} else {
						quote!($eo.saturating_sub($so) as usize)
					};
					return Ok(Val {
						tokens: tok,
						ty: tv.ty,
						is_ref: false,
					});
				}
				let s_usize = self.emit_usize_len(start, false)?;
				let e_usize = self.emit_usize_len(end, false)?;
				let ty = tv.ty.clone();
				let r = rust_atom(tv.tokens);
				Ok(Val {
					tokens: quote!($r[$s_usize..$e_usize].to_vec()),
					ty,
					is_ref: false,
				})
			}
			IrExpr::Concat(lhs, rhs) => {
				let a = self.emit_expr(lhs)?;
				let b = self.emit_expr(rhs)?;
				if self.mode == Mode::Size && matches!(a.ty, IrType::Bytes | IrType::Bits) {
					let ao = self.as_owned(a)?;
					let bo = self.as_owned(b)?;
					return Ok(Val {
						tokens: quote!(($ao + $bo)),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				let ty = a.ty.clone();
				let ao = self.as_owned(a)?;
				let br = self.as_ref(b);
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __c = $ao;
						__c.extend_from_slice($br);
						__c
					}),
					ty,
					is_ref: false,
				})
			}
			IrExpr::StartsWith { bytes, prefix } => {
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				let pv = self.emit_expr(prefix)?;
				let pr = self.as_ref(pv);
				Ok(Val {
					tokens: quote!($br.starts_with($pr)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AnyNonZero(bytes) => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				Ok(Val {
					tokens: quote!($br.iter().any(|&__b| __b != 0)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				if self.mode == Mode::Size && !self.is_real_bytes(bytes) {
					return Ok(Val {
						tokens: quote!(false),
						ty: IrType::Bool,
						is_ref: false,
					});
				}
				let (br, _) = self.emit_recv(bytes)?;
				let m = format!("{mask:#x}u8");
				Ok(Val {
					tokens: quote!($br.iter().any(|&__b| (__b & $m) != 0)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				let bv = self.emit_expr(bytes)?;
				if self.mode == Mode::Size {
					return Ok(bv);
				}
				let bo = self.as_owned(bv)?;
				let idx_usize = self.emit_usize_len(index, false)?;
				let vo = self.emit_int_as(val, RustInt::U8, false)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __b = $bo;
						__b[$idx_usize] = $vo;
						__b
					}),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let (ar, _) = self.emit_recv(lhs)?;
				let (br, _) = self.emit_recv(rhs)?;
				let sym = cmp_sym(*op);
				Ok(Val {
					tokens: quote!($ar.as_slice() $sym $br.as_slice()),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::ZeroBytes(len) => {
				if self.mode == Mode::Size {
					let l_usize = self.emit_usize_len(len, false)?;
					return Ok(Val {
						tokens: l_usize,
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				let l_usize = self.emit_usize_len(len, true)?;
				Ok(Val {
					tokens: quote!(vec![0u8; $l_usize]),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::MakeList { elem_ty, items } => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					toks.push(self.as_owned(iv)?);
				}
				Ok(Val {
					tokens: quote!(vec![$(for t in toks join(, ) => $t)]),
					ty: IrType::List(Box::new(elem_ty.clone())),
					is_ref: false,
				})
			}
			IrExpr::ListPush { list, item } => {
				let lv = self.emit_expr(list)?;
				let iv = self.emit_expr(item)?;
				let ty = lv.ty.clone();
				let lo = self.as_owned(lv)?;
				let io = self.as_owned(iv)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let mut __l = $lo;
						__l.push($io);
						__l
					}),
					ty,
					is_ref: false,
				})
			}
			IrExpr::ListContains { list, item } => {
				let (lr, _) = self.emit_recv(list)?;
				let iv = self.emit_expr(item)?;
				let ir = self.as_ref(iv);
				Ok(Val {
					tokens: quote!($lr.contains($ir)),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::Tuple(items) => {
				let mut toks = Vec::with_capacity(items.len());
				let mut tys = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					tys.push(iv.ty.clone());
					toks.push(self.as_owned(iv)?);
				}
				let tokens = match toks.len() {
					0 => quote!(()),
					1 => quote!(($(toks.into_iter().next().unwrap()),)),
					_ => quote!(($(for t in toks join(, ) => $t))),
				};
				Ok(Val {
					tokens,
					ty: IrType::Tuple(tys),
					is_ref: false,
				})
			}
			IrExpr::TupleGet { tuple, index } => {
				let is_tor = matches!(tuple.as_ref(), IrExpr::Var(v) if self.tuple_of_refs.contains(v));
				let tv = self.emit_expr(tuple)?;
				let elem_ty = match &tv.ty {
					IrType::Tuple(ts) => ts.get(*index).cloned().unwrap_or(IrType::Unit),
					_ => IrType::Unit,
				};
				let tt = rust_recv(tv.tokens);
				let idx = index.to_string();
				if is_tor {
					Ok(Val {
						tokens: quote!($tt.$idx),
						ty: elem_ty,
						is_ref: true,
					})
				} else if tv.is_ref {
					if self.is_copy_ir(&elem_ty) {
						Ok(Val {
							tokens: quote!($tt.$idx),
							ty: elem_ty,
							is_ref: false,
						})
					} else {
						Ok(Val {
							tokens: quote!(&$tt.$idx),
							ty: elem_ty,
							is_ref: true,
						})
					}
				} else {
					Ok(Val {
						tokens: quote!($tt.$idx),
						ty: elem_ty,
						is_ref: false,
					})
				}
			}
			IrExpr::Some(e) => {
				let v = self.emit_expr(e)?;
				let ty = IrType::Option(Box::new(v.ty.clone()));
				let owned = self.as_owned(v)?;
				Ok(Val {
					tokens: quote!(Some($owned)),
					ty,
					is_ref: false,
				})
			}
			IrExpr::IsSome(e) => {
				let (r, _) = self.emit_recv(e)?;
				Ok(Val {
					tokens: quote!($r.is_some()),
					ty: IrType::Bool,
					is_ref: false,
				})
			}
			IrExpr::UnwrapOr { opt, default } => {
				let ov = self.emit_expr(opt)?;
				let dv = self.emit_expr(default)?;
				let ty = dv.ty.clone();
				let oo = rust_atom(self.as_owned(ov)?);
				let do_ = self.as_owned(dv)?;
				Ok(Val {
					tokens: quote!($oo.unwrap_or_else(|| $do_)),
					ty,
					is_ref: false,
				})
			}
			IrExpr::Utf8Encode(e) => {
				let (r, _) = self.emit_recv(e)?;
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($r.len()),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($r.as_bytes().to_vec()),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BitsToBytes(e) => {
				let v = self.emit_expr(e)?;
				let o = rust_atom(self.as_owned(v)?);
				if self.mode == Mode::Size {
					return Ok(Val {
						tokens: quote!($o.div_ceil(8)),
						ty: IrType::Bytes,
						is_ref: false,
					});
				}
				Ok(Val {
					tokens: quote!($o.0),
					ty: IrType::Bytes,
					is_ref: false,
				})
			}
			IrExpr::BytesToBits(e) => {
				let v = self.emit_expr(e)?;
				if self.mode == Mode::Size {
					let o = rust_bin(self.as_owned(v)?);
					return Ok(Val {
						tokens: quote!($o * 8),
						ty: IrType::Bits,
						is_ref: false,
					});
				}
				let o = self.as_owned(v)?;
				Ok(Val {
					tokens: rust_block(quote! {
						let __bs = $o;
						let __blen = __bs.len() * 8;
						(__bs, __blen)
					}),
					ty: IrType::Bits,
					is_ref: false,
				})
			}
			IrExpr::PdsList(e) => self.emit_expr(e),
		}
	}

	fn emit_construct(&mut self, ty: TypeId, kind: &ConstructKind) -> Result<Val> {
		let resolved = resolve_alias(self.ctx.core.types, ty);
		let shape = self.shape(resolved);
		let inner = match kind {
			ConstructKind::Literal(e) => {
				if !ty.is_valid() {
					let v = self.emit_expr(e)?;
					let v_ty = v.ty.clone();
					let owned = self.as_owned(v)?;
					return Ok(Val {
						tokens: owned,
						ty: v_ty,
						is_ref: false,
					});
				}
				match shape {
					DataShape::Scalar(Scalar::Bool) => {
						let v = self.emit_expr(e)?;
						let owned = rust_bin(self.as_owned(v)?);
						quote!($owned != 0)
					}
					DataShape::Scalar(s) if RustInt::from_scalar(s).is_some() => {
						let target = RustInt::from_scalar(s).unwrap();
						self.emit_int_as(e, target, false)?
					}
					DataShape::Scalar(Scalar::F32) => self.emit_float_as(e, FloatTy::F32)?,
					DataShape::Scalar(Scalar::F64) => self.emit_float_as(e, FloatTy::F64)?,
					_ => {
						let v = self.emit_expr(e)?;
						self.as_owned(v)?
					}
				}
			}
			ConstructKind::Wrap(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				match shape {
					DataShape::Option { slot, .. } => {
						let slot_ident = Ident::new(slot);
						let wrapped = self.ctx.core.names.slot_new(resolved, &slot_ident, owned);
						quote!(Some($wrapped))
					}
					DataShape::Transparent(_) => owned,
					_ => owned,
				}
			}
			ConstructKind::Record(fields) => match shape {
				DataShape::Unit => quote!(()),
				_ => {
					let ty_path = self.ctx.core.names.item(resolved, "Ty");
					let mut parts = Vec::with_capacity(fields.len());
					for (fname, fexpr) in fields {
						let v = self.emit_expr(fexpr)?;
						let owned = self.as_owned(v)?;
						let val_tok = self.ctx.core.names.slot_new(resolved, fname, owned);
						let rf = self.ctx.core.names.field(resolved, fname.as_str());
						parts.push(quote!($rf: $val_tok));
					}
					quote!($ty_path { $(for p in parts join(, ) => $p) })
				}
			},
			ConstructKind::SparseRecord(entries) => {
				let DataShape::SparseRecord { fields } = &shape else {
					bail!("ConstructKind::SparseRecord on {shape:?}");
				};
				let ty_path = self.ctx.core.names.item(resolved, "Ty");
				let msg = self.fresh("msg");
				let msg_ref = &msg;
				let mut stmts = Vec::with_capacity(entries.len() + 2);
				stmts.push(quote!(let mut $msg_ref = $ty_path::default();));
				for (fname, fexpr) in entries {
					let Some(fshape) = fields.iter().find(|f| f.name == *fname) else {
						bail!(
							"sparse field {fname:?} not found on {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let v = self.emit_expr(fexpr)?;
					let opt_owned = self.as_owned(v)?;
					match &fshape.kind {
						SparseFieldKind::Required | SparseFieldKind::Implicit { .. } => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							let val = self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$rf = $val;
								}
							});
						}
						SparseFieldKind::Optional => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							if self.ctx.core.names.boxed(resolved, fname) {
								let val = self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
								stmts.push(quote!($msg_ref.$rf = $(rust_atom(opt_owned)).map(|__v| $val);));
							} else {
								stmts.push(quote!($msg_ref.$rf = $opt_owned;));
							}
						}
						SparseFieldKind::Repeated => {
							let rf = self.ctx.core.names.field(resolved, fname.as_str());
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$rf = __v;
								}
							});
						}
						SparseFieldKind::Oneof { group } => {
							let gf = self.ctx.core.names.field(resolved, group.as_str());
							let gty = self.ctx.core.names.item(
								resolved,
								&self.ctx.core.names.member_type(resolved, group.as_str()),
							);
							let vname = self.ctx.core.names.variant(resolved, fname.as_str());
							let val = self.ctx.core.names.slot_new(resolved, fname, quote!(__v));
							stmts.push(quote! {
								if let Some(__v) = $opt_owned {
									$msg_ref.$gf = Some($gty::$vname($val));
								}
							});
						}
					}
				}
				stmts.push(quote!($msg_ref));
				rust_block(quote!($(for s in stmts join($['\r']) => $s)))
			}
			ConstructKind::Variant(name, payloads) => match shape {
				DataShape::Option { .. } if name.as_str() == "none" => quote!(None),
				DataShape::Never => {
					let mut never_tok = None;
					for p in payloads {
						let pv = self.emit_expr(p)?;
						if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && matches!(self.shape(resolve_alias(self.ctx.core.types, pid)), DataShape::Never)) {
							never_tok = Some(self.as_owned(pv)?);
						}
					}
					if let Some(nt) = never_tok {
						quote!(match $nt {})
					} else {
						quote!(unreachable!())
					}
				}
				DataShape::Enum { variants, .. } => {
					let Some(vshape) = variants.iter().find(|v| v.name == *name) else {
						for p in payloads {
							let pv = self.emit_expr(p)?;
							if matches!(pv.ty, IrType::Pds(pid) if pid.is_valid() && matches!(self.shape(resolve_alias(self.ctx.core.types, pid)), DataShape::Never)) {
								let nt = self.as_owned(pv)?;
								return Ok(Val {
									tokens: quote!(match $nt {}),
									ty: IrType::Pds(ty),
									is_ref: false,
								});
							}
						}
						bail!(
							"variant {name:?} not found in {:?}",
							self.ctx.core.types[resolved].name
						);
					};
					let vname = rust_variant_name(self.ctx, resolved, vshape);
					let ty_path = self.ctx.core.names.item(resolved, "Ty");
					if payloads.is_empty() {
						quote!($ty_path::$vname)
					} else {
						let last_idx = payloads.len() - 1;
						let mut p_toks = Vec::with_capacity(payloads.len());
						for (i, p) in payloads.iter().enumerate() {
							let pv = self.emit_expr(p)?;
							let owned = self.as_owned(pv)?;
							let tok = if i == last_idx
								&& let Some(slot) = &vshape.slot
							{
								self.ctx.core.names.slot_new(resolved, slot, owned)
							} else {
								owned
							};
							p_toks.push(tok);
						}
						quote!($ty_path::$vname($(for p in p_toks join(, ) => $p)))
					}
				}
				other => bail!("ConstructKind::Variant on {other:?}"),
			},
			ConstructKind::List(items) => {
				let mut toks = Vec::with_capacity(items.len());
				for item in items {
					let iv = self.emit_expr(item)?;
					toks.push(self.as_owned(iv)?);
				}
				self.finish_list_construct(&shape, quote!(vec![$(for t in toks join(, ) => $t)]))
			}
			ConstructKind::ListExpr(e) => {
				let v = self.emit_expr(e)?;
				let owned = self.as_owned(v)?;
				self.finish_list_construct(&shape, owned)
			}
		};
		let tokens = self.wrap_nominal(ty, inner);
		Ok(Val {
			tokens,
			ty: IrType::Pds(ty),
			is_ref: false,
		})
	}

	fn finish_list_construct(&self, shape: &DataShape, vec_tok: rust::Tokens) -> rust::Tokens {
		match shape {
			DataShape::FixedArray { len, boxed, .. } => {
				if *boxed {
					quote!(($vec_tok).into_boxed_slice().try_into().ok().expect("exact length"))
				} else {
					quote!(<[_; $(len.to_string())]>::try_from($vec_tok).ok().expect("exact length"))
				}
			}
			DataShape::Map { .. } => {
				let btree = rust::import("std::collections", "BTreeMap");
				quote!(($vec_tok).into_iter().collect::<$btree<_, _>>())
			}
			_ => vec_tok,
		}
	}

	fn wrap_nominal(&self, ty: TypeId, inner: rust::Tokens) -> rust::Tokens {
		if ty.is_valid() && self.ctx.core.types[ty].nominal {
			let nty = self.ctx.core.names.ty(ty);
			quote!($nty($inner))
		} else {
			inner
		}
	}

	fn unwrap_nominal_val(&self, v: Val) -> Val {
		let IrType::Pds(id) = v.ty else {
			return v;
		};
		if !id.is_valid() || !self.ctx.core.types[id].nominal {
			return v;
		}
		let TypeKind::Alias(target) = &self.ctx.core.types[id].kind else {
			return v;
		};
		let t = rust_recv(v.tokens);
		let next = Val {
			tokens: if v.is_ref {
				quote!(&$t.0)
			} else {
				quote!($t.0)
			},
			ty: IrType::Pds(target.target),
			is_ref: v.is_ref,
		};
		self.unwrap_nominal_val(next)
	}

	fn coerce_rust_val(&self, v: Val, target_ty: TypeId) -> Result<Val> {
		if !target_ty.is_valid() {
			return Ok(v);
		}
		if let IrType::Pds(src_ty) = v.ty
			&& src_ty == target_ty
		{
			return Ok(v);
		}
		let src_is_nom = matches!(v.ty, IrType::Pds(s) if s.is_valid() && self.ctx.core.types[s].nominal);
		let dst_is_nom = self.ctx.core.types[target_ty].nominal;
		if src_is_nom && !dst_is_nom {
			return self.coerce_rust_val(self.unwrap_nominal_val(v), target_ty);
		}
		if !src_is_nom && dst_is_nom {
			let TypeKind::Alias(inner) = &self.ctx.core.types[target_ty].kind else {
				return Ok(v);
			};
			let coerced = self.coerce_rust_val(v, inner.target)?;
			let owned = self.as_owned(coerced)?;
			let nty = self.ctx.core.names.ty(target_ty);
			return Ok(Val {
				tokens: quote!($nty($owned)),
				ty: IrType::Pds(target_ty),
				is_ref: false,
			});
		}
		// Scalar cast if integer/float width differs (e.g. `u8` passed to `u16` arg).
		let dst_scalar = scalar_of(self.ctx.core.types, self.unwrap_transparent(target_ty));
		if let Some(ds) = dst_scalar
			&& ds.is_number()
		{
			if let Some(dst_ri) = RustInt::from_scalar(ds)
				&& Self::val_rust_int(&v).is_some()
			{
				let tok = self.cast_val_to_int(v, dst_ri)?;
				return Ok(Val {
					tokens: tok,
					ty: IrType::Pds(target_ty),
					is_ref: false,
				});
			}
			let src_scalar = match v.ty {
				IrType::Pds(s) if s.is_valid() => {
					scalar_of(self.ctx.core.types, self.unwrap_transparent(s))
				}
				IrType::Int(_) => Some(Scalar::I64),
				IrType::Float(FloatTy::F32) => Some(Scalar::F32),
				IrType::Float(FloatTy::F64) => Some(Scalar::F64),
				_ => None,
			};
			if let Some(ss) = src_scalar
				&& ss.is_number()
				&& ds != ss
			{
				let owned = rust_atom(self.as_owned(v)?);
				let rty = self.ctx.core.names.ty(target_ty);
				return Ok(Val {
					tokens: quote!($owned as $rty),
					ty: IrType::Pds(target_ty),
					is_ref: false,
				});
			}
		}
		Ok(v)
	}

	fn emit_negated_bool(&mut self, expr: &IrExpr) -> Result<rust::Tokens> {
		match expr {
			IrExpr::Not(inner) => {
				let c = self.emit_expr(inner)?;
				self.as_owned(c)
			}
			IrExpr::IntCmp { op, lhs, rhs } => {
				let neg = IrExpr::IntCmp {
					op: negate_cmp(*op),
					lhs: lhs.clone(),
					rhs: rhs.clone(),
				};
				let c = self.emit_expr(&neg)?;
				self.as_owned(c)
			}
			IrExpr::IsSome(inner) => {
				let (r, _) = self.emit_recv(inner)?;
				Ok(quote!($r.is_none()))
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
					let cb = self.as_owned(c)?;
					Ok(quote!(!$(rust_atom(cb))))
				}
			}
			_ => {
				let c = self.emit_expr(expr)?;
				let cb = self.as_owned(c)?;
				Ok(quote!(!$(rust_atom(cb))))
			}
		}
	}

	fn bytes_len_in_size(&self, v: Val) -> Result<rust::Tokens> {
		match &v.ty {
			IrType::Bytes | IrType::Bits => self.as_owned(v),
			_ => {
				let r = rust_recv(v.tokens);
				Ok(quote!($r.len()))
			}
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

fn const_int_of(expr: &IrExpr) -> Option<i128> {
	match expr {
		IrExpr::Const(IrConst::Int(n)) => Some(*n),
		IrExpr::Const(IrConst::Pds(cv)) => cv.unwrap_transparent().as_int(),
		IrExpr::AsInt(inner) | IrExpr::Unwrap(inner) => const_int_of(inner),
		_ => None,
	}
}

fn rust_block(body: rust::Tokens) -> rust::Tokens {
	crate::generator::layout::block(vec![body])
}

fn rust_variant_name(ctx: &RustCodecCx, owner: TypeId, v: &EnumVariantShape) -> String {
	match v.rust_name {
		Some(raw) => raw.to_owned(),
		None => ctx.core.names.variant(owner, v.name.as_str()),
	}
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

fn scalar_byte_width(s: Scalar) -> Result<usize> {
	Ok(match s {
		Scalar::I8 | Scalar::U8 | Scalar::Bool => 1,
		Scalar::I16 | Scalar::U16 => 2,
		Scalar::I32 | Scalar::U32 | Scalar::F32 => 4,
		Scalar::I64 | Scalar::U64 | Scalar::F64 => 8,
		other => bail!("no fixed byte width for {other:?}"),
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

fn collect_multi_use_vars(root: &Block) -> BTreeSet<VarId> {
	struct Counter {
		counts: BTreeMap<VarId, usize>,
		in_loop_depth: usize,
		decl_depth: BTreeMap<VarId, usize>,
		multi: BTreeSet<VarId>,
	}
	impl IrVisitor for Counter {
		fn visit_stmt(&mut self, stmt: &Stmt) {
			match stmt {
				Stmt::Let { var, op, .. } => {
					self.visit_op(op);
					self.decl_depth.insert(*var, self.in_loop_depth);
				}
				Stmt::LetMut { var, init, .. } => {
					self.visit_expr(init);
					self.decl_depth.insert(*var, self.in_loop_depth);
				}
				Stmt::Assign { var, val } => {
					// `x = ListPush { list: Var(x), item }` lowers to `x.push(item)`, which doesn't move `x`.
					if let IrExpr::ListPush { list, item } = val
						&& matches!(list.as_ref(), IrExpr::Var(v) if *v == *var)
					{
						self.visit_expr(item);
						return;
					}
					self.visit_expr(val);
				}
				_ => walk_stmt(self, stmt),
			}
		}
		fn visit_op(&mut self, op: &Op) {
			match op {
				Op::ForEach {
					list,
					item,
					index,
					body,
					..
				} => {
					self.visit_expr(list);
					self.in_loop_depth += 1;
					self.decl_depth.insert(*item, self.in_loop_depth);
					self.decl_depth.insert(*index, self.in_loop_depth);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::Repeat { count, index, body } => {
					self.visit_expr(count);
					self.in_loop_depth += 1;
					self.decl_depth.insert(*index, self.in_loop_depth);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::While { cond, body } => {
					self.in_loop_depth += 1;
					self.visit_expr(cond);
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::Loop { body } => {
					self.in_loop_depth += 1;
					self.visit_block(body);
					self.in_loop_depth -= 1;
				}
				Op::PeekAndConsume { rest_var, body } => {
					self.decl_depth.insert(*rest_var, self.in_loop_depth);
					self.visit_block(body);
				}
				_ => walk_op(self, op),
			}
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			match expr {
				IrExpr::Var(v) => {
					let c = self.counts.entry(*v).or_insert(0);
					*c += 1;
					if *c >= 2
						|| self
							.decl_depth
							.get(v)
							.is_some_and(|&d| d < self.in_loop_depth)
					{
						self.multi.insert(*v);
					}
				}
				IrExpr::LetExpr { var, val, body, .. } => {
					self.visit_expr(val);
					self.decl_depth.insert(*var, self.in_loop_depth);
					self.visit_expr(body);
				}
				_ => walk_expr(self, expr),
			}
		}
	}
	let mut c = Counter {
		counts: BTreeMap::new(),
		in_loop_depth: 0,
		decl_depth: BTreeMap::new(),
		multi: BTreeSet::new(),
	};
	root.accept(&mut c);
	c.multi
}
