use std::fmt;
use std::sync::Arc;

use anyhow::Result;
use genco::lang::rust;
use pds_bits_runtime::BitVec;

use crate::ast::{BinOp, Ident};
use crate::codec::range::IntRange;
use crate::hir::TypeId;
use crate::lang::Lean;
use crate::mir;
use crate::specializer::expr::Elaborator;
use crate::specializer::{Scalar, Wire};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Endian {
	Be,
	Le,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitPattern {
	pub bits: BitVec,
	pub lh: bool,
}

impl BitPattern {
	pub fn new(bits: BitVec, lh: bool) -> Self {
		Self { bits, lh }
	}
	pub fn len(&self) -> usize {
		self.bits.len()
	}
	pub fn is_empty(&self) -> bool {
		self.bits.is_empty()
	}
	pub fn shown(&self) -> String {
		let (zero, one) = if self.lh { ('L', 'H') } else { ('0', '1') };
		self.bits
			.iter()
			.map(|b| if b { one } else { zero })
			.collect()
	}
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatTy {
	F32,
	F64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrType {
	Pds(TypeId),
	Int(IntRange),
	Float(FloatTy),
	Bool,
	Bytes,
	Bits,
	String,
	List(Box<IrType>),
	Option(Box<IrType>),
	Tuple(Vec<IrType>),
	Unit,
}

impl IrType {
	pub const INT: Self = Self::Int(IntRange::I128);
	pub const U8: Self = Self::Int(IntRange::U8);
	pub const U16: Self = Self::Int(IntRange::U16);
	pub const U32: Self = Self::Int(IntRange::U32);
	pub const U64: Self = Self::Int(IntRange::U64);
	pub const F32: Self = Self::Float(FloatTy::F32);
	pub const F64: Self = Self::Float(FloatTy::F64);

	pub const fn int(range: IntRange) -> Self {
		Self::Int(range)
	}
}

#[derive(Debug, Clone)]
pub enum IrConst {
	Int(i128),
	Float(f64),
	Bool(bool),
	Bytes(Vec<u8>),
	Bits(BitVec),
	String(String),
	Discriminant(Ident),
	None(IrType),
	EmptyList(IrType),
	Unit,
	Pds(mir::ConstVal),
}

#[derive(Debug, Clone)]
pub enum ConstructKind {
	Literal(Box<IrExpr>),
	Wrap(Box<IrExpr>),
	Record(Vec<(Ident, IrExpr)>),
	/// Build `Construction::Record` from `(Ident, Option<Pds>)` entries, omitting `None`.
	SparseRecord(Vec<(Ident, IrExpr)>),
	Variant(Ident, Vec<IrExpr>),
	List(Vec<IrExpr>),
	/// Build `Construction::List` from a dynamic `IrVal::List`.
	ListExpr(Box<IrExpr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntBinOp {
	Add,
	Sub,
	Mul,
	Div,
	Rem,
	NextMultipleOf,
	DivCeil,
	BitAnd,
	BitOr,
	BitXor,
	Shl,
	Shr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
	Eq,
	Ne,
	Lt,
	Le,
	Gt,
	Ge,
}

impl CmpOp {
	pub fn from_binop(op: BinOp) -> Option<Self> {
		Some(match op {
			BinOp::Eq => Self::Eq,
			BinOp::Ne => Self::Ne,
			BinOp::Lt => Self::Lt,
			BinOp::Le => Self::Le,
			BinOp::Gt => Self::Gt,
			BinOp::Ge => Self::Ge,
			_ => return None,
		})
	}
	pub fn eval_ord(self, ord: std::cmp::Ordering) -> bool {
		use std::cmp::Ordering::*;
		match self {
			Self::Eq => ord == Equal,
			Self::Ne => ord != Equal,
			Self::Lt => ord == Less,
			Self::Le => ord != Greater,
			Self::Gt => ord == Greater,
			Self::Ge => ord != Less,
		}
	}
}

#[derive(Debug, Clone)]
pub enum IrExpr {
	Var(VarId),
	Param(Ident),
	SelfVal,
	Const(IrConst),

	/// Construct a typed PDS value (`Expr::Construct(ty, ...)`).
	Construct {
		ty: TypeId,
		kind: ConstructKind,
	},
	/// Build a typed PDS numeric/bool scalar from an `Int`.
	Number {
		ty: TypeId,
		val: Box<IrExpr>,
	},
	/// Build a typed PDS float scalar from a `Float`.
	FloatVal {
		ty: TypeId,
		val: Box<IrExpr>,
	},
	/// Build a typed PDS string scalar from a `String`.
	StringVal {
		ty: TypeId,
		val: Box<IrExpr>,
	},
	/// Build a typed PDS bytes scalar from `Bytes`.
	BytesVal {
		ty: TypeId,
		val: Box<IrExpr>,
	},
	/// Build a typed PDS bool scalar from `Bool`.
	BoolVal {
		ty: TypeId,
		val: Box<IrExpr>,
	},
	/// Extract stored field from a PDS `Record` value.
	RecordField {
		base: Box<IrExpr>,
		field: Ident,
	},
	/// Extract optional stored field from a sparse PDS `Record` value (`Option<Pds>`).
	OptRecordField {
		base: Box<IrExpr>,
		field: Ident,
	},
	/// Invoke a named virtual/derived field on a type (e.g. `Union::@tag`),
	/// carrying its lowered body for direct evaluation while proof emitters
	/// can refer to the type's named helper definition.
	VirtualCall {
		ty: TypeId,
		name: Ident,
		base: Box<IrExpr>,
		body: Box<IrExpr>,
	},
	/// Extract inner value from a PDS `Wrap` value.
	Unwrap(Box<IrExpr>),
	/// Extract raw integer value (`Int`) from a PDS scalar/const value.
	AsInt(Box<IrExpr>),
	/// Extract raw float value (`Float`) from a PDS scalar/const value.
	AsFloat(Box<IrExpr>),
	/// Extract raw bool value (`Bool`) from a PDS scalar/const value.
	AsBool(Box<IrExpr>),
	/// Extract raw bytes (`Bytes`) from a PDS bytes/string value.
	AsBytes(Box<IrExpr>),
	/// Extract raw string (`String`) from a PDS string value.
	AsString(Box<IrExpr>),
	/// Extract raw list (`List<Pds>`) from a PDS `Construction::List` or `Expr::List`.
	AsList(Box<IrExpr>),
	/// Wrap an integer according to a `Scalar` bit width and signedness.
	WrapScalar {
		val: Box<IrExpr>,
		scalar: Scalar,
	},
	/// Re-tag or coerce a PDS value to a target `TypeId` (e.g. nominal alias / scalar coercion).
	Coerce {
		val: Box<IrExpr>,
		ty: TypeId,
	},
	/// Float arithmetic (`Add`/`Sub`/`Mul`/`Div`) on `Float` values.
	FloatBin {
		op: BinOp,
		lhs: Box<IrExpr>,
		rhs: Box<IrExpr>,
	},
	/// Float comparison on `Float` values.
	FloatCmp {
		op: CmpOp,
		lhs: Box<IrExpr>,
		rhs: Box<IrExpr>,
	},
	/// Float -> Int truncation (`f.trunc() as i128`).
	FloatToInt(Box<IrExpr>),
	/// Int -> Float conversion (`n as f64`).
	IntToFloat(Box<IrExpr>),
	/// Integer arithmetic & bitwise ops on `Int`.
	IntBin {
		op: IntBinOp,
		lhs: Box<IrExpr>,
		rhs: Box<IrExpr>,
	},
	/// Negation (`-x`) on `Int`.
	IntNeg(Box<IrExpr>),
	/// Sign-extend an unsigned `bits`-wide bit pattern in `Int` to signed `Int`.
	SignExtend {
		val: Box<IrExpr>,
		bits: u32,
	},
	/// Mask low `bits` of `Int` (`(val as u128) & ((1 << bits) - 1)`).
	MaskBits {
		val: Box<IrExpr>,
		bits: u32,
	},
	/// Integer comparison on `Int`.
	IntCmp {
		op: CmpOp,
		lhs: Box<IrExpr>,
		rhs: Box<IrExpr>,
	},
	/// Structural value equality (`const_eq` for PDS values, value eq for primitives).
	Eq(Box<IrExpr>, Box<IrExpr>),
	/// Boolean logic.
	And(Box<IrExpr>, Box<IrExpr>),
	Or(Box<IrExpr>, Box<IrExpr>),
	Not(Box<IrExpr>),
	/// Pure conditional expression (for pure MIR lowering like `Match` or `VirtualField`).
	Cond {
		cond: Box<IrExpr>,
		then_val: Box<IrExpr>,
		else_val: Box<IrExpr>,
	},
	/// Pure pattern match expression (for lowered `mir::Expr::Match` & `Union::@tag`).
	MatchExpr {
		scrutinee: Box<IrExpr>,
		arms: Vec<(IrPattern, IrExpr)>,
	},
	/// Pure `let` expression for sharing subexpressions inside pure `IrExpr`.
	LetExpr {
		var: VarId,
		ty: IrType,
		val: Box<IrExpr>,
		body: Box<IrExpr>,
	},

	// Collections, bytes, bits, options, tuples
	Len(Box<IrExpr>),
	Index {
		target: Box<IrExpr>,
		index: Box<IrExpr>,
	},
	Slice {
		target: Box<IrExpr>,
		start: Box<IrExpr>,
		end: Box<IrExpr>,
	},
	Concat(Box<IrExpr>, Box<IrExpr>),
	StartsWith {
		bytes: Box<IrExpr>,
		prefix: Box<IrExpr>,
	},
	AnyNonZero(Box<IrExpr>),
	/// True if any byte `b` in `bytes` has `(b & mask) != 0`.
	AnyMaskedNonZero {
		bytes: Box<IrExpr>,
		mask: u8,
	},
	/// Return `bytes` with byte at `index` replaced by `val` (`u8`).
	WithByteAt {
		bytes: Box<IrExpr>,
		index: Box<IrExpr>,
		val: Box<IrExpr>,
	},
	/// Lexicographic byte comparison (`a > b`, `a < b`, etc.).
	BytesCmp {
		op: CmpOp,
		lhs: Box<IrExpr>,
		rhs: Box<IrExpr>,
	},
	/// Build a byte buffer of `len` zero bytes.
	ZeroBytes(Box<IrExpr>),
	/// Build a `List` from elements.
	MakeList {
		elem_ty: IrType,
		items: Vec<IrExpr>,
	},
	/// Append an item to a `List`, returning the new list.
	ListPush {
		list: Box<IrExpr>,
		item: Box<IrExpr>,
	},
	/// Check whether a `List` contains an item (by structural equality).
	ListContains {
		list: Box<IrExpr>,
		item: Box<IrExpr>,
	},
	/// Build a `Tuple`.
	Tuple(Vec<IrExpr>),
	/// Project element `index` of a `Tuple`.
	TupleGet {
		tuple: Box<IrExpr>,
		index: usize,
	},
	/// Wrap in `Option::Some`.
	Some(Box<IrExpr>),
	/// Check if `Option` is `Some`.
	IsSome(Box<IrExpr>),
	/// Unwrap `Option` or evaluate `default`.
	UnwrapOr {
		opt: Box<IrExpr>,
		default: Box<IrExpr>,
	},
	/// Pure `String -> Bytes` (UTF-8 bytes).
	Utf8Encode(Box<IrExpr>),
	/// Convert `Bits` to `Bytes` (trailing 0-padded to octet boundary).
	BitsToBytes(Box<IrExpr>),
	/// Convert `Bytes` to `Bits` (`bytes.len() * 8` bits).
	BytesToBits(Box<IrExpr>),
	/// Construct a `List` value from a PDS `Construction::List` or wrap a `List<Pds>` into `Expr::List`.
	PdsList(Box<IrExpr>),
}

#[derive(Debug, Clone)]
pub enum IrPattern {
	Wildcard,
	Bind(VarId, IrType),
	At(VarId, IrType, Box<IrPattern>),
	Const(IrConst),
	/// Structural equality against an evaluated PDS expression (for `mir::Pattern::Lit`).
	Lit(Box<IrExpr>),
	Variant {
		name: Ident,
		payloads: Vec<IrPattern>,
	},
	Wrap(Box<IrPattern>),
	Record {
		fields: Vec<(Ident, IrPattern)>,
	},
	Some(Box<IrPattern>),
	None,
}

#[derive(Debug, Clone)]
pub struct Block {
	pub stmts: Vec<Stmt>,
	pub ret: IrExpr,
}

impl Block {
	pub fn empty() -> Self {
		Self {
			stmts: Vec::new(),
			ret: IrExpr::Const(IrConst::Unit),
		}
	}
	pub fn ret(expr: IrExpr) -> Self {
		Self {
			stmts: Vec::new(),
			ret: expr,
		}
	}
}

#[derive(Debug, Clone)]
pub enum Stmt {
	Let {
		var: VarId,
		name: String,
		ty: IrType,
		op: Op,
	},
	LetMut {
		var: VarId,
		name: String,
		ty: IrType,
		init: IrExpr,
	},
	Assign {
		var: VarId,
		val: IrExpr,
	},
	/// Execute an `Op` for its side effects, discarding its result.
	Do(Op),
	/// Exit the innermost `Loop` or `While` with a value.
	Break(IrExpr),
	/// Jump to the next iteration of the innermost `Loop` or `While`.
	Continue,
}

#[derive(Debug, Clone)]
pub enum CodecError {
	/// A runtime error (e.g. `NotEnoughData`, `ExceedsFixedSize`, `InvalidLength`,
	/// `InvalidUtf8`, `NoArmMatched`, `IntegerOverflow`, `UnsortedSet`, `UnknownEnumValue`).
	Runtime {
		name: &'static str,
		fields: Vec<(&'static str, IrExpr)>,
		context: Option<String>,
	},
	/// A schema-declared error listed in `throws` (or thrown by `generic::Throw`).
	Thrown {
		ty: TypeId,
		/// Either an already-constructed PDS error value (`value: Some(...)`),
		/// or `None` to construct a unit error record `()`.
		value: Option<Box<IrExpr>>,
		context: Option<String>,
	},
	/// Virtual field decoded from wire disagrees with its computed value source.
	VirtualFieldMismatch {
		field: Ident,
		got: Box<IrExpr>,
		expected: Box<IrExpr>,
	},
	/// A plain validation or unsupported-operation message.
	Message(String),
}

impl CodecError {
	pub fn runtime(name: &'static str) -> Self {
		Self::Runtime {
			name,
			fields: Vec::new(),
			context: None,
		}
	}
	pub fn runtime_ctx(name: &'static str, context: impl Into<String>) -> Self {
		Self::Runtime {
			name,
			fields: Vec::new(),
			context: Some(context.into()),
		}
	}
	pub fn thrown_unit(ty: TypeId) -> Self {
		Self::Thrown {
			ty,
			value: None,
			context: None,
		}
	}
	pub fn thrown_value(ty: TypeId, value: IrExpr) -> Self {
		Self::Thrown {
			ty,
			value: Some(Box::new(value)),
			context: None,
		}
	}
	pub fn message(msg: impl Into<String>) -> Self {
		Self::Message(msg.into())
	}
}

/// Extension hook for codec-specific runtime operations (used by `pds2-specializer-asn1`
/// for `pds_bytes_runtime::asn1` TLV/DER/BER helpers).
pub trait ExternCodecOp: fmt::Debug + Send + Sync {
	fn name(&self) -> &'static str;
	fn eval(
		&self,
		elab: &Elaborator,
		io: &mut super::eval::WireIo<'_, '_>,
		args: &[super::eval::IrVal],
	) -> Result<super::eval::IrVal>;
	/// The Rust expression of this operation on the input or output `io`.
	fn emit_rust(&self, _io: &str, _args: &[rust::Tokens]) -> Result<rust::Tokens> {
		anyhow::bail!("extern codec op `{}` has no Rust form", self.name())
	}
	/// If the first item of the value numbers one of many alternatives: what is matched instead,
	/// the second item, and the Rust pattern of every alternative.
	fn rust_arms(&self, _io: &str) -> Option<(rust::Tokens, Vec<rust::Tokens>)> {
		None
	}
	fn emit_lean(&self, _args: &[genco::Tokens<Lean>]) -> Result<genco::Tokens<Lean>> {
		anyhow::bail!("extern codec op `{}` is not modelled in Lean", self.name())
	}
}

#[derive(Debug, Clone)]
pub enum Op {
	// Pure evaluation
	Eval(IrExpr),

	// Control flow
	If {
		cond: IrExpr,
		then_blk: Block,
		else_blk: Block,
	},
	Match {
		scrutinee: IrExpr,
		arms: Vec<(IrPattern, Block)>,
	},
	ForEach {
		list: IrExpr,
		item: VarId,
		item_name: String,
		item_ty: IrType,
		index: VarId,
		body: Block,
	},
	Repeat {
		count: IrExpr,
		index: VarId,
		body: Block,
	},
	While {
		cond: IrExpr,
		body: Block,
	},
	Loop {
		body: Block,
	},

	// Errors & diagnostics
	Fail(CodecError),
	Guard {
		cond: IrExpr,
		err: CodecError,
	},
	/// Run `body`; if it fails with runtime error `match_runtime`, replace with `new_err`.
	MapErr {
		body: Block,
		match_runtime: &'static str,
		new_err: CodecError,
	},
	/// Attach context string to any error raised by `body`.
	WithContext {
		label: String,
		body: Block,
	},
	/// Record a skipped unknown field in interpreter telemetry (no-op in Lean).
	NoteSkip(String),
	/// Fails unless `part` alone is read as a `ty`, which may lack required fields: another part
	/// may have them, or the value may be dropped. `missing` is the error thrown for those.
	CheckPart {
		ty: TypeId,
		codec: &'static str,
		args: Vec<(Ident, IrExpr)>,
		part: IrExpr,
		missing: Option<TypeId>,
	},

	// Modular cross-type calls
	CallEncode {
		ty: TypeId,
		codec: &'static str,
		val: IrExpr,
		args: Vec<(Ident, IrExpr)>,
	},
	CallDecode {
		/// Resolved target `TypeId` whose codec is invoked.
		ty: TypeId,
		/// Optional nominal alias `TypeId` to re-wrap the decoded value.
		nominal: Option<TypeId>,
		codec: &'static str,
		args: Vec<(Ident, IrExpr)>,
	},

	// Shared framing & buffer ops (work on both Wire::Bytes and Wire::Bits)
	Remaining,
	SubInput {
		len: IrExpr,
		body: Block,
	},
	/// Run an encode `body` targeting `wire` into a fresh buffer, returning `Bytes` or `Bits`.
	CaptureEncode {
		wire: Wire,
		body: Block,
	},
	/// Run a decode `body` against a fresh `Bytes` or `Bits` buffer, returning `(result, consumed_len)`.
	DecodeFrom {
		wire: Wire,
		buf: IrExpr,
		body: Block,
	},
	/// Run an encode `body` on the current output, returning how many bytes/bits it wrote.
	MeasureWriteLen {
		body: Block,
	},
	/// Run a decode `body` against the current input, returning `(result, consumed_buf)`.
	MeasureRead {
		body: Block,
	},
	/// Run a decode `body` returning `(commit: Bool, val)`. If `commit` is false, rewinds input.
	TryCommit {
		body: Block,
	},
	/// Pass remaining input (`Bytes` or `Bits`) to `body`, which returns `(val, consume_units)`.
	/// Advances the outer input by `consume_units` and returns `val`.
	PeekAndConsume {
		rest_var: VarId,
		body: Block,
	},

	// Wire::Bytes primitives
	WriteBytes(IrExpr),
	ReadBytes(IrExpr),
	ReadRestBytes,
	WriteFixed {
		scalar: Scalar,
		endian: Endian,
		val: IrExpr,
	},
	ReadFixed {
		scalar: Scalar,
		endian: Endian,
	},
	/// Validate and decode UTF-8 bytes into `String`, failing with `InvalidUtf8`.
	Utf8Decode(IrExpr),

	// Wire::Bits primitives
	WriteBits {
		val: IrExpr,
		count: IrExpr,
	},
	ReadBits(IrExpr),
	WriteZeroBits(IrExpr),
	SkipBits(IrExpr),
	ReadRestBits,
	WriteBitPattern(BitPattern),
	ChooseBitPattern(Vec<BitPattern>),
	/// CSN.1 `0x2B` padding to next octet boundary (`extra_bits: None`) or `n` extra bits (`Some(n)`).
	WriteCsn1Padding {
		extra_bits: Option<IrExpr>,
	},

	// Extension point (used by ASN.1 DER/BER)
	Extern {
		op: Arc<dyn ExternCodecOp>,
		args: Vec<IrExpr>,
	},
}

#[derive(Debug, Clone)]
pub struct CodecIr {
	pub wire: Wire,
	pub params: Vec<(Ident, TypeId)>,
	pub encode: Block,
	pub decode: Block,
}

pub trait IrVisitor {
	fn visit_expr(&mut self, expr: &IrExpr) {
		walk_expr(self, expr);
	}
	fn visit_pattern(&mut self, pat: &IrPattern) {
		walk_pattern(self, pat);
	}
	fn visit_block(&mut self, blk: &Block) {
		walk_block(self, blk);
	}
	fn visit_stmt(&mut self, stmt: &Stmt) {
		walk_stmt(self, stmt);
	}
	fn visit_op(&mut self, op: &Op) {
		walk_op(self, op);
	}
	fn visit_error(&mut self, err: &CodecError) {
		walk_error(self, err);
	}
}

impl IrExpr {
	pub fn accept<V: IrVisitor + ?Sized>(&self, v: &mut V) {
		v.visit_expr(self);
	}
}

impl Block {
	pub fn accept<V: IrVisitor + ?Sized>(&self, v: &mut V) {
		v.visit_block(self);
	}
}

pub fn walk_expr<V: IrVisitor + ?Sized>(v: &mut V, expr: &IrExpr) {
	match expr {
		IrExpr::Var(_) | IrExpr::Param(_) | IrExpr::SelfVal | IrExpr::Const(_) => {}
		IrExpr::Construct { kind, .. } => match kind {
			ConstructKind::Literal(e) | ConstructKind::Wrap(e) | ConstructKind::ListExpr(e) => {
				v.visit_expr(e);
			}
			ConstructKind::Variant(_, items) | ConstructKind::List(items) => {
				for e in items {
					v.visit_expr(e);
				}
			}
			ConstructKind::Record(fields) | ConstructKind::SparseRecord(fields) => {
				for (_, e) in fields {
					v.visit_expr(e);
				}
			}
		},
		IrExpr::Number { val: e, .. }
		| IrExpr::FloatVal { val: e, .. }
		| IrExpr::StringVal { val: e, .. }
		| IrExpr::BytesVal { val: e, .. }
		| IrExpr::BoolVal { val: e, .. }
		| IrExpr::RecordField { base: e, .. }
		| IrExpr::OptRecordField { base: e, .. }
		| IrExpr::Unwrap(e)
		| IrExpr::AsInt(e)
		| IrExpr::AsFloat(e)
		| IrExpr::AsBool(e)
		| IrExpr::AsBytes(e)
		| IrExpr::AsString(e)
		| IrExpr::AsList(e)
		| IrExpr::WrapScalar { val: e, .. }
		| IrExpr::Coerce { val: e, .. }
		| IrExpr::FloatToInt(e)
		| IrExpr::IntToFloat(e)
		| IrExpr::IntNeg(e)
		| IrExpr::SignExtend { val: e, .. }
		| IrExpr::MaskBits { val: e, .. }
		| IrExpr::Not(e)
		| IrExpr::Len(e)
		| IrExpr::AnyNonZero(e)
		| IrExpr::AnyMaskedNonZero { bytes: e, .. }
		| IrExpr::ZeroBytes(e)
		| IrExpr::TupleGet { tuple: e, .. }
		| IrExpr::Some(e)
		| IrExpr::IsSome(e)
		| IrExpr::Utf8Encode(e)
		| IrExpr::BitsToBytes(e)
		| IrExpr::BytesToBits(e)
		| IrExpr::PdsList(e) => v.visit_expr(e),
		IrExpr::VirtualCall { base, body, .. } => {
			v.visit_expr(base);
			v.visit_expr(body);
		}
		IrExpr::FloatBin { lhs: a, rhs: b, .. }
		| IrExpr::FloatCmp { lhs: a, rhs: b, .. }
		| IrExpr::IntBin { lhs: a, rhs: b, .. }
		| IrExpr::IntCmp { lhs: a, rhs: b, .. }
		| IrExpr::BytesCmp { lhs: a, rhs: b, .. }
		| IrExpr::Eq(a, b)
		| IrExpr::And(a, b)
		| IrExpr::Or(a, b)
		| IrExpr::Index {
			target: a,
			index: b,
		}
		| IrExpr::Concat(a, b)
		| IrExpr::StartsWith {
			bytes: a,
			prefix: b,
		}
		| IrExpr::ListPush { list: a, item: b }
		| IrExpr::ListContains { list: a, item: b }
		| IrExpr::UnwrapOr { opt: a, default: b }
		| IrExpr::LetExpr {
			val: a, body: b, ..
		} => {
			v.visit_expr(a);
			v.visit_expr(b);
		}
		IrExpr::Cond {
			cond: a,
			then_val: b,
			else_val: c,
		}
		| IrExpr::Slice {
			target: a,
			start: b,
			end: c,
		}
		| IrExpr::WithByteAt {
			bytes: a,
			index: b,
			val: c,
		} => {
			v.visit_expr(a);
			v.visit_expr(b);
			v.visit_expr(c);
		}
		IrExpr::MatchExpr { scrutinee, arms } => {
			v.visit_expr(scrutinee);
			for (pat, rhs) in arms {
				v.visit_pattern(pat);
				v.visit_expr(rhs);
			}
		}
		IrExpr::MakeList { items, .. } | IrExpr::Tuple(items) => {
			for e in items {
				v.visit_expr(e);
			}
		}
	}
}

pub fn walk_pattern<V: IrVisitor + ?Sized>(v: &mut V, pat: &IrPattern) {
	match pat {
		IrPattern::Wildcard | IrPattern::Bind(..) | IrPattern::Const(_) | IrPattern::None => {}
		IrPattern::At(_, _, inner) | IrPattern::Wrap(inner) | IrPattern::Some(inner) => {
			v.visit_pattern(inner);
		}
		IrPattern::Lit(e) => v.visit_expr(e),
		IrPattern::Variant { payloads, .. } => {
			for p in payloads {
				v.visit_pattern(p);
			}
		}
		IrPattern::Record { fields } => {
			for (_, p) in fields {
				v.visit_pattern(p);
			}
		}
	}
}

pub fn walk_block<V: IrVisitor + ?Sized>(v: &mut V, blk: &Block) {
	for stmt in &blk.stmts {
		v.visit_stmt(stmt);
	}
	v.visit_expr(&blk.ret);
}

pub fn walk_stmt<V: IrVisitor + ?Sized>(v: &mut V, stmt: &Stmt) {
	match stmt {
		Stmt::Let { op, .. } | Stmt::Do(op) => v.visit_op(op),
		Stmt::LetMut { init, .. } => v.visit_expr(init),
		Stmt::Assign { val, .. } | Stmt::Break(val) => v.visit_expr(val),
		Stmt::Continue => {}
	}
}

pub fn walk_error<V: IrVisitor + ?Sized>(v: &mut V, err: &CodecError) {
	match err {
		CodecError::Runtime { fields, .. } => {
			for (_, e) in fields {
				v.visit_expr(e);
			}
		}
		CodecError::Thrown { value, .. } => {
			if let Some(e) = value {
				v.visit_expr(e);
			}
		}
		CodecError::VirtualFieldMismatch { got, expected, .. } => {
			v.visit_expr(got);
			v.visit_expr(expected);
		}
		CodecError::Message(_) => {}
	}
}

pub fn walk_op<V: IrVisitor + ?Sized>(v: &mut V, op: &Op) {
	match op {
		Op::Eval(e)
		| Op::WriteBytes(e)
		| Op::ReadBytes(e)
		| Op::Utf8Decode(e)
		| Op::ReadBits(e)
		| Op::WriteZeroBits(e)
		| Op::SkipBits(e)
		| Op::WriteFixed { val: e, .. } => v.visit_expr(e),
		Op::WriteBits { val, count } => {
			v.visit_expr(val);
			v.visit_expr(count);
		}
		Op::WriteCsn1Padding { extra_bits } => {
			if let Some(e) = extra_bits {
				v.visit_expr(e);
			}
		}
		Op::If {
			cond,
			then_blk,
			else_blk,
		} => {
			v.visit_expr(cond);
			v.visit_block(then_blk);
			v.visit_block(else_blk);
		}
		Op::Match { scrutinee, arms } => {
			v.visit_expr(scrutinee);
			for (pat, blk) in arms {
				v.visit_pattern(pat);
				v.visit_block(blk);
			}
		}
		Op::ForEach { list, body, .. } => {
			v.visit_expr(list);
			v.visit_block(body);
		}
		Op::Repeat { count, body, .. } => {
			v.visit_expr(count);
			v.visit_block(body);
		}
		Op::While { cond, body } => {
			v.visit_expr(cond);
			v.visit_block(body);
		}
		Op::Loop { body }
		| Op::WithContext { body, .. }
		| Op::CaptureEncode { body, .. }
		| Op::MeasureWriteLen { body }
		| Op::MeasureRead { body }
		| Op::TryCommit { body }
		| Op::PeekAndConsume { body, .. } => v.visit_block(body),
		Op::SubInput { len, body } => {
			v.visit_expr(len);
			v.visit_block(body);
		}
		Op::DecodeFrom { buf, body, .. } => {
			v.visit_expr(buf);
			v.visit_block(body);
		}
		Op::Fail(err) => v.visit_error(err),
		Op::Guard { cond, err } => {
			v.visit_expr(cond);
			v.visit_error(err);
		}
		Op::MapErr { body, new_err, .. } => {
			v.visit_block(body);
			v.visit_error(new_err);
		}
		Op::CallEncode { val, args, .. } => {
			v.visit_expr(val);
			for (_, e) in args {
				v.visit_expr(e);
			}
		}
		Op::CallDecode { args, .. } => {
			for (_, e) in args {
				v.visit_expr(e);
			}
		}
		Op::CheckPart { args, part, .. } => {
			for (_, e) in args {
				v.visit_expr(e);
			}
			v.visit_expr(part);
		}
		Op::Extern { args, .. } => {
			for e in args {
				v.visit_expr(e);
			}
		}
		Op::NoteSkip(_)
		| Op::Remaining
		| Op::ReadRestBytes
		| Op::ReadFixed { .. }
		| Op::ReadRestBits
		| Op::WriteBitPattern(_)
		| Op::ChooseBitPattern(_) => {}
	}
}
