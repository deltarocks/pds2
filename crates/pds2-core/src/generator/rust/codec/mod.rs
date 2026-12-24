mod estimate;
mod expr;
mod fixed;
mod list;
mod message;
mod op;
mod pat;
mod size;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};
use genco::lang::rust;
use genco::prelude::*;

use heck::ToSnakeCase;

use crate::ast::Ident;
use crate::codec::shape::{field_vars, gathered, marked_vars, nests, only_sizes, shaped, sized};
use crate::codec::{
	CodecIr, Stmt,
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, FloatTy, IntBinOp, IntRange, IrConst, IrExpr, IrType,
	Op, RangeEnv, VarId, collect_multi_use_vars, const_int_of,
};
use crate::generator::layout;
use crate::generator::common::{is_atomic_expr, is_bin_operand, resolve_alias};
use crate::generator::naming::escape;
use crate::generator::rust::ahead;
use crate::hir::TypeId;
use crate::specializer::{CodecCx, RustCodecCx, Scalar, Wire};
use crate::struct_ir::{StructIr, resolve_struct_ir};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
	Encode,
	Decode,
	Size,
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

/// The unsigned integer `bits` are put together in, and its width.
fn packed_int(bits: u32) -> (&'static str, u32) {
	match bits {
		..=8 => ("u8", 8),
		..=16 => ("u16", 16),
		..=32 => ("u32", 32),
		..=64 => ("u64", 64),
		_ => ("u128", 128),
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

struct Function {
	body: rust::Tokens,
	uses_io: bool,
}

/// The parameter of a function for a value, which it may not read.
fn param(body: &rust::Tokens) -> &'static str {
	match tokens_mention_ident(body, "value") {
		true => "value",
		false => "_value",
	}
}

pub fn emit_functions(ctx: &RustCodecCx) -> Result<rust::Tokens> {
	let rt = CodecRuntime::new(ctx.core.elab);
	let raw = rt.lower(ctx.core.id, ctx.codec())?;
	let sir = resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let ir = shaped(&raw, &sir);
	let sized = sized(&ir);

	let (_, poutput, presult) = ctx.io();
	let (poutput, presult) = (&poutput, &presult);
	let this = &ctx.this();
	let func = |body: rust::Tokens, io: &str| Function {
		uses_io: tokens_mention_ident(&body, io),
		body,
	};

	let define = |name: &str, function| ctx.core.names.define(&ctx.func(name), function);
	let nests = nests(&rt, ctx.core.id, ctx.codec());
	let emitter = |mode: Mode, blk: &Block| {
		let mut em = RustEmitter::new(ctx, mode, blk);
		em.nests = nests;
		em
	};
	let ser = if sir.is_never() {
		quote!(match *value {})
	} else {
		emitter(Mode::Encode, &ir.encode).serialize(&ir)?
	};
	let ser = func(ser, "output");
	let size = if sir.is_never() {
		quote!(match *value {})
	} else {
		emitter(Mode::Size, &sized.encode).size_of(&sized)?
	};
	let estimate = ahead::estimated(ctx, ctx.core.id)
		.then(|| RustEmitter::new(ctx, Mode::Size, &sized.encode).estimate(&sized))
		.transpose()?;
	let out_param = if ser.uses_io { "output" } else { "_output" };

	let deserialize = match field_vars(&ir.decode) {
		Some(fields) => {
			let mut em = RustEmitter::new(ctx, Mode::Decode, &ir.decode);
			em.gathered = gathered(&raw.decode);
			em.extending(&ir, fields)?
		}
		None => {
			let de = RustEmitter::new(ctx, Mode::Decode, &ir.decode).deserialize(&ir)?;
			let de = func(de, "input");
			let in_param = if de.uses_io { "input" } else { "_input" };
			let de_params = ctx.de_params(quote!($in_param: &mut $(ctx.input())));
			define("deserialize", quote! {
				pub fn $(ctx.func("deserialize"))$(ctx.de_generics())$de_params -> $presult<$this>$(ctx.de_where()) {
					$(de.body)
				}
			})
		}
	};

	if nests {
		let sizes = &rust::import("crate::pds::protobuf", "Sizes");
		let in_context = ctx.core.names.sized_in_context(ctx.core.id);
		let measure = &ctx.func("measure");
		let measured = &ctx.func("serialize_measured");
		let given = |context: rust::Tokens| match in_context {
			true => quote!(, $context),
			false => quote!(),
		};
		return Ok(layout::paragraphs([
			define("serialize", quote! {
				pub fn $(ctx.func("serialize"))$(ctx.ser_generics())(value: &$this, output: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
					let mut sizes = $sizes::default();
					let size = $measure(value, &mut sizes$(given(ctx.sink())));
					output.reserve(size);
					$measured(value, output, &mut sizes)
				}
			}),
			define("serialize_measured", quote! {
				pub fn $measured$(ctx.ser_generics())(value: &$this, output: &mut $poutput, sizes: &mut $sizes) -> $presult<()>$(ctx.ser_where()) {
					$(ser.body)
				}
			}),
			deserialize,
			define("size_of", quote! {
				pub fn $(ctx.func("size_of"))$(ctx.size_generics())(value: &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$measure(value, &mut $sizes::unrecorded()$(given(quote!(context))))
				}
			}),
			define("measure", quote! {
				pub fn $measure$(ctx.size_generics())(value: &$this, sizes: &mut $sizes$(ctx.size_context())) -> usize$(ctx.size_where()) {
					$size
				}
			}),
		]));
	}
	let fixed = RustEmitter::new(ctx, Mode::Encode, &ir.encode).own_fixed(&ir)?;
	let mut functions = vec![
		define("serialize", quote! {
			pub fn $(ctx.func("serialize"))$(ctx.ser_generics())($(param(&ser.body)): &$this, $out_param: &mut $poutput) -> $presult<()>$(ctx.ser_where()) {
				$(ser.body)
			}
		}),
		deserialize,
	];
	functions.extend(estimate.map(|estimate| define(ahead::ESTIMATE, estimate)));
	functions.extend(fixed);
	functions.push(define("size_of", quote! {
		pub fn $(ctx.func("size_of"))$(ctx.size_generics())($(param(&size)): &$this$(ctx.size_context())) -> usize$(ctx.size_where()) {
			$size
		}
	}));
	Ok(layout::paragraphs(functions))
}

/// Bodies of functions for the content of a frame.
pub struct Content {
	pub serialize: rust::Tokens,
	pub deserialize: rust::Tokens,
	pub size_of: rust::Tokens,
}

pub fn emit_content(
	ctx: &RustCodecCx,
	encode: &Block,
	sized: &Block,
	decode: &Block,
) -> Result<Content> {
	let sir = resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let ir = |encode: &Block| {
		let ir = CodecIr {
			wire: ctx.wire,
			params: ctx.core.params.to_vec(),
			encode: encode.clone(),
			decode: decode.clone(),
		};
		shaped(&ir, &sir)
	};
	let (written, sized) = (ir(encode), ir(sized));
	let emitter = |mode: Mode, blk: &Block| {
		let mut em = RustEmitter::new(ctx, mode, blk);
		em.framed = true;
		em
	};
	Ok(Content {
		serialize: emitter(Mode::Encode, &written.encode).serialize(&written)?,
		deserialize: emitter(Mode::Decode, &written.decode).deserialize(&written)?,
		size_of: emitter(Mode::Size, &sized.encode).size_of(&sized)?,
	})
}

struct RustEmitter<'c, 'a> {
	ctx: &'c RustCodecCx<'c, 'a>,
	rt: CodecRuntime<'a>,
	mode: Mode,
	target: Wire,
	vars: BTreeMap<VarId, VarInfo>,
	/// Variables read multiple times (or across loop iterations), so non-Copy values borrow instead of moving.
	multi_use_vars: BTreeSet<VarId>,
	/// Variables at their last read, whose values move.
	movable: BTreeSet<VarId>,
	/// The items of variables bound to tuples which are never built.
	tuples: BTreeMap<VarId, Vec<Val>>,
	/// Bytes changed in place before they are written.
	marked: BTreeSet<VarId>,
	/// Patterns of the alternatives which variables number.
	alternatives: BTreeMap<VarId, Vec<rust::Tokens>>,
	/// Set for a message whose nested ones are measured before it is written.
	nests: bool,
	/// If what is written to or read from is a buffer of the right size.
	fixed: bool,
	/// Fields in the order they are written in.
	written: Vec<crate::codec::shape::Written>,
	/// Set while a pattern is written again, whose variables have their names.
	rebinding: bool,
	/// Set until the arms of a union are written, which reserve what they take.
	reserving: bool,
	/// Set for the content of a frame, whose size is known to whoever reads or writes the frame.
	framed: bool,
	/// Values written where their variable is read.
	inlined: BTreeMap<VarId, Val>,
	/// Captured bytes or bits of which only the size is known.
	sized: BTreeMap<VarId, String>,
	/// Captured bytes written to the output already, from an offset on.
	regions: BTreeMap<VarId, String>,
	/// Places which variables stand for, and if their value is boxed there.
	places: BTreeMap<VarId, (rust::Tokens, IrType, bool)>,
	/// The count or tag which values were read by.
	selected_by: BTreeMap<VarId, VarId>,
	/// Captured bytes or bits of a constant size.
	const_sizes: BTreeMap<VarId, usize>,
	/// Captured bytes known when generating.
	constants: BTreeMap<VarId, Vec<u8>>,
	/// The value to return, without its `?`.
	direct: Option<rust::Tokens>,
	/// Captured bytes whose size is added up already.
	counted: BTreeSet<VarId>,
	/// Set while a block becomes part of the one around it, which reads its values later.
	opened: bool,
	/// `usize` values written where their variable is read.
	inlined_usizes: BTreeMap<VarId, rust::Tokens>,
	/// Variables bound to a read value and its bytes, of which only the size matters.
	sizes_only: BTreeSet<VarId>,
	/// Integers held as `usize`.
	usizes: BTreeMap<VarId, String>,
	/// Fields of the value being read which variables stand for.
	fields: BTreeMap<VarId, Ident>,
	/// Required fields and the flags telling that they were read.
	required: BTreeMap<VarId, String>,
	/// Variables gathering the parts of a message, and if those are read only after the last one.
	gathered: BTreeMap<VarId, bool>,
	/// What is done with the parts gathered.
	merged: BTreeMap<VarId, Stmt>,
	/// The type of the `number << 3 | wire` keys of a message.
	keys: Option<TypeId>,
	/// Variables whose values derive from `IrExpr::Param` in Encode/Size mode (where no `args` exist).
	param_vars: BTreeSet<VarId>,
	/// Override size context passed to `size_of` (used when computing lengths inside `Mode::Encode`).
	size_ctx: Option<rust::Tokens>,
	/// Name of the active `output` / `input`.
	io_ident: String,
	used: BTreeSet<String>,
	/// Flow-sensitive integer range environment for fixed-width int selection and guard elision.
	range_env: RangeEnv,
}

const RESERVED: &[&str] = &["sizes", "input", "output", "args", "context", "stack", "try_array"];

const BITS_FUNCTIONS: &[&str] = &[
	"accept",
	"accept_lh",
	"choose",
	"choose_lh",
	"skip_padding",
	"write_bits",
	"write_lh",
	"write_padding",
	"write_padding_to",
	"write_zeros",
];

const MESSAGE_FUNCTIONS: &[&str] = &[
	"packed",
	"pack_varints",
	"unpack_varints",
	"append",
	"check",
	"expect",
	"len",
	"len_size",
	"out",
	"next_key",
	"push_default",
	"read_key",
	"reserve_all",
	"skip",
	"write_key",
	"write_len",
];

impl<'c, 'a> RustEmitter<'c, 'a> {
	fn new(ctx: &'c RustCodecCx<'c, 'a>, mode: Mode, root: &Block) -> Self {
		let io_ident = match mode {
			Mode::Encode | Mode::Size => "output",
			Mode::Decode => "input",
		};
		let range_env = RangeEnv::new(
			root,
			Some(ctx.core.id),
			ctx.core.params.iter().map(|(n, t)| (n.clone(), *t)),
			ctx.core.types,
			ctx.core.elab.reg,
		);
		let bits = BITS_FUNCTIONS.iter().filter(|_| ctx.wire.bit_sized());
		Self {
			ctx,
			rt: CodecRuntime::new(ctx.core.elab),
			mode,
			target: ctx.wire,
			vars: BTreeMap::new(),
			multi_use_vars: collect_multi_use_vars(root),
			movable: BTreeSet::new(),
			tuples: BTreeMap::new(),
			marked: marked_vars(root),
			alternatives: BTreeMap::new(),
			nests: false,
			fixed: false,
			written: Vec::new(),
			rebinding: false,
			reserving: false,
			framed: false,
			inlined: BTreeMap::new(),
			sized: BTreeMap::new(),
			regions: BTreeMap::new(),
			places: BTreeMap::new(),
			selected_by: BTreeMap::new(),
			const_sizes: BTreeMap::new(),
			constants: BTreeMap::new(),
			direct: None,
			counted: BTreeSet::new(),
			opened: false,
			inlined_usizes: BTreeMap::new(),
			sizes_only: only_sizes(root),
			usizes: BTreeMap::new(),
			fields: BTreeMap::new(),
			required: BTreeMap::new(),
			gathered: BTreeMap::new(),
			merged: BTreeMap::new(),
			keys: None,
			param_vars: BTreeSet::new(),
			size_ctx: None,
			io_ident: io_ident.to_owned(),
			used: (RESERVED.iter().chain(bits))
				.chain(&["value"][..usize::from(mode != Mode::Decode)])
				.map(|s| (*s).to_owned())
				.collect(),
			range_env,
		}
	}

	/// Names declared by `f` may be used again after it.
	fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
		let used = self.used.clone();
		let out = f(self);
		self.used = used;
		out
	}

	/// A name no other local has.
	fn declare(&mut self, hint: &str) -> String {
		let mut clean = hint.to_snake_case();
		clean.retain(|c| c.is_ascii_alphanumeric() || c == '_');
		if clean.is_empty() || clean.starts_with(|c: char| c.is_ascii_digit()) {
			clean.insert_str(0, "v");
		}
		let mut name = escape(&clean);
		let mut n = 2;
		while !self.used.insert(name.clone()) {
			name = format!("{clean}_{n}");
			n += 1;
		}
		name
	}

	fn bind(&mut self, var: VarId, ident: String, ty: IrType, is_ref: bool) {
		if let IrType::Pds(id) = ty {
			self.range_env.set_pds_var(var, id);
		}
		self.vars.insert(var, VarInfo { ident, ty, is_ref });
	}

	fn bind_ref(&mut self, var: VarId, hint: &str, ty: &IrType) -> String {
		let ident = self.declare(hint);
		self.bind(var, ident.clone(), ty.clone(), true);
		ident
	}

	/// Binds an entry of a map to a pattern of its key and value.
	fn bind_entry(&mut self, var: VarId, ty: &IrType) -> rust::Tokens {
		let (key, value) = (self.declare("k"), self.declare("v"));
		let items = match ty {
			IrType::Tuple(items) => items.clone(),
			_ => vec![IrType::Unit, IrType::Unit],
		};
		let vals = [&key, &value]
			.into_iter()
			.zip(items)
			.map(|(ident, ty)| Val {
				tokens: quote!($ident),
				ty,
				is_ref: true,
			})
			.collect();
		self.tuples.insert(var, vals);
		quote!(($key, $value))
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

	/// `expr` as a `usize`, when it is made of lengths and constants.
	fn usize_expr(&mut self, expr: &IrExpr) -> Result<Option<rust::Tokens>> {
		if let Some(n) = const_int_of(expr) {
			return Ok((0..=i128::from(u32::MAX)).contains(&n).then(|| quote!($(n.to_string()))));
		}
		Ok(match expr {
			IrExpr::Len(e) => Some(self.byte_count(e)?),
			IrExpr::Var(v) => match self.inlined_usizes.remove(v) {
				Some(n) => Some(n),
				None => self.usizes.get(v).map(|ident| quote!($(ident.as_str()))),
			},
			IrExpr::AsInt(e) => match e.as_ref() {
				e @ (IrExpr::Len(_) | IrExpr::Var(_)) => self.usize_expr(e)?,
				_ => None,
			},
			IrExpr::TupleGet { tuple, index } => match tuple.as_ref() {
				IrExpr::Var(v) => (self.tuples.get(v).and_then(|items| items.get(*index)))
					.filter(|v| v.ty == IrType::Int(IntRange::U63))
					.map(|v| v.tokens.clone()),
				_ => None,
			},
			IrExpr::IntBin { op, lhs, rhs } => {
				let sym = match op {
					IntBinOp::Add => "+",
					IntBinOp::Sub => "-",
					IntBinOp::Mul => "*",
					IntBinOp::Div => "/",
					IntBinOp::NextMultipleOf => "next_multiple_of",
					IntBinOp::DivCeil => "div_ceil",
					_ => return Ok(None),
				};
				let (Some(a), Some(b)) = (self.usize_expr(lhs)?, self.usize_expr(rhs)?) else {
					return Ok(None);
				};
				Some(match op {
					IntBinOp::NextMultipleOf | IntBinOp::DivCeil => quote!($(rust_atom(a)).$sym($b)),
					_ => quote!($(rust_atom(a)) $sym $(rust_atom(b))),
				})
			}
			_ => None,
		})
	}

	/// How many bytes, bits or items `expr` has.
	fn byte_count(&mut self, expr: &IrExpr) -> Result<rust::Tokens> {
		match expr {
			IrExpr::Var(v) if let Some(ident) = self.sized.get(v) => Ok(quote!($(ident.as_str()))),
			e if let Some(n) = self.fixed_bytes(e) => Ok(quote!($(n.to_string()))),
			IrExpr::TupleGet { tuple, index: 1 }
				if let IrExpr::Var(v) = tuple.as_ref()
					&& let Some(ident) = self.sized.get(v) =>
			{
				Ok(quote!($(ident.as_str())))
			}
			IrExpr::Const(IrConst::Bytes(b)) => Ok(quote!($(b.len().to_string()))),
			IrExpr::Const(IrConst::Bits(b)) => Ok(quote!($(b.len().to_string()))),
			IrExpr::BitsToBytes(e) => {
				let n = rust_atom(self.byte_count(e)?);
				Ok(quote!($n.div_ceil(8)))
			}
			IrExpr::BytesToBits(e) => {
				let n = rust_atom(self.byte_count(e)?);
				Ok(quote!($n * 8))
			}
			IrExpr::Utf8Encode(e) | IrExpr::AsBytes(e) => self.byte_count(e),
			IrExpr::ZeroBytes(n) => self.emit_usize_len(n, false),
			e => {
				let (recv, ty) = self.emit_recv(e)?;
				Ok(match ty {
					IrType::Bits => quote!($recv.1),
					_ => quote!($recv.len()),
				})
			}
		}
	}

	fn fixed_bytes(&self, expr: &IrExpr) -> Option<usize> {
		match expr {
			IrExpr::Const(IrConst::Bytes(b)) => Some(b.len()),
			IrExpr::Var(v) => (self.const_sizes.get(v).copied())
				.or_else(|| self.constants.get(v).map(Vec::len)),
			IrExpr::BitsToBytes(e) => self.fixed_bytes(e).map(|n| n.div_ceil(8)),
			_ => None,
		}
	}

	fn emit_usize_len(&mut self, expr: &IrExpr, fallible: bool) -> Result<rust::Tokens> {
		if let Some(n) = self.usize_expr(expr)? {
			return Ok(n);
		}
		let r = self.expr_range(expr);
		let v = self.emit_expr(expr)?;
		let owned = self.as_owned(v)?;
		if r.min >= 0 && r.max <= u32::MAX as i128 || !fallible {
			Ok(quote!($(rust_atom(owned)) as usize))
		} else {
			let err = rust::import("crate::pds", "Error");
			let kind = rust::import("crate::pds", "InvalidLength");
			Ok(quote!(usize::try_from($owned).map_err(|_| $err::from($kind {}))?))
		}
	}

	/// A `usize` as a number of type `ty` it may not fit.
	fn narrowed(&self, n: rust::Tokens, ty: TypeId) -> Result<rust::Tokens> {
		let ty = self.unwrap_transparent(ty);
		let target = self.ctx.core.names.ty(ty);
		let tried = quote!($target::try_from($n));
		Ok(match self.mode {
			Mode::Size => quote!($tried.unwrap_or_default()),
			_ => {
				let overflow = match self.ctx.core.thrown("LengthOverflow") {
					Ok(err) => quote!($err {}),
					Err(_) => {
						let err = rust::import("crate::pds", "Error");
						let kind = rust::import("crate::pds", "IntegerOverflow");
						quote!($err::from($kind {}))
					}
				};
				quote!($tried.map_err(|_| $overflow)?)
			}
		})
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
			IrType::Bytes | IrType::Bits | IrType::String | IrType::List(_) => false,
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
				quote!(Vec<u8>)
			}
			IrType::Bits => {
				quote!((Vec<u8>, usize))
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
			let place = rust_recv(v.tokens.clone());
			if layout::text(&v.tokens).strip_prefix('&') == Some(&layout::text(&place)) {
				return Ok(place);
			}
			let t = rust_atom(v.tokens);
			Ok(quote!(*$t))
		} else {
			let slice = matches!(v.ty, IrType::Bytes);
			let t = rust_recv(v.tokens);
			Ok(match slice {
				true => quote!($t.to_vec()),
				false => quote!($t.clone()),
			})
		}
	}

	/// Receiver tokens for a method call (`.len()`, `.iter()`, etc.) without superfluous `&` or parens.
	fn emit_recv(&mut self, expr: &IrExpr) -> Result<(rust::Tokens, IrType)> {
		if let IrExpr::Var(v) = expr {
			if let Some((place, ty, _)) = self.places.get(v) {
				return Ok((place.clone(), ty.clone()));
			}
			if let Some(info) = self.vars.get(v) {
				return Ok((quote!($(info.ident.as_str())), info.ty.clone()));
			}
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
					match self.struct_ir(*ty).ty.record_fields().is_some() {
						true => quote!($owned.into()),
						false => quote!($(rust_atom(owned)).into()),
					}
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
}

fn tokens_mention_ident(tokens: &rust::Tokens, ident: &str) -> bool {
	let s = tokens.to_string().unwrap_or_default();
	s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
		.any(|w| w == ident)
}

fn rust_atom(t: rust::Tokens) -> rust::Tokens {
	let s = t.to_string().unwrap_or_default().replace("r#", "");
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
		&& !rest.contains(|c: char| c.is_ascii_uppercase() || matches!(c, '&' | '*' | ' ' | ':'))
		&& (is_atomic_expr(rest, true) || rest.ends_with("..]"))
	{
		return quote!($rest);
	}
	if is_atomic_expr(&trimmed.replace("r#", ""), true) {
		t
	} else {
		quote!(($t))
	}
}

fn rust_bin(t: rust::Tokens) -> rust::Tokens {
	let s = t.to_string().unwrap_or_default();
	let negative = (s.strip_prefix('-'))
		.is_some_and(|n| n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'));
	if negative || is_bin_operand(&s, true) {
		t
	} else {
		quote!(($t))
	}
}

fn rust_block(body: rust::Tokens) -> rust::Tokens {
	crate::generator::layout::block(vec![body])
}

fn inline_arm(value: rust::Tokens) -> rust::Tokens {
	quote!($value,)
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
