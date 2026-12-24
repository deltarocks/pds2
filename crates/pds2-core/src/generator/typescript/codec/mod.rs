mod expr;
mod list;
mod message;
mod op;
mod pat;
mod short;
mod size;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::shape::{field_vars, gathered, marked_vars, nests, only_sizes, shaped, sized};
use crate::codec::{
	Stmt,
	BitPattern, Block, CmpOp, CodecError, CodecRuntime, IntRange, IrConst, IrExpr, IrType, Op,
	RangeEnv, VarId, const_int_of,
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
	let raw = rt.lower(ctx.core.id, ctx.codec())?;
	let sir = resolve_struct_ir(ctx.core.types, ctx.core.elab.reg, ctx.core.id);
	let ir = shaped(&raw, &sir);
	let sized = sized(&ir);

	let nests = nests(&rt, ctx.core.id, ctx.codec());
	let emitter = |mode: Mode, blk: &Block| {
		let mut em = TsEmitter::new(ctx, mode, blk);
		em.nests = nests;
		em
	};
	let pinput = &ctx.input();
	let poutput = &ctx.output();
	let (ser, size) = if sir.is_never() {
		(quote!(return value;), quote!(return value;))
	} else {
		(
			emitter(Mode::Encode, &ir.encode).serialize(&ir)?,
			emitter(Mode::Size, &sized.encode).size_of(&sized)?,
		)
	};
	let out_param = match ts_tokens_mention_ident(&ser, "output") {
		true => "output",
		false => "_output",
	};
	let deserialize = match field_vars(&ir.decode) {
		Some(fields) => {
			let mut em = TsEmitter::new(ctx, Mode::Decode, &ir.decode);
			em.gathered = gathered(&raw.decode);
			em.extending(&ir, fields)?
		}
		None => {
			let de = TsEmitter::new(ctx, Mode::Decode, &ir.decode).deserialize(&ir)?;
			let in_param = match ts_tokens_mention_ident(&de, "input") {
				true => "input",
				false => "_input",
			};
			quote! {
				export function $(ctx.func("deserialize"))$(ctx.de_params(quote!($in_param: $pinput))): Ty {
					$de
				}
			}
		}
	};

	if nests {
		let sizes = &quote!($(ctx.core.runtime("protobuf")).Sizes);
		let in_context = ctx.core.names.sized_in_context(ctx.core.id);
		let measure = &ctx.func("measure");
		let measured = &ctx.func("serialize_measured");
		let given = |context: js::Tokens| match in_context {
			true => quote!(, $context),
			false => quote!(),
		};
		return Ok(quote! {
			export function $(ctx.func("serialize"))(value: Ty, output: $poutput): void {
				const sizes = new $sizes();
				output.reserve($measure(value, sizes$(given(ctx.sink()))));
				$measured(value, output, sizes);
			}

			export function $measured(value: Ty, output: $poutput, sizes: $sizes): void {
				$ser
			}

			$deserialize

			export function $(ctx.func("size_of"))(value: Ty$(ctx.size_context())): number {
				return $measure(value, new $sizes(false)$(given(quote!(context))));
			}

			export function $measure(value: Ty, sizes: $sizes$(ctx.size_context())): number {
				$size
			}
		});
	}
	Ok(quote! {
		export function $(ctx.func("serialize"))(value: Ty, $out_param: $poutput): void {
			$ser
		}

		$deserialize

		export function $(ctx.func("size_of"))(value: Ty$(ctx.size_context())): number {
			$size
		}
	})
}

struct TsEmitter<'c, 'a> {
	ctx: &'c TsCodecCx<'c, 'a>,
	rt: CodecRuntime<'a>,
	mode: Mode,
	target: Wire,
	vars: BTreeMap<VarId, VarInfo>,
	/// Places which variables stand for.
	places: BTreeMap<VarId, (js::Tokens, IrType)>,
	/// The items of variables bound to tuples which are never built.
	tuples: BTreeMap<VarId, Vec<Val>>,
	/// Values written where their variable is read.
	inlined: BTreeMap<VarId, Val>,
	/// Captured bytes or bits of which only the size is known.
	sized: BTreeMap<VarId, js::Tokens>,
	/// Captured bytes or bits of a constant size.
	const_sizes: BTreeMap<VarId, usize>,
	/// Captured bytes known when generating.
	constants: BTreeMap<VarId, Vec<u8>>,
	/// Captured bytes whose size is added up already.
	counted: BTreeSet<VarId>,
	/// Captured bytes written to the output already, from an offset on.
	regions: BTreeMap<VarId, String>,
	/// The count or tag which values were read by.
	selected_by: BTreeMap<VarId, VarId>,
	/// Variables bound to a read value and its bytes, of which only the size matters.
	sizes_only: BTreeSet<VarId>,
	/// Fields of the value being read which variables stand for.
	fields: BTreeMap<VarId, Ident>,
	/// Set for a message whose nested ones are measured before it is written.
	nests: bool,
	/// Bytes changed in place before they are written.
	marked: BTreeSet<VarId>,
	/// Variables gathering the parts of a message, and if those are read only after the last one.
	gathered: BTreeMap<VarId, bool>,
	/// What is done with the parts gathered.
	merged: BTreeMap<VarId, Stmt>,
	/// The type of the `number << 3 | wire` keys of a message.
	keys: Option<TypeId>,
	/// Set while a block becomes part of the one around it, which reads its values later.
	opened: bool,
	/// Statements the expression being written needs before it.
	before: Vec<js::Tokens>,
	param_vars: BTreeSet<VarId>,
	size_ctx: Option<js::Tokens>,
	io_ident: String,
	used: BTreeSet<String>,
	range_env: RangeEnv,
}

const RESERVED: &[&str] = &[
	"append", "sizes", "arguments", "assert_tag", "await", "bits", "break", "case", "catch",
	"check_count", "class", "const", "context", "continue", "debugger", "default", "delete", "do",
	"else", "enum", "equal", "errors", "eval", "export", "extends", "false", "finally", "for",
	"from_number", "function", "if", "implements", "import", "in", "input", "instanceof",
	"interface", "let", "new", "null", "output", "package", "private", "protected",
	"protobuf", "public", "return", "static", "super", "swap16", "swap32", "swap64", "switch",
	"this", "throw", "true", "try", "typeof", "undefined", "utf8_decode", "utf8_encode", "var",
	"virtual_size", "virtual_tag", "void", "while", "with", "yield",
];

impl<'c, 'a> TsEmitter<'c, 'a> {
	fn new(ctx: &'c TsCodecCx<'c, 'a>, mode: Mode, root: &Block) -> Self {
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
		let args = ctx.core.params.iter().map(|(n, _)| ctx.core.arg(n.as_str()));
		Self {
			ctx,
			rt: CodecRuntime::new(ctx.core.elab),
			mode,
			target: ctx.wire,
			vars: BTreeMap::new(),
			places: BTreeMap::new(),
			tuples: BTreeMap::new(),
			inlined: BTreeMap::new(),
			sized: BTreeMap::new(),
			const_sizes: BTreeMap::new(),
			constants: BTreeMap::new(),
			counted: BTreeSet::new(),
			regions: BTreeMap::new(),
			selected_by: BTreeMap::new(),
			sizes_only: only_sizes(root),
			fields: BTreeMap::new(),
			nests: false,
			marked: marked_vars(root),
			gathered: BTreeMap::new(),
			merged: BTreeMap::new(),
			keys: None,
			opened: false,
			before: Vec::new(),
			param_vars: BTreeSet::new(),
			size_ctx: None,
			io_ident: io_ident.to_owned(),
			used: (RESERVED.iter())
				.chain(&["value"][..usize::from(mode != Mode::Decode)])
				.map(|s| (*s).to_owned())
				.chain(args)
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
		let mut clean: String = hint
			.chars()
			.filter(|c| c.is_ascii_alphanumeric() || *c == '_')
			.collect();
		if clean.is_empty() || clean.starts_with(|c: char| c.is_ascii_digit()) {
			clean.insert(0, 'v');
		}
		let mut name = clean.clone();
		let mut n = 2;
		while !self.used.insert(name.clone()) {
			name = format!("{clean}_{n}");
			n += 1;
		}
		name
	}

	fn bind(&mut self, var: VarId, ident: String, ty: IrType) {
		if let IrType::Pds(id) = ty {
			self.range_env.set_pds_var(var, id);
		}
		self.vars.insert(var, VarInfo { ident, ty });
	}

	/// Binds an entry of a map to a pattern of its key and value.
	fn bind_entry(&mut self, var: VarId, ty: &IrType) -> js::Tokens {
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
			})
			.collect();
		self.tuples.insert(var, vals);
		quote!([$key, $value])
	}

	fn constant_bytes(&self, e: &IrExpr) -> Option<Vec<u8>> {
		match e {
			IrExpr::Var(v) => self.constants.get(v).cloned(),
			IrExpr::Const(IrConst::Bytes(b)) => Some(b.clone()),
			_ => None,
		}
	}

	fn fixed_bytes(&self, e: &IrExpr) -> Option<usize> {
		match e {
			IrExpr::Const(IrConst::Bytes(b)) => Some(b.len()),
			IrExpr::Const(IrConst::Bits(b)) => Some(b.len()),
			IrExpr::Var(v) => (self.const_sizes.get(v).copied())
				.or_else(|| self.constants.get(v).map(Vec::len)),
			IrExpr::BitsToBytes(e) => self.fixed_bytes(e).map(|n| n.div_ceil(8)),
			_ => None,
		}
	}

	/// How many bytes, bits or items `e` has.
	fn byte_count(&mut self, e: &IrExpr) -> Result<js::Tokens> {
		if let Some(n) = self.fixed_bytes(e) {
			return Ok(quote!($(n.to_string())));
		}
		let measured = match e {
			IrExpr::Var(v) => self.sized.get(v),
			IrExpr::TupleGet { tuple, index: 1 } => match tuple.as_ref() {
				IrExpr::Var(v) => self.sized.get(v),
				_ => None,
			},
			_ => None,
		};
		if let Some(n) = measured {
			return Ok(n.clone());
		}
		Ok(match e {
			IrExpr::BitsToBytes(e) => {
				let n = js_atom(self.byte_count(e)?);
				quote!(Math.ceil($n / 8))
			}
			IrExpr::BytesToBits(e) => {
				let n = js_atom(self.byte_count(e)?);
				quote!($n * 8)
			}
			IrExpr::ZeroBytes(n) => js_atom(self.emit_js_number(n)?),
			e => {
				let v = self.emit_expr(e)?;
				let recv = js_atom(v.tokens);
				match v.ty {
					IrType::Bits => quote!($recv.len),
					ty if self.is_map_type(&ty) => quote!($recv.size),
					_ => quote!($recv.length),
				}
			}
		})
	}

	/// The length of a list whose type states it.
	fn fixed_len(&self, list: &IrExpr) -> Option<usize> {
		match list {
			IrExpr::AsList(e) => self.fixed_len(e),
			IrExpr::SelfVal => {
				let own = resolve_alias(self.ctx.core.types, self.ctx.core.id);
				self.struct_ir(own).ty.as_fixed_array().map(|(_, n, _)| n)
			}
			_ => None,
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
		if let IrExpr::IntBin { op, lhs, rhs } = expr {
			let computed = self.expr_range(lhs).binop(*op, self.expr_range(rhs));
			let known = (self.range_env)
				.expr_range(expr, self.ctx.core.types, self.ctx.core.elab.reg);
			return computed.intersect(known).unwrap_or(known);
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
				quote!(Uint8Array)
			}
			IrType::Bits => {
				quote!({ bytes: Uint8Array; len: number })
			}
			IrType::String => quote!(string),
			IrType::List(inner) => quote!(Array<$(self.ts_ty(inner))>),
			IrType::Option(inner) => quote!($(self.ts_ty(inner)) | undefined),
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
}

/// True if reading the tokens again gives the same place.
fn is_path(tokens: &js::Tokens) -> bool {
	let s = tokens.to_string().unwrap_or_default();
	(s.chars()).all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$'))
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

/// An operand of a comparison, where a negative number needs no parentheses.
fn js_side(t: js::Tokens) -> js::Tokens {
	let s = t.to_string().unwrap_or_default();
	match (s.strip_prefix('-')).is_some_and(|n| n.chars().all(|c| c.is_ascii_alphanumeric())) {
		true => t,
		false => js_atom(t),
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
