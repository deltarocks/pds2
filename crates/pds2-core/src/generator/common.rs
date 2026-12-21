use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::ast::{FieldRefSegment, Ident};
use crate::hir::TypeId;
use crate::mir::{self, Expr, TypeKind, TypeMap};
use crate::specializer::{Scalar, expr::Elaborator};

#[derive(Default)]
pub struct Inlining(RefCell<BTreeSet<TypeId>>);

impl Inlining {
	pub fn try_inline<T>(&self, id: TypeId, f: impl FnOnce() -> Option<T>) -> Option<T> {
		if !self.0.borrow_mut().insert(id) {
			return None;
		}
		let result = f();
		self.0.borrow_mut().remove(&id);
		result
	}
}

pub fn resolve_alias(types: &TypeMap, mut id: TypeId) -> TypeId {
	while id.is_valid()
		&& let TypeKind::Alias(t) = &types[id].kind
	{
		id = t.target;
	}
	id
}

pub fn raw_names(types: &TypeMap) -> BTreeMap<TypeId, String> {
	types
		.0
		.iter()
		.map(|(id, ty)| (*id, ty.name.readable_name()))
		.collect()
}

pub fn validate_exprs<T>(
	types: &TypeMap,
	ids: impl IntoIterator<Item = TypeId>,
	mut lower: impl FnMut(&Expr) -> Result<T>,
) -> Result<()> {
	for id in ids {
		let def = &types[id];
		for e in def.exprs() {
			if !matches!(e, Expr::Field(_) | Expr::Const(_) | Expr::Pattern(_)) {
				lower(e).with_context(|| format!("in {:?}", def.name))?;
			}
		}
	}
	Ok(())
}

/// Sanitize an arbitrary string (`minecraft:foo`) into an identifier, mirroring the
/// upgrade-side variant naming.
pub fn sanitize(key: &str) -> String {
	let mut out: String = key
		.chars()
		.map(|c| {
			if c.is_ascii_alphanumeric() || c == '_' {
				c
			} else {
				'_'
			}
		})
		.collect();
	if out.is_empty() {
		out.push('_');
	}
	if out
		.chars()
		.next()
		.map(|c| c.is_ascii_digit())
		.unwrap_or(false)
	{
		out.insert(0, 'v');
	}
	out
}

pub fn local(name: &Ident) -> String {
	format!("f_{}", name.as_str())
}

pub fn bind_local(name: &Ident) -> String {
	format!("b_{}", sanitize(name.as_str()))
}

pub fn arg_local(name: &Ident) -> String {
	format!("a_{}", sanitize(name.as_str()))
}

#[derive(Default)]
pub struct Elaborated {
	exprs: BTreeMap<TypeId, Vec<Expr>>,
	cast_to: BTreeMap<TypeId, Vec<TypeId>>,
}
impl Elaborated {
	pub fn exprs(&self, id: TypeId) -> &[Expr] {
		self.exprs.get(&id).map_or(&[], Vec::as_slice)
	}
	pub fn cast_to(&self, id: TypeId) -> &[TypeId] {
		self.cast_to.get(&id).map_or(&[], Vec::as_slice)
	}
}

pub fn elaborate(elab: &Elaborator) -> Result<Elaborated> {
	let mut out = Elaborated::default();
	let mut casts: BTreeMap<TypeId, BTreeSet<TypeId>> = BTreeMap::new();
	for (id, def) in &elab.types.0 {
		let exprs = elab
			.exprs(*id)
			.with_context(|| format!("in {:?}", def.name))?;
		for e in &exprs {
			e.walk(&mut |x| {
				if let Expr::Cast(inner, to) = x
					&& let Some(from) = inner.ty()
				{
					casts.entry(elab.resolve(from)).or_default().insert(*to);
				}
			});
		}
		if !exprs.is_empty() {
			out.exprs.insert(*id, exprs);
		}
	}
	out.cast_to = casts
		.into_iter()
		.map(|(k, v)| (k, v.into_iter().collect()))
		.collect();
	Ok(out)
}

pub fn virtuals_used(input: &TypeMap) -> HashSet<(TypeId, Ident)> {
	let mut out = HashSet::new();
	let mut scan = |e: &Expr| {
		e.walk(&mut |e| {
			let Expr::Field(f) = e else {
				return;
			};
			for item in &f.0 {
				if let FieldRefSegment::Virtual(n) = &item.segment {
					out.insert((item.from.get(), n.clone()));
				}
			}
		})
	};
	for def in input.0.values() {
		let mut uses: Vec<&mir::Type> = Vec::new();
		match &def.kind {
			TypeKind::Native(n) => {
				uses.extend(n.specialization.iter().map(|(_, t)| t));
				uses.extend(n.fields.iter().map(|(_, t)| t));
				uses.extend(n.virtual_fields.iter().map(|(_, t)| t));
				for (_, e) in &n.ref_args {
					scan(e);
				}
				for item in &n.body {
					for (_, a) in &item.args {
						scan(a);
					}
				}
			}
			TypeKind::Alias(t) => uses.push(t),
		}
		for u in uses {
			for (_, arg) in &u.args {
				scan(arg);
			}
		}
	}
	out
}

#[derive(Default)]
pub struct Codecs(BTreeMap<TypeId, Vec<Ident>>);

impl Codecs {
	pub fn get(&self, id: TypeId) -> &[Ident] {
		self.0.get(&id).map_or(&[], Vec::as_slice)
	}
	pub fn contains(&self, id: TypeId) -> bool {
		self.0.contains_key(&id)
	}
	/// Returns `preferred` if `id` implements it, otherwise `id`'s first codec.
	pub fn codec_for(&self, id: TypeId, preferred: Option<&str>) -> Option<&str> {
		let set = self.0.get(&id)?;
		preferred
			.and_then(|c| set.iter().find(|s| s.as_str() == c))
			.or(set.first())
			.map(Ident::as_str)
	}
	pub fn iter(&self) -> impl Iterator<Item = (&TypeId, &Vec<Ident>)> {
		self.0.iter()
	}
	pub fn values(&self) -> impl Iterator<Item = &Vec<Ident>> {
		self.0.values()
	}
}

pub fn supported_codecs<R: crate::specializer::Repr>(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
	id: TypeId,
) -> Vec<&'static str> {
	let id = resolve_alias(input, id);
	match &input[id].kind {
		TypeKind::Alias(_) => unreachable!("resolve_alias stopped at alias"),
		TypeKind::Native(n) if n.is_void => reg.all_wire_codecs::<R>(),
		TypeKind::Native(n) if n.specializer.is_none() => {
			let wire = crate::mir::domain::wire(input, reg, id)
				.unwrap_or(crate::specializer::Wire::Bytes);
			reg.wire_codecs::<R>(wire)
		}
		TypeKind::Native(n) => reg.functions_as::<R>(n).iter().map(|(c, _)| *c).collect(),
	}
}

fn unsupported<R: crate::specializer::Repr>(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
	id: TypeId,
) -> bool {
	let id = resolve_alias(input, id);
	match &input[id].kind {
		TypeKind::Alias(_) => false,
		TypeKind::Native(n) => {
			!n.is_void
				&& n.specializer.is_some()
				&& reg.codegen_as::<R>(n).is_some()
				&& reg.any_functions(n)
		}
	}
}

pub fn codecs<R: crate::specializer::Repr>(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
) -> Result<Codecs> {
	let repr = Ident::new(&crate::specializer::repr_name::<R>());
	let declared = |def: &'_ mir::Definition| -> Vec<Ident> {
		def.reprs.get(&repr).cloned().unwrap_or_default()
	};
	let mut roots: Vec<(TypeId, Ident)> = Vec::new();
	for (root, def) in &input.0 {
		roots.extend(declared(def).into_iter().map(|codec| (*root, codec)));
	}
	if R::TEST_ROOTS {
		for (id, codec) in checked_types(input) {
			let codec = match codec {
				Some(codec) => Ident::new(&codec),
				None => match input[id].reprs.get(&repr).and_then(|c| c.first()) {
					Some(codec) => codec.clone(),
					None => match supported_codecs::<R>(input, reg, id).first() {
						Some(codec) => Ident::new(codec),
						None => continue,
					},
				},
			};
			roots.push((id, codec));
		}
	}
	let mut out: BTreeMap<TypeId, Vec<Ident>> = BTreeMap::new();
	let mut seen = BTreeSet::new();
	for (root, codec) in &roots {
		let mut queue = vec![(*root, codec.clone())];
		while let Some((id, codec)) = queue.pop() {
			if !seen.insert((id, codec.clone())) {
				continue;
			}
			let supported = supported_codecs::<R>(input, reg, id);
			let codec = if supported.contains(&codec.as_str()) {
				let set = out.entry(id).or_default();
				if !set.contains(&codec) {
					set.push(codec.clone());
				}
				codec
			} else if id == *root {
				ensure!(
					reg.knows_codec(codec.as_str()),
					"{:?} asks for an unknown codec {codec:?}",
					input[id].name
				);
				ensure!(
					supported.is_empty() && !unsupported::<R>(input, reg, id),
					"{:?} has no {codec:?} codec in {}",
					input[id].name,
					crate::specializer::repr_name::<R>()
				);
				codec
			} else {
				ensure!(
					supported.is_empty() && !unsupported::<R>(input, reg, id),
					"{:?} has no {codec:?} codec, reached from {:?}",
					input[id].name,
					input[*root].name
				);
				codec
			};
			let codec = match &input[id].kind {
				TypeKind::Native(n) => n
					.specializer
					.as_ref()
					.and_then(|(s, _)| reg.crossing_codec_of(n, s.as_str()))
					.map_or(codec, Ident::new),
				TypeKind::Alias(_) => codec,
			};
			queue.extend(
				super::views::children(input, reg, id)?
					.into_iter()
					.map(|child| (child, codec.clone())),
			);
		}
	}
	let rooted = !out.is_empty();
	for (id, def) in &input.0 {
		let supported = supported_codecs::<R>(input, reg, *id);
		if matches!(&def.kind, TypeKind::Native(n) if n.is_error) {
			continue;
		}
		if matches!(&def.kind, TypeKind::Native(n) if n.specializer.is_none()) {
			if !rooted {
				continue;
			}
			out.insert(*id, supported.iter().map(|c| Ident::new(c)).collect());
		} else if let Some(set) = out.get_mut(id)
			&& declared(def).is_empty()
		{
			set.sort_by_key(|c| supported.iter().position(|s| *s == c.as_str()));
		}
	}
	Ok(Codecs(out))
}

fn checked_types(input: &TypeMap) -> Vec<(TypeId, Option<String>)> {
	let named = |args: &[Expr]| match args {
		[_, codec] => crate::specializer::check::codec_name(codec).ok(),
		_ => None,
	};
	let mut out = Vec::new();
	for e in input.1.values() {
		e.walk(&mut |e| match e {
			Expr::Call(_, args) => {
				if let (Some(codec), Some(ty)) = (named(args), args[0].ty()) {
					out.push((ty, Some(codec)));
				}
			}
			Expr::Typed(inner, ty) | Expr::Cast(inner, ty) => match &**inner {
				Expr::Call(_, args) => out.push((*ty, named(args))),
				_ => out.push((*ty, None)),
			},
			e => out.extend(e.ty().map(|ty| (ty, None))),
		});
	}
	out.retain(|(ty, _)| ty.is_valid());
	out
}

pub fn check_nominals(input: &TypeMap) -> Result<()> {
	for def in input.0.values() {
		if def.nominal {
			let TypeKind::Alias(target) = &def.kind else {
				bail!("nominal on {:?}, which is not an alias", def.name);
			};
			let leaf = resolve_alias(input, target.target);
			let plain = match &input[leaf].kind {
				TypeKind::Native(n) => {
					n.specializer.is_none()
						&& n.scalar.as_ref().is_none_or(|s| {
							Scalar::parse(s.as_str())
								.is_some_and(|s| s.is_number() || s == Scalar::Bool)
						})
				}
				TypeKind::Alias(_) => false,
			};
			ensure!(
				def.params.is_empty() && target.args.is_empty() && plain,
				"nominal {:?} should name a number, bool or opaque native without arguments",
				def.name
			);
		}
		for e in def.exprs() {
			let mut wrapped = None;
			e.walk(&mut |e| {
				if !matches!(e, Expr::Construct(..))
					&& let Some(t) = e.ty().filter(|t| t.is_valid() && input[*t].nominal)
				{
					wrapped = Some(t);
				}
			});
			if let Some(t) = wrapped {
				bail!(
					"nominal {:?} is used in an expression of {:?}",
					input[t].name,
					def.name
				);
			}
		}
	}
	Ok(())
}

pub fn scalar_of(input: &TypeMap, id: TypeId) -> Option<Scalar> {
	match &input[id].kind {
		TypeKind::Native(n) => n.scalar.as_ref().and_then(|s| Scalar::parse(s.as_str())),
		TypeKind::Alias(t) => scalar_of(input, t.target),
	}
}

pub fn resolved_scalar_of(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
	mut id: TypeId,
) -> Option<Scalar> {
	use crate::struct_ir::{FloatWidth, Prim, SumRepr, Type};
	let mut seen = BTreeSet::new();
	while seen.insert(id) {
		let resolved = resolve_alias(input, id);
		if let Some(s) = scalar_of(input, resolved) {
			return Some(s);
		}
		match resolve_struct_ir(input, reg, resolved).ty {
			Type::Ref { id: inner, .. } => id = inner,
			Type::Prim(Prim::Int { scalar, .. }) => return Some(scalar),
			Type::Prim(Prim::Float(FloatWidth::F32)) => return Some(Scalar::F32),
			Type::Prim(Prim::Float(FloatWidth::F64)) => return Some(Scalar::F64),
			Type::Sum {
				repr: SumRepr::Bool,
				..
			} => return Some(Scalar::Bool),
			_ => return None,
		}
	}
	None
}

pub fn resolve_struct_ir(
	input: &TypeMap,
	reg: &crate::specializer::Registry,
	id: TypeId,
) -> crate::struct_ir::StructIr {
	use crate::struct_ir::{Field, StructEnv, StructIr, Type};
	if !id.is_valid() {
		return StructIr::alias(Type::unit());
	}
	let resolved = resolve_alias(input, id);
	if input.is_void(resolved) {
		return StructIr::alias(Type::unit());
	}
	if reg.is_never(input, resolved) {
		return StructIr::alias(Type::never());
	}
	let TypeKind::Native(n) = &input[resolved].kind else {
		return StructIr::alias(Type::unit());
	};
	if let Some((spec, _)) = &n.specializer
		&& let Some(lowering) =
			reg.struct_lowering_in(n.library.as_ref().map(Ident::as_str), spec.as_str())
		&& let Ok(ir) = lowering.lower_struct(&StructEnv::full(input, reg, resolved, n))
	{
		return ir;
	}
	if let Some(s) = scalar_of(input, resolved) {
		return StructIr::from_scalar(s);
	}
	if let Some((spec, _)) = &n.specializer
		&& reg.is_transparent_of(n, spec.as_str())
		&& let Some(inner) = crate::specializer::specialization_use(n, crate::specializer::VALUE)
	{
		return StructIr::alias(Type::ref_fixed(inner.target, None));
	}
	if !n.fields.is_empty() {
		let fields = n
			.fields
			.iter()
			.map(|(k, t)| Field::named(k.clone(), Type::ref_fixed(t.target, None)))
			.collect();
		return StructIr::nominal(Type::product(fields));
	}
	StructIr::alias(Type::unit())
}

pub fn expr_uses_param(
	expr: &crate::codec::IrExpr,
	param_vars: &BTreeSet<crate::codec::VarId>,
) -> bool {
	struct Finder<'a> {
		param_vars: &'a BTreeSet<crate::codec::VarId>,
		found: bool,
	}
	impl crate::codec::IrVisitor for Finder<'_> {
		fn visit_expr(&mut self, expr: &crate::codec::IrExpr) {
			if self.found {
				return;
			}
			match expr {
				crate::codec::IrExpr::Param(_) => {
					self.found = true;
				}
				crate::codec::IrExpr::Var(v) if self.param_vars.contains(v) => {
					self.found = true;
				}
				_ => crate::codec::walk_expr(self, expr),
			}
		}
	}
	let mut f = Finder {
		param_vars,
		found: false,
	};
	expr.accept(&mut f);
	f.found
}

pub fn collect_pattern_vars(pat: &crate::codec::IrPattern, out: &mut BTreeSet<crate::codec::VarId>) {
	use crate::codec::IrPattern;
	match pat {
		IrPattern::Wildcard | IrPattern::Const(_) | IrPattern::Lit(_) | IrPattern::None => {}
		IrPattern::Bind(v, _) => {
			out.insert(*v);
		}
		IrPattern::At(v, _, inner) => {
			out.insert(*v);
			collect_pattern_vars(inner, out);
		}
		IrPattern::Wrap(inner) | IrPattern::Some(inner) => collect_pattern_vars(inner, out),
		IrPattern::Variant { payloads, .. } => {
			for p in payloads {
				collect_pattern_vars(p, out);
			}
		}
		IrPattern::Record { fields } => {
			for (_, p) in fields {
				collect_pattern_vars(p, out);
			}
		}
	}
}

pub fn block_is_fail(blk: &crate::codec::Block) -> bool {
	blk.stmts
		.iter()
		.any(|s| matches!(s, crate::codec::Stmt::Do(crate::codec::Op::Fail(_))))
}

pub fn block_diverges(blk: &crate::codec::Block) -> bool {
	use crate::codec::{Op, Stmt};
	let Some(last) = blk.stmts.last() else {
		return false;
	};
	match last {
		Stmt::Do(Op::Fail(_)) | Stmt::Break(_) | Stmt::Continue => true,
		Stmt::Do(Op::If {
			then_blk, else_blk, ..
		}) => block_diverges(then_blk) && block_diverges(else_blk),
		Stmt::Do(Op::Match { arms, .. }) => {
			!arms.is_empty() && arms.iter().all(|(_, b)| block_diverges(b))
		}
		_ => false,
	}
}

pub fn repeat_decode_min_size(
	elab: &Elaborator,
	codec: &'static str,
	body: &crate::codec::Block,
) -> usize {
	use crate::codec::{CodecRuntime, Op, Stmt};
	let rt = CodecRuntime::new(elab);
	let mut total = 0usize;
	for stmt in &body.stmts {
		let op = match stmt {
			Stmt::Let { op, .. } | Stmt::Do(op) => op,
			_ => continue,
		};
		match op {
			Op::CallDecode { ty, codec: c, .. } if *c == codec => {
				total = total.saturating_add(rt.min_size(codec, *ty));
			}
			Op::WithContext { body: inner, .. } => {
				total = total.saturating_add(repeat_decode_min_size(elab, codec, inner));
			}
			_ => {}
		}
	}
	total
}

/// Collect variables whose byte contents (not just length) are inspected in `root`,
/// so `Mode::Size` captures real bytes for those `CaptureEncode(Bytes)` bindings
/// (e.g. protobuf implicit scalar zero-checks including `-0.0`).
pub fn collect_byte_inspected_vars(root: &crate::codec::Block) -> BTreeSet<crate::codec::VarId> {
	use crate::codec::{IrExpr, IrVisitor, VarId, walk_expr};
	struct Finder(BTreeSet<VarId>);
	impl Finder {
		fn mark(&mut self, e: &IrExpr) {
			match e {
				IrExpr::Var(v) => {
					self.0.insert(*v);
				}
				IrExpr::AsBytes(inner) => self.mark(inner),
				_ => {}
			}
		}
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			match expr {
				IrExpr::AnyNonZero(b)
				| IrExpr::AnyMaskedNonZero { bytes: b, .. }
				| IrExpr::StartsWith { bytes: b, .. } => self.mark(b),
				IrExpr::BytesCmp { lhs, rhs, .. } => {
					self.mark(lhs);
					self.mark(rhs);
				}
				_ => {}
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder(BTreeSet::new());
	root.accept(&mut f);
	f.0
}

pub fn var_used_in_expr(var: crate::codec::VarId, expr: &crate::codec::IrExpr) -> bool {
	use crate::codec::{IrExpr, IrVisitor, VarId, walk_expr};
	struct Finder {
		target: VarId,
		found: bool,
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
	};
	expr.accept(&mut f);
	f.found
}

pub fn var_used_in_stmts_or_expr(
	var: crate::codec::VarId,
	stmts: &[crate::codec::Stmt],
	ret: &crate::codec::IrExpr,
) -> bool {
	use crate::codec::{IrExpr, IrVisitor, VarId, walk_expr};
	struct Finder {
		target: VarId,
		found: bool,
	}
	impl IrVisitor for Finder {
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
	};
	for s in stmts {
		f.visit_stmt(s);
		if f.found {
			return true;
		}
	}
	ret.accept(&mut f);
	f.found
}

/// Like `var_used_in_stmts_or_expr`, but ignores operands that `Mode::Size` does not emit
/// (`Op::Guard`, `Op::Fail`, `Op::WriteFixed.val`, `Op::WriteBits.val`, `Op::CallEncode.args`).
pub fn var_used_in_size_stmts(
	var: crate::codec::VarId,
	stmts: &[crate::codec::Stmt],
	ret: &crate::codec::IrExpr,
) -> bool {
	use crate::codec::{IrExpr, IrVisitor, Op, VarId, walk_expr, walk_op};
	struct Finder {
		target: VarId,
		found: bool,
		in_real_encode: bool,
	}
	impl IrVisitor for Finder {
		fn visit_op(&mut self, op: &Op) {
			if self.found {
				return;
			}
			if self.in_real_encode {
				walk_op(self, op);
				return;
			}
			match op {
				Op::Guard { .. } | Op::Fail(_) | Op::WriteFixed { .. } => {}
				Op::WriteBits { count, .. } => self.visit_expr(count),
				Op::CallEncode { val, .. } => self.visit_expr(val),
				Op::CaptureEncode {
					wire: crate::specializer::Wire::Bytes,
					body,
				} => {
					let prev = self.in_real_encode;
					self.in_real_encode = true;
					self.visit_block(body);
					self.in_real_encode = prev;
				}
				_ => walk_op(self, op),
			}
		}
		fn visit_expr(&mut self, expr: &IrExpr) {
			if self.found {
				return;
			}
			if matches!(expr, IrExpr::Var(v) if *v == self.target) {
				self.found = true;
				return;
			}
			walk_expr(self, expr);
		}
	}
	let mut f = Finder {
		target: var,
		found: false,
		in_real_encode: false,
	};
	for s in stmts {
		f.visit_stmt(s);
		if f.found {
			return true;
		}
	}
	ret.accept(&mut f);
	f.found
}

/// Match `Stmt::Do(Op::CallEncode { ty, codec, val, args })` where `args` is empty and
/// `val` (unwrapping `Number` / `Coerce`) is `IrExpr::Len(IrExpr::Var(buf_var))`.
pub fn match_len_encode_stmt(
	stmt: &crate::codec::Stmt,
	buf_var: crate::codec::VarId,
) -> Option<(TypeId, &'static str)> {
	use crate::codec::{IrExpr, Op, Stmt};
	let Stmt::Do(Op::CallEncode {
		ty,
		codec,
		val,
		args,
	}) = stmt
	else {
		return None;
	};
	if !args.is_empty() {
		return None;
	}
	let mut cur = val;
	loop {
		match cur {
			IrExpr::Number { val: inner, .. } | IrExpr::Coerce { val: inner, .. } => cur = inner,
			IrExpr::Len(inner) if matches!(inner.as_ref(), IrExpr::Var(v) if *v == buf_var) => {
				return Some((*ty, *codec));
			}
			_ => return None,
		}
	}
}

pub fn negate_cmp(op: crate::codec::CmpOp) -> crate::codec::CmpOp {
	use crate::codec::CmpOp;
	match op {
		CmpOp::Eq => CmpOp::Ne,
		CmpOp::Ne => CmpOp::Eq,
		CmpOp::Lt => CmpOp::Ge,
		CmpOp::Le => CmpOp::Gt,
		CmpOp::Gt => CmpOp::Le,
		CmpOp::Ge => CmpOp::Lt,
	}
}

fn matching_quote(bytes: &[u8], start: usize) -> Option<usize> {
	let mut i = start + 1;
	while i < bytes.len() {
		match bytes[i] {
			b'\\' => i += 2,
			b'"' => return Some(i),
			_ => i += 1,
		}
	}
	None
}

fn matching_close(bytes: &[u8], start: usize) -> Option<usize> {
	let (open, close) = match bytes[start] {
		b'(' => (b'(', b')'),
		b'[' => (b'[', b']'),
		b'{' => (b'{', b'}'),
		_ => return None,
	};
	let mut depth = 0usize;
	let mut i = start;
	while i < bytes.len() {
		match bytes[i] {
			b'"' => {
				i = matching_quote(bytes, i)? + 1;
				continue;
			}
			c if c == open => depth += 1,
			c if c == close => {
				depth -= 1;
				if depth == 0 {
					return Some(i);
				}
			}
			_ => {}
		}
		i += 1;
	}
	None
}

/// True if `s` is a single primary/postfix expression that never needs outer parentheses
/// in postfix (`.foo()`), cast (`as T`), unary (`&x`/`*x`/`!x`), or binary (`x op y`) position.
pub fn is_atomic_expr(s: &str, rust: bool) -> bool {
	let s = s.trim();
	if s.is_empty() {
		return false;
	}
	let bytes = s.as_bytes();
	if matches!(bytes[0], b'(' | b'{' | b'[') && matching_close(bytes, 0) == Some(bytes.len() - 1) {
		return true;
	}
	if bytes[0] == b'"' && matching_quote(bytes, 0) == Some(bytes.len() - 1) {
		return true;
	}
	let mut i = 0;
	while i < bytes.len() {
		match bytes[i] {
			b'(' | b'[' | b'{' => {
				let Some(close) = matching_close(bytes, i) else {
					return false;
				};
				i = close + 1;
			}
			b'"' => {
				let Some(close) = matching_quote(bytes, i) else {
					return false;
				};
				i = close + 1;
			}
			b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'$' => {
				i += 1;
			}
			b'.' => {
				if bytes.get(i + 1) == Some(&b'.') {
					return false;
				}
				i += 1;
			}
			b':' if rust => {
				if bytes.get(i + 1) == Some(&b':') {
					i += 2;
				} else {
					return false;
				}
			}
			b'?' if rust => {
				i += 1;
			}
			b'!' if rust => {
				if i > 0 && matches!(bytes.get(i + 1), Some(b'(' | b'[' | b'{')) {
					i += 1;
				} else {
					return false;
				}
			}
			_ => return false,
		}
	}
	true
}

/// True if `s` needs no outer parens as a binary/comparison operand (atomic, or unary `*atom` in Rust).
pub fn is_bin_operand(s: &str, rust: bool) -> bool {
	let s = s.trim();
	if is_atomic_expr(s, rust) {
		return true;
	}
	if rust && let Some(rest) = s.strip_prefix('*') {
		return is_atomic_expr(rest, true);
	}
	false
}

/// True if `expr` can be negated cleanly without wrapping in `!(...)`.
pub fn can_negate_cleanly(expr: &crate::codec::ir::IrExpr) -> bool {
	use crate::codec::ir::IrExpr;
	match expr {
		IrExpr::Not(_) | IrExpr::IntCmp { .. } | IrExpr::IsSome(_) => true,
		IrExpr::And(a, b) => can_negate_cleanly(a) && can_negate_cleanly(b),
		_ => false,
	}
}

/// True if `expr` binds tighter than `&&` / `||` in both Rust and JS, needing no outer parens inside a logical op.
pub fn is_logic_operand(expr: &crate::codec::ir::IrExpr) -> bool {
	use crate::codec::ir::IrExpr;
	matches!(
		expr,
		IrExpr::IntCmp { .. }
			| IrExpr::FloatCmp { .. }
			| IrExpr::Eq(..)
			| IrExpr::BytesCmp { .. }
			| IrExpr::Not(_)
			| IrExpr::IsSome(_)
			| IrExpr::AnyNonZero(_)
			| IrExpr::AnyMaskedNonZero { .. }
			| IrExpr::StartsWith { .. }
			| IrExpr::ListContains { .. }
			| IrExpr::Var(_)
			| IrExpr::Const(_)
			| IrExpr::RecordField { .. }
			| IrExpr::TupleGet { .. }
	)
}
