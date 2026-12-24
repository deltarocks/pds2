use anyhow::{Result, anyhow, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::shape::{
	Implicit, Merge, ZeroTest, appends, extends, keyed, merges, reads_everything, skips_field,
	until_empty,
};
use crate::codec::{
	Block, CmpOp, CodecError, CodecIr, IntRange, IrConst, IrExpr, IrPattern, IrType, Op, Stmt,
	VarId, const_int_of,
};
use crate::generator::layout;
use crate::lang::js;
use crate::specializer::{CodecCx, Direction, Scalar};
use crate::struct_ir::{FieldDefault, SparseField};

use super::stmt::Tail;
use super::{TsEmitter, js_atom};

impl TsEmitter<'_, '_> {
	/// Messages are written with the keys they are read by.
	pub(super) fn find_keys(&mut self, decode: &Block) {
		self.keys = decode.stmts.iter().find_map(|s| match s {
			Stmt::Do(Op::Loop { body }) => {
				Some(keyed(&self.rt, self.ctx.codec(), until_empty(body)?)?.ty)
			}
			_ => None,
		});
	}

	/// Functions reading fields into a value which may have some already.
	pub(super) fn extending(
		mut self,
		ir: &CodecIr,
		fields: Vec<(Ident, VarId)>,
	) -> Result<js::Tokens> {
		self.ctx.own_io(Direction::Input)?;
		self.find_keys(&ir.decode);
		self.used.insert("out".to_owned());
		let sir = self.struct_ir(self.ctx.core.id);
		let mut defaults = Vec::new();
		for (name, _) in &fields {
			if let Some(SparseField::Direct {
				ty,
				default: Some(default),
			}) = sir.ty.find_sparse_field(name)
			{
				let variant = match default {
					FieldDefault::Variant(v) => Some(v),
					FieldDefault::Zero => None,
				};
				let zero = self.ts_zero_default(ty, variant);
				defaults.push(layout::field(&self.ctx.core.field(name.as_str()), zero));
			}
		}
		self.fields = fields.into_iter().map(|(name, var)| (var, name)).collect();
		self.merged = (ir.decode.stmts.iter())
			.filter_map(|s| Some((merges(s)?.gathered, s.clone())))
			.collect();
		let mut head = Vec::new();
		let mut missing = Vec::new();
		let mut stmts = Vec::new();
		for stmt in &ir.decode.stmts {
			match stmt {
				Stmt::Do(Op::Guard {
					cond: IrExpr::IsSome(e),
					err,
				}) if let IrExpr::Var(v) = e.as_ref()
					&& self.fields.contains_key(v) =>
				{
					missing.push((self.field_place(*v), err));
				}
				Stmt::LetMut { var, .. }
					if self.fields.contains_key(var) || self.gathered.get(var) == Some(&false) => {}
				Stmt::LetMut {
					var,
					name,
					ty: ty @ IrType::Option(_),
					..
				} => {
					let ident = self.declare(name);
					head.push(quote!(const $(&ident): $(self.ctx.core.runtime("Input"))[] = [];));
					self.bind(*var, ident, ty.clone());
				}
				stmt => stmts.push(stmt.clone()),
			}
		}
		let ret = IrExpr::Const(IrConst::Unit);
		let looped = (stmts.iter().position(|s| matches!(s, Stmt::Do(Op::Loop { .. }))))
			.ok_or_else(|| anyhow!("a message is read field by field"))?;
		let rest = stmts.split_off(looped + 1);
		let stream = Block {
			stmts,
			ret: ret.clone(),
		};
		let stream = self.block(&stream, &Tail::Drop)?;
		let rest = self.block(&Block { stmts: rest, ret }, &Tail::Drop)?;
		let has_required = !missing.is_empty();
		let late = has_required || self.gathered.values().any(|late| *late);
		match late {
			true => head.push(quote!(for (const input of inputs) $(layout::block(stream)))),
			false => head.extend(stream),
		}
		head.extend(rest);
		let checks = missing
			.into_iter()
			.map(|(place, err)| {
				let err = self.emit_error(err)?;
				Ok(quote! {
					if ($place === undefined) {
						throw $err;
					}
				})
			})
			.collect::<Result<Vec<_>>>()?;
		let ctx = self.ctx;
		let args = (ctx.code.args_param)();
		let params = quote!(input: $(ctx.input())$(if !args.is_empty() => , $(&args)));
		let names: Vec<String> = (ctx.core.params.iter())
			.map(|(n, _)| ctx.core.arg(n.as_str()))
			.collect();
		let extend = &ctx.func("deserialize_extend");
		if has_required {
			head.push(quote!(if (check === "all") $(layout::block(checks))));
		}
		let out = match has_required {
			true => layout::assign(quote!(const out), layout::record(quote!(), defaults), 1, quote!($[' ']as Ty;)),
			false => layout::assign(quote!(const out: Ty), layout::record(quote!(), defaults), 1, quote!(;)),
		};
		if late {
			let into = &ctx.func("deserialize_into");
			let parts = &ctx.func("deserialize_parts");
			let protobuf = &ctx.core.runtime("protobuf");
			let given = quote!($(for n in names => , $n));
			return Ok(quote! {
				export function $into(inputs: $(ctx.input())[]$(if !args.is_empty() => , $(&args)), out: Ty, check: $protobuf.Check): void $(layout::block(head))

				export function $extend($(&params), out: Ty): void {
					$into([input]$(&given), out, "nested");
				}

				export function $parts(inputs: $(ctx.input())[]$(if !args.is_empty() => , $(&args)), check: $protobuf.Check): Ty {
					$out
					$into(inputs$(&given), out, check);
					return out;
				}

				export function $(ctx.func("deserialize"))($params): Ty {
					return $parts([input]$given, "all");
				}
			});
		}
		let de = layout::lines([
			out,
			quote!($extend(input$(for n in names => , $n), out);),
			quote!(return out;),
		]);
		Ok(quote! {
			export function $extend($(&params), out: Ty): void $(layout::block(head))

			export function $(ctx.func("deserialize"))($params): Ty {
				$de
			}
		})
	}

	/// What is done for every part of an input until nothing is left of it.
	pub(super) fn emit_stream(&mut self, body: &[Stmt], ret: &IrExpr) -> Result<Vec<js::Tokens>> {
		let Some(keys) = keyed(&self.rt, self.ctx.codec(), body) else {
			let blk = Block {
				stmts: body.to_vec(),
				ret: ret.clone(),
			};
			return self.block(&blk, &Tail::Drop);
		};
		let io = self.io_ident.clone();
		let protobuf = self.ctx.core.runtime("protobuf");
		let Some(bound) = keys.wire else {
			return Ok(vec![
				quote!(const [, wire] = $(&protobuf).readKey($(&io));),
				quote!($(&protobuf).skip($(&io), wire);),
			]);
		};
		self.scoped(|em| {
			let (number, wire) = (em.declare("number"), em.declare("wire"));
			em.bind(bound, wire.clone(), IrType::Int(IntRange::U8));
			em.range_env.set_var(bound, IntRange::new(0, 7));
			let mut cases = Vec::new();
			for (pat, blk) in keys.arms {
				if skips_field(blk) {
					cases.push(quote! {
						default:
							$(&protobuf).skip($(&io), $(&wire));
					});
					continue;
				}
				let IrPattern::Const(IrConst::Int(n)) = pat else {
					bail!("a field is selected by {pat:?}");
				};
				if *n == 0 {
					continue;
				}
				let mut body = em.emit_field(blk)?;
				body.push(quote!(break;));
				cases.push(quote!(case $(n.to_string()): $(layout::block(body))));
			}
			Ok(vec![
				quote!(const [$(&number), $wire] = $protobuf.readKey($io);),
				quote!(switch ($number) $(layout::block(cases))),
			])
		})
	}

	fn emit_field(&mut self, blk: &Block) -> Result<Vec<js::Tokens>> {
		if let [
			Stmt::Do(Op::If {
				cond,
				then_blk,
				else_blk,
			}),
			rest @ ..,
		] = blk.stmts.as_slice()
			&& let (Some((Stmt::Continue, then)), []) =
				(then_blk.stmts.split_last(), else_blk.stmts.as_slice())
		{
			let part = |stmts: &[Stmt]| Block {
				stmts: stmts.to_vec(),
				ret: IrExpr::Const(IrConst::Unit),
			};
			let cond = self.emit_expr(cond)?.tokens;
			let then = self.block(&part(then), &Tail::Drop)?;
			let other = self.block(&part(rest), &Tail::Drop)?;
			return Ok(vec![quote!(if ($cond) $(layout::block(then)) else $(layout::block(other)))]);
		}
		self.block(blk, &Tail::Drop)
	}

	pub(super) fn field_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<js::Tokens>,
	) -> Result<Option<usize>> {
		if self.fields.is_empty() {
			return Ok(None);
		}
		let stmts = &blk.stmts[i..];
		if let Some(merge) = merges(&stmts[0])
			&& self.fields.contains_key(&merge.field)
			&& reads_everything(&self.rt, merge.inner.ty, merge.inner.codec)
			&& extends(&self.rt, merge.inner.ty, merge.inner.codec)
		{
			if self.gathered.get(&merge.gathered) == Some(&true) {
				out.push(self.emit_gathered(&merge)?);
			}
			return Ok(Some(1));
		}
		if let Some((var, chunk)) = appends(&stmts[0]) {
			let protobuf = self.ctx.core.runtime("protobuf");
			let io = self.io_ident.clone();
			if !matches!(chunk, IrExpr::Var(v) if self.inlined.remove(v).is_some()) {
				bail!("a part of a message is read by its length");
			}
			if self.gathered.get(&var) == Some(&true) {
				let parts = (self.vars.get(&var))
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				out.push(quote!($(parts.ident.as_str()).push($protobuf.len($io));));
				return Ok(Some(1));
			}
			let stmt = (self.merged.get(&var).cloned())
				.ok_or_else(|| anyhow!("parts gathered by {var:?} are not read"))?;
			let merge = merges(&stmt).expect("only merges are kept");
			out.push(self.emit_merge(&merge, quote!($protobuf.len($io)))?);
			return Ok(Some(1));
		}
		if let Stmt::Do(Op::Guard {
			cond: IrExpr::IntCmp {
				op: CmpOp::Eq,
				lhs,
				rhs,
			},
			err: CodecError::Runtime {
				name: "WireTypeMismatch",
				..
			},
		}) = &stmts[0]
			&& let Some(expected) = const_int_of(rhs)
			&& self.keys.is_some()
		{
			let protobuf = self.ctx.core.runtime("protobuf");
			let wire = self.emit_expr(lhs)?.tokens;
			out.push(quote!($protobuf.expect($wire, $(expected.to_string()));));
			return Ok(Some(1));
		}
		let cleared: Vec<VarId> = stmts
			.iter()
			.map_while(|s| match s {
				Stmt::Assign {
					var,
					val: IrExpr::Const(IrConst::None(_)),
				} => Some(*var),
				_ => None,
			})
			.collect();
		if !cleared.is_empty() {
			self.emit_cleared(&cleared, &stmts[cleared.len()..], out)?;
			return Ok(Some(cleared.len()));
		}
		let Stmt::Assign { var, val } = &stmts[0] else {
			return Ok(None);
		};
		if !self.fields.contains_key(var) {
			return Ok(None);
		}
		match val {
			IrExpr::ListPush { item, .. } => {
				let item = self.emit_expr(item)?.tokens;
				self.take_before(out);
				let place = self.field_place(*var);
				out.push(quote!(($place ??= []).push($item);));
			}
			IrExpr::Some(value) => {
				let value = self.emit_expr(value)?.tokens;
				self.take_before(out);
				out.push(self.set_field(*var, value));
			}
			other => bail!("a field is set to {other:?}"),
		}
		Ok(Some(1))
	}

	fn field_place(&self, var: VarId) -> js::Tokens {
		let name = &self.fields[&var];
		quote!(out.$(self.ctx.core.field(name.as_str())))
	}

	/// The field of the group a variable is one of and its kind.
	fn oneof(&self, var: VarId) -> Option<(String, String)> {
		let name = self.fields.get(&var)?;
		let sir = self.struct_ir(self.ctx.core.id);
		match sir.ty.find_sparse_field(name)? {
			SparseField::Oneof { group, .. } => Some((
				self.ctx.core.field(group.as_str()),
				self.ctx.core.variant(name.as_str()),
			)),
			_ => None,
		}
	}

	fn set_field(&self, var: VarId, value: js::Tokens) -> js::Tokens {
		match self.oneof(var) {
			Some((group, kind)) => {
				let fields = vec![
					quote!(kind: $(quoted(kind))),
					layout::field("value", value),
				];
				let value = layout::record(quote!(), fields);
				quote!(out.$group = $value;)
			}
			None => quote!($(self.field_place(var)) = $value;),
		}
	}

	fn emit_cleared(
		&mut self,
		cleared: &[VarId],
		rest: &[Stmt],
		out: &mut Vec<js::Tokens>,
	) -> Result<()> {
		let mut groups: Vec<String> = Vec::new();
		for var in cleared {
			if let Some((group, _)) = self.oneof(*var) {
				if !groups.contains(&group) {
					groups.push(group);
				}
			} else if self.fields.contains_key(var) {
				out.push(quote!(delete $(self.field_place(*var));));
			} else if let Some(info) = self.vars.get(var) {
				let ident = info.ident.clone();
				out.push(self.emit_dropped(*var, &ident)?);
			}
		}
		for group in groups {
			let of_group = |v: &VarId| self.oneof(*v).is_some_and(|(g, _)| g == group);
			let sets = |s: &Stmt| match s {
				Stmt::Assign { var, .. } if of_group(var) => true,
				s => appends(s).is_some_and(|(var, _)| {
					self.gathered.get(&var) == Some(&false)
						&& (self.merged.get(&var).and_then(merges))
							.is_some_and(|merge| of_group(&merge.field))
				}),
			};
			if rest.iter().any(sets) {
				continue;
			}
			let kept: Vec<js::Tokens> = self
				.fields
				.keys()
				.filter(|v| of_group(v) && !cleared.contains(v))
				.filter_map(|v| self.oneof(*v))
				.map(|(_, kind)| quote!(out.$(group.as_str())?.kind !== $(quoted(kind))))
				.collect();
			let clear = quote!(delete out.$(group.as_str()););
			out.push(match kept.is_empty() {
				true => clear,
				false => quote! {
					if ($(for k in kept join( && ) => $k)) {
						$clear
					}
				},
			});
		}
		Ok(())
	}

	/// Reads one part of a message into the field which has its other parts already.
	fn emit_merge(&mut self, merge: &Merge<'_>, from: js::Tokens) -> Result<js::Tokens> {
		let new = self.decode_call(&merge.inner, from.clone())?;
		let set = self.set_field(merge.field, new);
		let extend = self.reads_into(merge, "deserialize_extend", from)?;
		Ok(self.emit_apply(merge, |into| extend(into, None), vec![set]))
	}

	/// Reads all parts of a message, its required fields being those of any part.
	fn emit_gathered(&mut self, merge: &Merge<'_>) -> Result<js::Tokens> {
		let parts = (self.vars.get(&merge.gathered).cloned())
			.ok_or_else(|| anyhow!("unbound mutable IR variable {:?}", merge.gathered))?
			.ident;
		let protobuf = &self.ctx.core.runtime("protobuf");
		let read = self.reads_into(merge, "deserialize_into", quote!($(&parts)))?;
		let new = self.read_parts(merge, quote!($(&parts)), quote!($protobuf.within(check, false)))?;
		let set = self.set_field(merge.field, new);
		let within = quote!($protobuf.within(check, true));
		let apply = self.emit_apply(merge, |into| read(into, Some(within.clone())), vec![set]);
		Ok(quote!(if ($parts.length > 0) $(layout::block(vec![apply]))))
	}

	/// Parts of a message replaced by another one are read as well.
	fn emit_dropped(&mut self, var: VarId, parts: &str) -> Result<js::Tokens> {
		let stmt = (self.merged.get(&var).cloned())
			.ok_or_else(|| anyhow!("parts gathered by {var:?} are not read"))?;
		let merge = merges(&stmt).expect("only merges are kept");
		let read = self.read_parts(&merge, quote!($parts.splice(0)), quote!("none"))?;
		Ok(quote!($read;))
	}

	fn read_parts(
		&mut self,
		merge: &Merge<'_>,
		parts: js::Tokens,
		check: js::Tokens,
	) -> Result<js::Tokens> {
		let ty = merge.inner.nominal.unwrap_or(merge.inner.ty);
		let passed = self.passed_args(ty, merge.inner.args)?;
		let args = [vec![parts], passed, vec![check]].concat();
		let callee = (self.ctx.core.names).codec_fn(
			merge.inner.ty,
			"deserialize_parts",
			Some(merge.inner.codec),
		);
		Ok(layout::call(callee, args))
	}

	fn reads_into(
		&mut self,
		merge: &Merge<'_>,
		callee: &str,
		from: js::Tokens,
	) -> Result<impl Fn(js::Tokens, Option<js::Tokens>) -> js::Tokens + use<>> {
		let callee = (self.ctx.core.names).codec_fn(merge.inner.ty, callee, Some(merge.inner.codec));
		let ty = merge.inner.nominal.unwrap_or(merge.inner.ty);
		let passed = self.passed_args(ty, merge.inner.args)?;
		Ok(move |into: js::Tokens, check: Option<js::Tokens>| {
			let args = std::iter::once(from.clone())
				.chain(passed.clone())
				.chain([into])
				.chain(check)
				.collect();
			quote!($(layout::call(callee.clone(), args));)
		})
	}

	/// Reads into the value a field has, or does `new` when it has none.
	fn emit_apply(
		&self,
		merge: &Merge<'_>,
		read: impl Fn(js::Tokens) -> js::Tokens,
		new: Vec<js::Tokens>,
	) -> js::Tokens {
		match self.oneof(merge.field) {
			Some((group, kind)) => quote! {
				if (out.$(&group)?.kind === $(quoted(kind))) {
					$(read(quote!(out.$(&group).value)))
				} else $(layout::block(new))
			},
			None => {
				let place = self.field_place(merge.field);
				quote! {
					if ($(&place) === undefined) $(layout::block(new)) else {
						$(read(place))
					}
				}
			}
		}
	}

	pub(super) fn not_zero(&mut self, part: &Implicit<'_>) -> Result<js::Tokens> {
		let val = match part.val {
			IrExpr::Coerce { val, .. } => val.as_ref(),
			val => val,
		};
		let place = js_atom(self.emit_expr(val)?.tokens);
		let scalar = self.struct_ir(self.unwrap_transparent(part.ty)).ty.as_scalar();
		Ok(match (part.test, scalar) {
			(_, Some(Scalar::String)) => quote!($place !== $(quoted(""))),
			(ZeroTest::Empty, _) => quote!($place.length > 0),
			(_, Some(Scalar::Bool)) => place,
			(_, Some(Scalar::F32 | Scalar::F64)) => quote!(!Object.is($place, 0)),
			(_, Some(Scalar::I64 | Scalar::U64)) => quote!($place !== 0n),
			(_, Some(_)) => quote!($place !== 0),
			(_, None) => {
				let number = self.ctx.core.names.item(part.ty, "number");
				quote!($number($place) !== 0)
			}
		})
	}
}
