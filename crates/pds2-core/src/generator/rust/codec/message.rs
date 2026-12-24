use anyhow::{Result, anyhow, bail};
use genco::lang::rust;
use genco::prelude::*;

use crate::ast::Ident;
use crate::codec::shape::{
	Merge, appends, extends, fixed_scalar, keyed, merges, reads_everything, skips_field, until_empty,
};
use crate::codec::{
	Block, CmpOp, CodecError, CodecIr, Endian, IntRange, IrConst, IrExpr, IrPattern, IrType, Op, Stmt,
	VarId, const_int_of,
};
use crate::generator::layout;
use crate::specializer::RustBacking;
use crate::specializer::{CodecCx, Scalar};
use crate::struct_ir::SparseField;

use super::RustEmitter;

fn one_arm(stmts: Vec<rust::Tokens>) -> rust::Tokens {
	match stmts.as_slice() {
		[value] => quote!($(value.clone()),),
		_ => layout::block(stmts),
	}
}

impl RustEmitter<'_, '_> {
	/// Messages are written with the keys they are read by.
	pub(super) fn find_keys(&mut self, decode: &Block) {
		self.keys = decode.stmts.iter().find_map(|s| match s {
			Stmt::Do(Op::Loop { body }) => {
				Some(keyed(&self.rt, self.ctx.codec(), until_empty(body)?)?.ty)
			}
			_ => None,
		});
		if self.keys.is_some() {
			(self.used).extend(super::MESSAGE_FUNCTIONS.iter().map(|s| (*s).to_owned()));
		}
	}

	/// Functions reading fields into a value which may have some already.
	pub(super) fn extending(
		mut self,
		ir: &CodecIr,
		fields: Vec<(Ident, VarId)>,
	) -> Result<rust::Tokens> {
		self.find_keys(&ir.decode);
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
					&& let Some(name) = self.fields.get(v).cloned() =>
				{
					let flag = self.declare(&format!("has_{}", name.as_str()));
					head.push(quote!(let mut $(&flag) = false;));
					self.required.insert(*v, flag.clone());
					missing.push((flag, err));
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
					head.push(quote!(let mut $(&ident) = Vec::new();));
					self.bind(*var, ident, ty.clone(), false);
				}
				stmt => stmts.push(stmt.clone()),
			}
		}
		let ret = IrExpr::Const(IrConst::Unit);
		let looped = (stmts.iter().position(|s| matches!(s, Stmt::Do(Op::Loop { .. }))))
			.ok_or_else(|| anyhow!("a message is read field by field"))?;
		let rest = stmts.split_off(looped + 1);
		let stream = self.emit_block_stmts(&Block {
			stmts,
			ret: ret.clone(),
		})?;
		let body = self.emit_block_stmts(&Block { stmts: rest, ret })?;
		let check_ty = &rust::import("crate::pds::protobuf", "Check");
		let all = quote!($check_ty::All);
		let checks = missing
			.into_iter()
			.map(|(flag, err)| {
				let err = self.emit_error(err)?;
				Ok(quote! {
					if check == $(&all) && !$flag {
						return Err($err);
					}
				})
			})
			.collect::<Result<Vec<_>>>()?;

		let ctx = self.ctx;
		let (_, _, presult) = ctx.io();
		let args = (ctx.code.args_param)();
		let checked = !checks.is_empty() || self.gathered.values().any(|late| *late);
		let io = if layout::text(&stream).is_empty() { "_input" } else { "input" };
		let out_name = match self.fields.is_empty() {
			true => "_out",
			false => "out",
		};
		let (input, generics, bounds) = match ctx.io.backing {
			Some(RustBacking::Shared { .. }) => (quote!($(ctx.io.input())), quote!(), quote!()),
			_ => (ctx.input(), ctx.de_generics(), ctx.de_where()),
		};
		let signature = |head: rust::Tokens, more: Vec<rust::Tokens>, ret: rust::Tokens| {
			let params = std::iter::once(quote!($io: &mut $(&input)))
				.chain((!args.is_empty()).then(|| args.clone()))
				.chain(more)
				.collect();
			let head = quote!($head$(&generics));
			layout::signature(head, params, quote!($[' ']-> $(&presult)<$ret>$(&bounds)), 0)
		};
		let this = quote!(&mut $(ctx.this()));
		let call = |f: &str, more: Vec<rust::Tokens>| {
			let first = match f {
				"deserialize_into" | "deserialize_parts" => quote!(std::slice::from_mut($io)),
				_ => quote!($io),
			};
			let args = std::iter::once(first)
				.chain((!args.is_empty()).then(|| quote!(args)))
				.chain(more)
				.collect();
			layout::call(quote!($(ctx.func(f))), args)
		};
		let read = match checked {
			true => layout::lines(
				head.into_iter()
					.chain([quote!(for input in inputs $(layout::block(vec![stream])))])
					.chain([body])
					.chain(checks)
					.chain([quote!(Ok(()))]),
			),
			false => layout::lines(head.into_iter().chain([stream, body, quote!(Ok(()))])),
		};
		let extend = quote!(pub fn $(ctx.func("deserialize_extend")));
		let (first, inner, check) = if checked {
			let params = std::iter::once(quote!(inputs: &mut [$(&input)]))
				.chain((!args.is_empty()).then(|| args.clone()))
				.chain([quote!($out_name: $(&this)), quote!(check: $check_ty)])
				.collect();
			let parts = layout::signature(
				quote!(pub fn $(ctx.func("deserialize_parts"))$(&generics)),
				std::iter::once(quote!(inputs: &mut [$(&input)]))
					.chain((!args.is_empty()).then(|| args.clone()))
					.chain([quote!(check: $check_ty)])
					.collect(),
				quote!($[' ']-> $(&presult)<$(ctx.this())>$(&bounds)),
				0,
			);
			let guard = match ctx.core.names.guarded(ctx.core.id) {
				true => quote!($(rust::import("crate::pds::stack", "check").qualified())()?;),
				false => quote!(),
			};
			let into = layout::signature(
				quote!(pub fn $(ctx.func("deserialize_into"))$(&generics)),
				params,
				quote!($[' ']-> $(&presult)<()>$(&bounds)),
				0,
			);
			(
				quote! {
					$into {
						$read
					}

					$parts {
						let mut out = Ty::default();
						$guard
						$(ctx.func("deserialize_into"))(inputs, $(if !args.is_empty() => args,$[' '])&mut out, check)?;
						Ok(out)
					}

					$(signature(extend, vec![quote!($out_name: $this)], quote!(()))) {
						$(call("deserialize_into", vec![quote!($out_name), quote!($check_ty::Nested)]))
					}
				},
				"deserialize_parts",
				vec![all.clone()],
			)
		} else {
			(
				quote! {
					$(signature(extend, vec![quote!($out_name: $this)], quote!(()))) {
						$read
					}
				},
				"deserialize_extend",
				vec![],
			)
		};
		let de = signature(
			quote!(pub fn $(ctx.func("deserialize"))),
			vec![],
			ctx.this(),
		);
		let body = match checked {
			true => call(inner, check),
			false => quote! {
				let mut out = Ty::default();
				$(call(inner, vec![quote!(&mut out)]))?;
				Ok(out)
			},
		};
		Ok(quote! {
			$first

			$de {
				$body
			}
		})
	}

	/// Numbers of a repeated field which came at once.
	pub(super) fn emit_packed_field(&mut self, body: &[Stmt]) -> Option<(rust::Tokens, bool)> {
		let [
			Stmt::Let {
				var,
				op: Op::CallDecode { ty, codec, .. },
				..
			},
			Stmt::Assign {
				var: list,
				val: IrExpr::ListPush { item, .. },
			},
		] = body
		else {
			return None;
		};
		if !matches!(item.as_ref(), IrExpr::Var(v) if v == var) || !self.fields.contains_key(list) {
			return None;
		}
		let numbers = fixed_scalar(&self.rt, *ty, codec)
			.is_some_and(|n| n.endian == Endian::Le && n.scalar != Scalar::Bool);
		let read = rust::import("crate::pds::protobuf", match numbers {
			true => "packed",
			false => "reserve_varints",
		});
		let io = self.io_ident.as_str();
		let place = self.field_place(*list);
		Some(match numbers {
			true => (quote!($read($io, &mut $place)?;), true),
			false => (quote!($read($io, &mut $place);), false),
		})
	}

	/// What is done for every part of an input until nothing is left of it.
	pub(super) fn emit_stream(&mut self, body: &[Stmt], ret: &IrExpr) -> Result<rust::Tokens> {
		let Some(keys) = keyed(&self.rt, self.ctx.codec(), body) else {
			return self.emit_block_stmts(&Block {
				stmts: body.to_vec(),
				ret: ret.clone(),
			});
		};
		let io = self.io_ident.clone();
		let read_key = rust::import("crate::pds::protobuf", "read_key");
		let Some(bound) = keys.wire else {
			let skip = rust::import("crate::pds::protobuf", "skip");
			return Ok(quote! {
				let (_, wire) = $read_key($(&io))?;
				$skip($(&io), wire)?;
			});
		};
		self.scoped(|em| {
			let (number, wire) = (em.declare("number"), em.declare("wire"));
			em.bind(bound, wire.clone(), IrType::Int(IntRange::U8), false);
			em.range_env.set_var(bound, IntRange::new(0, 7));
			let mut arms = Vec::new();
			for (pat, blk) in keys.arms {
				if skips_field(blk) {
					let skip = rust::import("crate::pds::protobuf", "skip");
					arms.push(quote!(_ => $skip($(&io), $(&wire))?,));
					continue;
				}
				let IrPattern::Const(IrConst::Int(n)) = pat else {
					bail!("a field is selected by {pat:?}");
				};
				if *n == 0 {
					continue;
				}
				let body = em.emit_field(blk)?;
				arms.push(quote!($(n.to_string()) => $(layout::block(vec![body]))));
			}
			Ok(layout::lines([
				quote!(let ($(&number), $wire) = $read_key($io)?;),
				quote!(match $number $(layout::block(arms))),
			]))
		})
	}

	fn emit_field(&mut self, blk: &Block) -> Result<rust::Tokens> {
		let [
			Stmt::Do(Op::If {
				cond,
				then_blk,
				else_blk,
			}),
			rest @ ..,
		] = blk.stmts.as_slice()
		else {
			return self.emit_block_stmts(blk);
		};
		let (Some((Stmt::Continue, then)), []) =
			(then_blk.stmts.split_last(), else_blk.stmts.as_slice())
		else {
			return self.emit_block_stmts(blk);
		};
		let cond = self.emit_bool(cond)?;
		let part = |stmts: &[Stmt]| Block {
			stmts: stmts.to_vec(),
			ret: IrExpr::Const(IrConst::Unit),
		};
		let then = self.emit_block_stmts(&part(then))?;
		let other = self.emit_block_stmts(&part(rest))?;
		Ok(quote!(if $cond $(layout::block(vec![then])) else $(layout::block(vec![other]))))
	}

	pub(super) fn field_idiom(
		&mut self,
		blk: &Block,
		i: usize,
		out: &mut Vec<rust::Tokens>,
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
			let len = rust::import("crate::pds::protobuf", "len");
			let io = self.io_ident.clone();
			if !matches!(chunk, IrExpr::Var(v) if self.inlined.remove(v).is_some()) {
				bail!("a part of a message is read by its length");
			}
			if self.gathered.get(&var) == Some(&true) {
				let parts = (self.vars.get(&var))
					.ok_or_else(|| anyhow!("unbound mutable IR variable {var:?}"))?;
				out.push(quote!($(parts.ident.as_str()).push($len($io)?);));
				return Ok(Some(1));
			}
			let stmt = (self.merged.get(&var).cloned())
				.ok_or_else(|| anyhow!("parts gathered by {var:?} are not read"))?;
			let merge = merges(&stmt).expect("only merges are kept");
			out.push(self.emit_merge(&merge, quote!(&mut $len($io)?))?);
			if let Some(flag) = self.required.get(&merge.field) {
				out.push(quote!($(flag.as_str()) = true;));
			}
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
			let expect = rust::import("crate::pds::protobuf", "expect");
			let wire = self.emit_expr(lhs)?;
			out.push(quote!($expect($(wire.tokens), $(expected.to_string()))?;));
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
				let item = self.emit_expr(item)?;
				let item = self.as_owned(item)?;
				let place = self.field_place(*var);
				out.push(quote!($place.push($item);));
			}
			IrExpr::Some(value) => {
				let value = self.emit_expr(value)?;
				let value = self.as_owned(value)?;
				out.push(self.set_field(*var, value)?);
				if let Some(flag) = self.required.get(var) {
					out.push(quote!($(flag.as_str()) = true;));
				}
			}
			other => bail!("a field is set to {other:?}"),
		}
		Ok(Some(1))
	}

	fn field_place(&self, var: VarId) -> rust::Tokens {
		let name = &self.fields[&var];
		quote!(out.$(self.ctx.core.field(name.as_str())))
	}

	/// The field of the group a variable is one of, its enum and variant.
	fn oneof(&self, var: VarId) -> Option<(String, String, String)> {
		let name = self.fields.get(&var)?;
		let sir = self.struct_ir(self.ctx.core.id);
		match sir.ty.find_sparse_field(name)? {
			SparseField::Oneof { group, .. } => Some((
				self.ctx.core.field(group.as_str()),
				self.ctx.core.member_type(group.as_str()),
				self.ctx.core.variant(name.as_str()),
			)),
			_ => None,
		}
	}

	fn set_field(&self, var: VarId, value: rust::Tokens) -> Result<rust::Tokens> {
		let name = &self.fields[&var];
		let value = self.ctx.core.slot_new(name, value);
		if let Some((group, ty, variant)) = self.oneof(var) {
			return Ok(quote!(out.$group = Some($ty::$variant($value));));
		}
		let place = self.field_place(var);
		let sir = self.struct_ir(self.ctx.core.id);
		Ok(match sir.ty.find_sparse_field(name) {
			Some(SparseField::Optional { .. }) => quote!($place = Some($value);),
			_ => quote!($place = $value;),
		})
	}

	fn emit_cleared(
		&mut self,
		cleared: &[VarId],
		rest: &[Stmt],
		out: &mut Vec<rust::Tokens>,
	) -> Result<()> {
		let mut groups: Vec<(String, String)> = Vec::new();
		for var in cleared {
			if let Some((group, ty, _)) = self.oneof(*var) {
				if !groups.iter().any(|(g, _)| *g == group) {
					groups.push((group, ty));
				}
			} else if self.fields.contains_key(var) {
				let place = self.field_place(*var);
				out.push(quote!($place = Default::default();));
			} else if let Some(info) = self.vars.get(var) {
				let ident = info.ident.clone();
				out.push(self.emit_dropped(*var, &ident)?);
			}
		}
		for (group, ty) in groups {
			let of_group = |v: &VarId| self.oneof(*v).is_some_and(|(g, ..)| g == group);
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
			let kept: Vec<rust::Tokens> = self
				.fields
				.keys()
				.filter(|v| of_group(v) && !cleared.contains(v))
				.filter_map(|v| self.oneof(*v))
				.map(|(_, _, variant)| quote!(Some($(ty.as_str())::$variant(_))))
				.collect();
			let clear = quote!(out.$(group.as_str()) = None;);
			out.push(match kept.is_empty() {
				true => clear,
				false => quote! {
					if !matches!(out.$(group.as_str()), $(for k in kept join( | ) => $k)) {
						$clear
					}
				},
			});
		}
		Ok(())
	}

	/// Reads one part of a message into the field which has its other parts already.
	fn emit_merge(&mut self, merge: &Merge<'_>, from: rust::Tokens) -> Result<rust::Tokens> {
		let new = self.decode_call(&merge.inner, from.clone())?;
		let set = self.set_field(merge.field, quote!($new?))?;
		let names = self.ctx.core.names;
		let callee = names.codec_fn(merge.inner.ty, "deserialize_extend", Some(merge.inner.codec));
		let extend = self.reads_into(merge, callee, from, vec![])?;
		Ok(self.emit_apply(merge, |into, _| extend(into), layout::block(vec![set])))
	}

	/// Reads all parts of a message, its required fields being those of any part.
	fn emit_gathered(&mut self, merge: &Merge<'_>) -> Result<rust::Tokens> {
		let parts = (self.vars.get(&merge.gathered).cloned())
			.ok_or_else(|| anyhow!("unbound mutable IR variable {:?}", merge.gathered))?
			.ident;
		let into = |em: &mut Self, check: rust::Tokens| em.into_parts(merge, quote!(&mut $(&parts)), check);
		let old = into(self, quote!(check.within(true)))?;
		let new = self.read_parts(merge, quote!(&mut $(&parts)), quote!(check.within(false)))?;
		let set = self.set_field(merge.field, new)?;
		let direct = into(self, quote!(check))?;
		let apply = self.emit_apply(
			merge,
			|into, direct_field| match direct_field {
				true => direct(into),
				false => old(into),
			},
			layout::block(vec![set]),
		);
		let flag = match self.required.get(&merge.field) {
			Some(flag) => quote!($(flag.as_str()) = true;),
			None => quote!(),
		};
		Ok(quote!(if !$parts.is_empty() $(layout::block(vec![apply, flag]))))
	}

	/// Parts of a message replaced by another one are read as well.
	fn emit_dropped(&mut self, var: VarId, parts: &str) -> Result<rust::Tokens> {
		let stmt = (self.merged.get(&var).cloned())
			.ok_or_else(|| anyhow!("parts gathered by {var:?} are not read"))?;
		let merge = merges(&stmt).expect("only merges are kept");
		let check = rust::import("crate::pds::protobuf", "Check");
		let read = self.read_parts(
			&merge,
			quote!(&mut std::mem::take(&mut $parts)),
			quote!($check::None),
		)?;
		Ok(quote!($read;))
	}

	fn read_parts(
		&mut self,
		merge: &Merge<'_>,
		parts: rust::Tokens,
		check: rust::Tokens,
	) -> Result<rust::Tokens> {
		let ty = merge.inner.nominal.unwrap_or(merge.inner.ty);
		let passed: Vec<rust::Tokens> = self.passed_args(ty, merge.inner.args)?.into_iter().collect();
		let names = self.ctx.core.names;
		let callee = names.codec_fn(merge.inner.ty, "deserialize_parts", Some(merge.inner.codec));
		let args = [vec![parts], passed, vec![check]].concat();
		Ok(quote!($(layout::call(callee, args))?))
	}

	fn into_parts(
		&mut self,
		merge: &Merge<'_>,
		parts: rust::Tokens,
		check: rust::Tokens,
	) -> Result<impl Fn(rust::Tokens) -> Vec<rust::Tokens> + use<>> {
		let names = self.ctx.core.names;
		let callee = names.codec_fn(merge.inner.ty, "deserialize_into", Some(merge.inner.codec));
		self.reads_into(merge, callee, parts, vec![check])
	}

	fn reads_into(
		&mut self,
		merge: &Merge<'_>,
		callee: rust::Tokens,
		from: rust::Tokens,
		more: Vec<rust::Tokens>,
	) -> Result<impl Fn(rust::Tokens) -> Vec<rust::Tokens> + use<>> {
		let ty = merge.inner.nominal.unwrap_or(merge.inner.ty);
		let passed: Vec<rust::Tokens> = self.passed_args(ty, merge.inner.args)?.into_iter().collect();
		let guarded = self.ctx.core.names.guarded(ty);
		Ok(move |into: rust::Tokens| {
			let args = [vec![from.clone()], passed.clone(), vec![into], more.clone()].concat();
			let call = layout::call(callee.clone(), args);
			let mut stmts = Vec::new();
			if guarded {
				let check = rust::import("crate::pds::stack", "check").qualified();
				stmts.push(quote!($check()?;));
			}
			stmts.push(quote!($call?));
			stmts
		})
	}

	/// Reads into the value a field has, or does `new` when it has none.
	fn emit_apply(
		&self,
		merge: &Merge<'_>,
		read: impl Fn(rust::Tokens, bool) -> Vec<rust::Tokens>,
		new: rust::Tokens,
	) -> rust::Tokens {
		let name = &self.fields[&merge.field];
		let boxed = self.ctx.core.boxed(name);
		let place = self.field_place(merge.field);
		let value = match boxed {
			true => quote!(&mut **v),
			false => quote!(v),
		};
		let sir = self.struct_ir(self.ctx.core.id);
		match (sir.ty.find_sparse_field(name), self.oneof(merge.field)) {
			(_, Some((group, ty, variant))) => quote! {
				match &mut out.$group {
					Some($ty::$variant(v)) => $(one_arm(read(value, false)))
					_ => $new
				}
			},
			(Some(SparseField::Optional { .. }), _) => quote! {
				match &mut $place {
					Some(v) => $(one_arm(read(value, false)))
					None => $new
				}
			},
			_ => {
				let into = match boxed {
					true => quote!(&mut *$place),
					false => quote!(&mut $place),
				};
				quote!($(layout::lines(read(into, true)));)
			}
		}
	}
}
