use anyhow::Result;
use genco::lang::rust;
use genco::prelude::*;
use pds2_core::ast::Ident;
use pds2_core::generator::layout;
use pds2_core::hir::TypeId;
use pds2_core::lang::js;
use pds2_core::mir::{TypeKind, TypeMap};
use pds2_core::specializer::eval::{bits_of, signed, width};
use pds2_core::specializer::{TsCx, Scalar, RustCx};
use pds2_specializer_protodef::container;

use crate::choice;
use crate::natives::{UintShape, uint_range, uint_shape};
use crate::pattern::{pattern_arg, size_arg};

enum Node {
	Void,
	Uint {
		shape: UintShape,
	},
	Spare {
		size: usize,
	},
	Fixed {
		bits: u64,
		len: usize,
	},
	Container {
		ty: TypeId,
		fields: Vec<(Ident, Node)>,
	},
	Choice {
		ty: TypeId,
		arms: Vec<ChoiceArm>,
		fixed_width: Option<usize>,
	},
}

struct ChoiceArm {
	name: Ident,
	bits: u64,
	bits_len: usize,
	payload: Option<Node>,
}

pub(crate) struct PackedPlan {
	octets: usize,
	root: Node,
}

fn resolve_alias(types: &TypeMap, mut id: TypeId) -> Option<TypeId> {
	while let TypeKind::Alias(t) = &types[id].kind {
		if !t.args.is_empty() {
			return None;
		}
		id = t.target;
	}
	Some(id)
}

fn analyze_node(
	types: &TypeMap,
	boxed: &dyn Fn(TypeId, &Ident) -> bool,
	id: TypeId,
	offset: usize,
	total_bits: usize,
) -> Option<(Node, Option<usize>)> {
	let id = resolve_alias(types, id)?;
	if types.is_void(id) {
		return Some((Node::Void, Some(0)));
	}
	let def = &types[id];
	if !def.params.is_empty() {
		return None;
	}
	let TypeKind::Native(native) = &def.kind else {
		return None;
	};
	let (spec, _) = native.specializer.as_ref()?;
	match spec.as_str() {
		"uint" => {
			let shape = uint_shape(native).ok()?;
			let w = shape.size as usize;
			if offset + w > total_bits {
				return None;
			}
			Some((Node::Uint { shape }, Some(w)))
		}
		"spare" => {
			let size = size_arg(native, "size").ok()?;
			if offset + size > total_bits {
				return None;
			}
			Some((Node::Spare { size }, Some(size)))
		}
		"fixed" => {
			let pat = pattern_arg(native, "bits").ok()?;
			if pat.lh() {
				return None;
			}
			let len = pat.len();
			let bits = pat.bits_u64()?;
			if offset + len > total_bits {
				return None;
			}
			Some((Node::Fixed { bits, len }, Some(len)))
		}
		"container" => {
			let fields = container::view(native)?;
			let mut cur = Some(offset);
			let mut out = Vec::with_capacity(fields.len());
			for f in fields {
				let off = cur?;
				if f.load_from.is_some() || !f.ty.args.is_empty() || boxed(id, f.name) {
					return None;
				}
				let (node, w) = analyze_node(types, boxed, f.ty.target, off, total_bits)?;
				cur = w.map(|w| off + w);
				out.push((f.name.clone(), node));
			}
			Some((
				Node::Container {
					ty: id,
					fields: out,
				},
				cur.map(|end| end - offset),
			))
		}
		"choice" => {
			let arms = choice::arms(native).ok()?;
			let mut uniform_w: Option<Option<usize>> = None;
			let mut out = Vec::with_capacity(arms.len());
			for arm in arms {
				if arm.bits.lh() || !arm.ty.args.is_empty() || boxed(id, arm.name) {
					return None;
				}
				let bits_len = arm.bits.len();
				let bits = arm.bits.bits_u64()?;
				if offset + bits_len > total_bits {
					return None;
				}
				let (payload, w) = if types.is_void(arm.ty.target) {
					(None, Some(bits_len))
				} else {
					let (node, pw) =
						analyze_node(types, boxed, arm.ty.target, offset + bits_len, total_bits)?;
					(Some(node), pw.map(|pw| bits_len + pw))
				};
				uniform_w = match uniform_w {
					None => Some(w),
					Some(prev) if prev == w => Some(prev),
					Some(_) => Some(None),
				};
				out.push(ChoiceArm {
					name: arm.name.clone(),
					bits,
					bits_len,
					payload,
				});
			}
			let fixed_width = uniform_w.flatten();
			Some((
				Node::Choice {
					ty: id,
					arms: out,
					fixed_width,
				},
				fixed_width,
			))
		}
		_ => None,
	}
}

pub(crate) fn plan_rust(
	ctx: &RustCx,
	octets: usize,
	inner: TypeId,
) -> Option<PackedPlan> {
	if !(1..=8).contains(&octets) {
		return None;
	}
	let total_bits = octets * 8;
	let boxed = |owner: TypeId, slot: &Ident| ctx.core.names.boxed(owner, slot);
	let (root, _) = analyze_node(ctx.core.types, &boxed, inner, 0, total_bits)?;
	Some(PackedPlan { octets, root })
}

pub(crate) fn plan_ts(
	ctx: &TsCx,
	octets: usize,
	inner: TypeId,
) -> Option<PackedPlan> {
	if !(1..=4).contains(&octets) {
		return None;
	}
	let total_bits = octets * 8;
	let boxed = |owner: TypeId, slot: &Ident| ctx.core.names.boxed(owner, slot);
	let (root, _) = analyze_node(ctx.core.types, &boxed, inner, 0, total_bits)?;
	Some(PackedPlan { octets, root })
}

fn rust_acc_ty(octets: usize) -> (&'static str, usize) {
	match octets {
		1 => ("u8", 1),
		2 => ("u16", 2),
		3..=4 => ("u32", 4),
		5..=8 => ("u64", 8),
		_ => unreachable!(),
	}
}

fn rust_prim(s: Scalar) -> &'static str {
	match s {
		Scalar::I8 => "i8",
		Scalar::U8 => "u8",
		Scalar::I16 => "i16",
		Scalar::U16 => "u16",
		Scalar::I32 => "i32",
		Scalar::U32 => "u32",
		Scalar::I64 => "i64",
		Scalar::U64 => "u64",
		Scalar::Bool => "bool",
		Scalar::F32 => "f32",
		Scalar::F64 => "f64",
		Scalar::String => "String",
		Scalar::Bytes => "Vec<u8>",
	}
}

fn mask_u64(bits: usize) -> u64 {
	if bits >= 64 {
		u64::MAX
	} else {
		(1u64 << bits) - 1
	}
}

fn rust_ser_node(
	ctx: &RustCx,
	node: &Node,
	val: rust::Tokens,
	is_ref: bool,
	offset: usize,
	total_bits: usize,
	acc_ty: &str,
	depth: usize,
) -> (rust::Tokens, usize) {
	let deref = |v: &rust::Tokens| if is_ref { quote!(*$v) } else { quote!($v) };
	match node {
		Node::Void => (quote!(), 0),
		Node::Spare { size } => (quote!(), *size),
		Node::Fixed { bits, len } => {
			let shift = total_bits - offset - len;
			let tok = if *bits == 0 {
				quote!()
			} else if shift == 0 {
				quote!(__acc |= $(format!("{bits}_{acc_ty}"));)
			} else {
				quote!(__acc |= $(format!("{bits}_{acc_ty}")) << $(shift.to_string());)
			};
			(tok, *len)
		}
		Node::Uint { shape } => {
			let w = shape.size as usize;
			let shift = total_bits - offset - w;
			let fits = match shape.scalar {
				Scalar::Bool => true,
				s => Some(shape.size) == width(s),
			};
			let (lo, hi) = uint_range(shape);
			let v = deref(&val);
			let check = (!fits).then(|| {
				quote! {
					if !($(lo.to_string())..=$(hi.to_string())).contains(&($(&v) as i128)) {
						return Err($(ctx.core.thrown("ValueOutOfRange").expect("checked by the caller")) {}.into());
					}
				}
			});
			let bits_expr = match shape.scalar {
				Scalar::Bool => quote!($acc_ty::from($v)),
				s if signed(s) => {
					let mask = format!("{:#x}_{acc_ty}", bits_of(-1, shape.size));
					quote!((($v as i64 as $acc_ty) & $mask))
				}
				_ => quote!(($v as $acc_ty)),
			};
			let put = if shift == 0 {
				quote!(__acc |= $bits_expr;)
			} else {
				quote!(__acc |= $bits_expr << $(shift.to_string());)
			};
			let out = match check {
				Some(c) => quote! {
					$c
					$put
				},
				None => put,
			};
			(out, w)
		}
		Node::Container { ty, fields } => {
			let mut cur = offset;
			let mut stmts = Vec::new();
			for (fname, fnode) in fields {
				let rfield = ctx.core.names.field(*ty, fname.as_str());
				let (stmt, w) = rust_ser_node(
					ctx,
					fnode,
					quote!($(&val).$rfield),
					false,
					cur,
					total_bits,
					acc_ty,
					depth + 1,
				);
				cur += w;
				if !stmt.is_empty() {
					stmts.push(stmt);
				}
			}
			(
				quote!($(for s in stmts join($['\r']) => $s)),
				cur - offset,
			)
		}
		Node::Choice {
			ty,
			arms,
			fixed_width,
		} => {
			let ty_path = ctx.core.names.ty(*ty);
			let bind = format!("__v{depth}");
			let mut arm_toks = Vec::new();
			for arm in arms {
				let vname = ctx.core.names.variant(*ty, arm.name.as_str());
				let shift = total_bits - offset - arm.bits_len;
				let put_tag = if arm.bits == 0 {
					quote!()
				} else if shift == 0 {
					quote!(__acc |= $(format!("{}_{acc_ty}", arm.bits));)
				} else {
					quote!(__acc |= $(format!("{}_{acc_ty}", arm.bits)) << $(shift.to_string());)
				};
				match &arm.payload {
					None => {
						arm_toks.push(quote! {
							$(&ty_path)::$vname => {
								$put_tag
							}
						});
					}
					Some(pnode) => {
						let (body, _) = rust_ser_node(
							ctx,
							pnode,
							quote!($(&bind)),
							true,
							offset + arm.bits_len,
							total_bits,
							acc_ty,
							depth + 1,
						);
						arm_toks.push(quote! {
							$(&ty_path)::$vname($(&bind)) => {
								$put_tag
								$body
							}
						});
					}
				}
			}
			let scr = if is_ref { val } else { quote!(&$val) };
			(
				quote! {
					match $scr {
						$(for a in arm_toks join($['\r']) => $a)
					}
				},
				fixed_width.unwrap_or(0),
			)
		}
	}
}

fn rust_de_node(
	ctx: &RustCx,
	node: &Node,
	offset: usize,
	total_bits: usize,
	acc_ty: &str,
) -> (rust::Tokens, usize) {
	let invalid = |error: &str| quote!($(rust::import("crate::pds", "Error"))::from($(rust::import("crate::pds", error)) {}).into());
	match node {
		Node::Void => (quote!(()), 0),
		Node::Spare { size } => (quote!(()), *size),
		Node::Fixed { bits, len } => {
			let shift = total_bits - offset - len;
			let mask = format!("{:#x}_{acc_ty}", mask_u64(*len));
			let extracted = if shift == 0 {
				quote!(__acc & $mask)
			} else {
				quote!((__acc >> $(shift.to_string())) & $mask)
			};
			(
				quote! {
					{
						if ($extracted) != $(format!("{bits}_{acc_ty}")) {
							return Err($(ctx.core.thrown("FixedBitsMismatch").expect("checked by the caller")) {}.into());
						}
					}
				},
				*len,
			)
		}
		Node::Uint { shape } => {
			let w = shape.size as usize;
			let shift = total_bits - offset - w;
			let mask = format!("{:#x}_{acc_ty}", mask_u64(w));
			let extracted = if shift == 0 && w == total_bits {
				quote!(__acc)
			} else if shift == 0 {
				quote!(__acc & $mask)
			} else {
				quote!((__acc >> $(shift.to_string())) & $mask)
			};
			let prim = rust_prim(shape.scalar);
			let expr = match shape.scalar {
				Scalar::Bool => quote!(($extracted) != 0),
				s if signed(s) => {
					let sshift = (64 - shape.size).to_string();
					quote!((((($extracted) as u64) << $(&sshift)) as i64 >> $sshift) as $prim)
				}
				_ => quote!(($extracted) as $prim),
			};
			(expr, w)
		}
		Node::Container { ty, fields } => {
			let ty_path = ctx.core.names.ty(*ty);
			let mut cur = offset;
			let mut parts = Vec::new();
			for (fname, fnode) in fields {
				let rfield = ctx.core.names.field(*ty, fname.as_str());
				let (expr, w) = rust_de_node(ctx, fnode, cur, total_bits, acc_ty);
				cur += w;
				parts.push(layout::field(&rfield, expr));
			}
			(layout::record(ty_path, parts), cur - offset)
		}
		Node::Choice {
			ty,
			arms,
			fixed_width,
		} => {
			let ty_path = ctx.core.names.ty(*ty);
			let mut branches = Vec::new();
			for (i, arm) in arms.iter().enumerate() {
				let vname = ctx.core.names.variant(*ty, arm.name.as_str());
				let shift = total_bits - offset - arm.bits_len;
				let mask = format!("{:#x}_{acc_ty}", mask_u64(arm.bits_len));
				let extracted = if shift == 0 {
					quote!(__acc & $mask)
				} else {
					quote!((__acc >> $(shift.to_string())) & $mask)
				};
				let value = match &arm.payload {
					None => quote!($(&ty_path)::$vname),
					Some(pnode) => {
						let (expr, _) =
							rust_de_node(ctx, pnode, offset + arm.bits_len, total_bits, acc_ty);
						quote!($(&ty_path)::$vname($expr))
					}
				};
				let kw = if i == 0 { "if" } else { "else if" };
				branches.push(quote! {
					$kw ($extracted) == $(format!("{}_{acc_ty}", arm.bits)) {
						$value
					}
				});
			}
			(
				quote! {
					{
						$(for b in branches join($[' ']) => $b) else {
							return Err($(invalid("NoArmMatched")));
						}
					}
				},
				fixed_width.unwrap_or(0),
			)
		}
	}
}

pub(crate) fn gen_rust(
	ctx: &RustCx,
	plan: &PackedPlan,
) -> Result<(rust::Tokens, rust::Tokens, rust::Tokens)> {
	let total_bits = plan.octets * 8;
	ctx.core.thrown_id("ValueOutOfRange")?;
	ctx.core.thrown_id("FixedBitsMismatch")?;
	let (acc_ty, acc_bytes) = rust_acc_ty(plan.octets);
	let (ser_body, _) = rust_ser_node(ctx, &plan.root, quote!(_0), true, 0, total_bits, acc_ty, 0);
	let write_acc = if plan.octets == 1 {
		quote!(output.write(&[__acc]);)
	} else if plan.octets == acc_bytes {
		quote!(output.write(&__acc.to_be_bytes());)
	} else {
		let skip = (acc_bytes - plan.octets).to_string();
		quote! {
			let __bytes = __acc.to_be_bytes();
			output.write(&__bytes[$skip..]);
		}
	};
	let ser = quote! {
		let mut __acc: $acc_ty = 0;
		$ser_body
		$write_acc
		Ok(())
	};

	let read_acc = if plan.octets == 1 {
		quote!(let __acc = input.exact::<1>()?[0];)
	} else if plan.octets == acc_bytes {
		quote!(let __acc = $acc_ty::from_be_bytes(input.exact()?);)
	} else {
		let n = plan.octets.to_string();
		quote! {
			let __raw: [u8; $n] = input.exact()?;
			let mut __acc: $acc_ty = 0;
			for __b in __raw {
				__acc = (__acc << 8) | ($acc_ty::from(__b));
			}
		}
	};
	let (de_expr, _) = rust_de_node(ctx, &plan.root, 0, total_bits, acc_ty);
	let de = quote! {
		$read_acc
		Ok($de_expr)
	};
	let size = quote!($(plan.octets.to_string()));
	Ok((ser, de, size))
}

fn ts_ser_node(
	ctx: &TsCx,
	node: &Node,
	val: js::Tokens,
	offset: usize,
	total_bits: usize,
	depth: usize,
) -> (js::Tokens, usize) {
	match node {
		Node::Void => (quote!(), 0),
		Node::Spare { size } => (quote!(), *size),
		Node::Fixed { bits, len } => {
			let shift = total_bits - offset - len;
			let tok = if *bits == 0 {
				quote!()
			} else if shift == 0 {
				quote!(__acc = (__acc | $(bits.to_string())) >>> 0;)
			} else {
				quote!(__acc = (__acc | ($(bits.to_string()) << $(shift.to_string()))) >>> 0;)
			};
			(tok, *len)
		}
		Node::Uint { shape } => {
			let w = shape.size as usize;
			let shift = total_bits - offset - w;
			let (lo, hi) = uint_range(shape);
			let mask = format!("{:#x}", bits_of(-1, shape.size));
			let (check, bits_expr) = match shape.scalar {
				Scalar::Bool => (quote!(), quote!(($val ? 1 : 0))),
				Scalar::U64 | Scalar::I64 => (
					quote!(if ($(&val) < $(format!("{lo}n")) || $(&val) > $(format!("{hi}n"))) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange").expect("checked by the caller"), "Error"))(); }),
					quote!((Number($val) & $mask)),
				),
				s if signed(s) => (
					quote!(if ($(&val) < $(lo.to_string()) || $(&val) > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange").expect("checked by the caller"), "Error"))(); }),
					quote!(($val & $mask)),
				),
				_ => (
					quote!(if ($(&val) < 0 || $(&val) > $(hi.to_string())) { throw new $(ctx.core.names.item(ctx.core.thrown_id("ValueOutOfRange").expect("checked by the caller"), "Error"))(); }),
					quote!(($val & $mask)),
				),
			};
			let put = if shift == 0 {
				quote!(__acc = (__acc | $bits_expr) >>> 0;)
			} else {
				quote!(__acc = (__acc | ($bits_expr << $(shift.to_string()))) >>> 0;)
			};
			let out = if check.is_empty() {
				put
			} else {
				quote! {
					$check
					$put
				}
			};
			(out, w)
		}
		Node::Container { ty, fields } => {
			let mut cur = offset;
			let mut stmts = Vec::new();
			for (fname, fnode) in fields {
				let tfield = ctx.core.names.field(*ty, fname.as_str());
				let (stmt, w) = ts_ser_node(
					ctx,
					fnode,
					quote!($(&val).$tfield),
					cur,
					total_bits,
					depth + 1,
				);
				cur += w;
				if !stmt.is_empty() {
					stmts.push(stmt);
				}
			}
			(quote!($(for s in stmts join($['\r']) => $s)), cur - offset)
		}
		Node::Choice {
			ty,
			arms,
			fixed_width,
		} => {
			let bind = format!("__v{depth}");
			let mut cases = Vec::new();
			for arm in arms {
				let kind = quoted(ctx.core.names.variant(*ty, arm.name.as_str()));
				let shift = total_bits - offset - arm.bits_len;
				let put_tag = if arm.bits == 0 {
					quote!()
				} else if shift == 0 {
					quote!(__acc = (__acc | $(arm.bits.to_string())) >>> 0;)
				} else {
					quote!(__acc = (__acc | ($(arm.bits.to_string()) << $(shift.to_string()))) >>> 0;)
				};
				match &arm.payload {
					None => {
						cases.push(quote! {
							case $kind: {
								$put_tag
								break;
							}
						});
					}
					Some(pnode) => {
						let (body, _) = ts_ser_node(
							ctx,
							pnode,
							quote!($(&bind)),
							offset + arm.bits_len,
							total_bits,
							depth + 1,
						);
						cases.push(quote! {
							case $kind: {
								const $(&bind) = $(&val).value;
								$put_tag
								$body
								break;
							}
						});
					}
				}
			}
			(
				quote! {
					switch ($(&val).kind) {
						$(for c in cases join($['\r']) => $c)
					}
				},
				fixed_width.unwrap_or(0),
			)
		}
	}
}

fn ts_de_node(
	ctx: &TsCx,
	node: &Node,
	offset: usize,
	total_bits: usize,
) -> (js::Tokens, usize) {
	let perror = &ctx.core.runtime("errors");
	match node {
		Node::Void => (quote!(null), 0),
		Node::Spare { size } => (quote!(null), *size),
		Node::Fixed { bits, len } => {
			let shift = total_bits - offset - len;
			let mask = format!("{:#x}", mask_u64(*len));
			let extracted = if shift == 0 {
				quote!((__acc & $mask) >>> 0)
			} else {
				quote!((__acc >>> $(shift.to_string())) & $mask)
			};
			(
				quote! {
					(() => {
						if (($extracted) !== $(bits.to_string())) {
							throw new $(ctx.core.names.item(ctx.core.thrown_id("FixedBitsMismatch").expect("checked by the caller"), "Error"))();
						}
						return null;
					})()
				},
				*len,
			)
		}
		Node::Uint { shape } => {
			let w = shape.size as usize;
			let shift = total_bits - offset - w;
			let mask = format!("{:#x}", mask_u64(w));
			let extracted = if shift == 0 && w == 32 {
				quote!(__acc >>> 0)
			} else if shift == 0 {
				quote!((__acc & $mask) >>> 0)
			} else {
				quote!((__acc >>> $(shift.to_string())) & $mask)
			};
			let expr = match shape.scalar {
				Scalar::Bool => quote!(($extracted) !== 0),
				Scalar::U64 => quote!(BigInt($extracted)),
				Scalar::I64 => quote!(BigInt.asIntN($(shape.size.to_string()), BigInt($extracted))),
				s if signed(s) => {
					if shape.size == 32 {
						quote!(($extracted) | 0)
					} else {
						let sign = format!("{:#x}", 1u64 << (shape.size - 1));
						let full = format!("{:#x}", 1u64 << shape.size);
						quote!((($(&extracted)) >= $sign ? ($(&extracted)) - $full : ($extracted)))
					}
				}
				_ => extracted,
			};
			(expr, w)
		}
		Node::Container { ty, fields } => {
			let mut cur = offset;
			let mut parts = Vec::new();
			for (fname, fnode) in fields {
				let tfield = ctx.core.names.field(*ty, fname.as_str());
				let (expr, w) = ts_de_node(ctx, fnode, cur, total_bits);
				cur += w;
				parts.push(layout::field(&tfield, expr));
			}
			(layout::record(quote!(), parts), cur - offset)
		}
		Node::Choice {
			ty,
			arms,
			fixed_width,
		} => {
			let mut branches = Vec::new();
			for arm in arms {
				let kind = quoted(ctx.core.names.variant(*ty, arm.name.as_str()));
				let shift = total_bits - offset - arm.bits_len;
				let mask = format!("{:#x}", mask_u64(arm.bits_len));
				let extracted = if shift == 0 {
					quote!((__acc & $mask) >>> 0)
				} else {
					quote!((__acc >>> $(shift.to_string())) & $mask)
				};
				let value = match &arm.payload {
					None => quote!({ kind: $kind }),
					Some(pnode) => {
						let (expr, _) = ts_de_node(ctx, pnode, offset + arm.bits_len, total_bits);
						quote!({ kind: $kind, value: $expr })
					}
				};
				branches.push(quote! {
					if (($extracted) === $(arm.bits.to_string())) {
						return $value;
					}
				});
			}
			(
				quote! {
					((): $(ctx.core.names.ty(*ty)) => {
						$(for b in branches join($['\r']) => $b)
						throw new $perror.NoArmMatched.Error();
					})()
				},
				fixed_width.unwrap_or(0),
			)
		}
	}
}

pub(crate) fn gen_ts(
	ctx: &TsCx,
	plan: &PackedPlan,
) -> Result<(js::Tokens, js::Tokens, js::Tokens)> {
	let total_bits = plan.octets * 8;
	ctx.core.thrown_id("ValueOutOfRange")?;
	ctx.core.thrown_id("FixedBitsMismatch")?;
	let (ser_body, _) = ts_ser_node(ctx, &plan.root, quote!(_0), 0, total_bits, 0);
	let mut write_bytes = Vec::new();
	for i in (0..plan.octets).rev() {
		if i == 0 {
			write_bytes.push(quote!(output.write_byte(__acc & 0xff);));
		} else {
			write_bytes.push(quote!(output.write_byte((__acc >>> $((i * 8).to_string())) & 0xff);));
		}
	}
	let ser = quote! {
		let __acc = 0;
		$ser_body
		$(for w in write_bytes join($['\r']) => $w)
	};

	let read_acc = if plan.octets == 1 {
		quote!(const __acc = input.read();)
	} else {
		let mut stmts = vec![quote!(let __acc = 0;)];
		for _ in 0..plan.octets {
			stmts.push(quote!(__acc = ((__acc << 8) | input.read()) >>> 0;));
		}
		quote!($(for s in stmts join($['\r']) => $s))
	};
	let de = if let Node::Choice { ty, arms, .. } = &plan.root {
		let perror = &ctx.core.runtime("errors");
		let mut branches = Vec::new();
		for arm in arms {
			let kind = quoted(ctx.core.names.variant(*ty, arm.name.as_str()));
			let shift = total_bits - arm.bits_len;
			let mask = format!("{:#x}", mask_u64(arm.bits_len));
			let extracted = if shift == 0 {
				quote!((__acc & $mask) >>> 0)
			} else {
				quote!((__acc >>> $(shift.to_string())) & $mask)
			};
			let value = match &arm.payload {
				None => quote!({ kind: $kind }),
				Some(pnode) => {
					let (expr, _) = ts_de_node(ctx, pnode, arm.bits_len, total_bits);
					quote!({ kind: $kind, value: $expr })
				}
			};
			branches.push(quote! {
				if (($extracted) === $(arm.bits.to_string())) {
					return $value;
				}
			});
		}
		quote! {
			$read_acc
			$(for b in branches join($['\r']) => $b)
			throw new $perror.NoArmMatched.Error();
		}
	} else {
		let (de_expr, _) = ts_de_node(ctx, &plan.root, 0, total_bits);
		quote! {
			$read_acc
			return $de_expr;
		}
	};
	let size = quote!($(plan.octets.to_string()));
	Ok((ser, de, size))
}
