use anyhow::{Result, bail, ensure};
use genco::lang::rust;
use genco::prelude::*;
use pds2_core::codec::shape::each_block;
use pds2_core::codec::{Block, CodecRuntime, ConstructKind, IrExpr, Op, Stmt};
use pds2_core::generator::rust::codec::emit_content;
use pds2_core::specializer::{CodecCx, RustCodecCx};

use crate::Rules;
use crate::code::{Body, asn1, check, tlv_functions};
use crate::tags::own;

fn is_extern(stmt: &Stmt, name: &str) -> bool {
	matches!(stmt, Stmt::Do(Op::Extern { op, .. }) if op.name() == name)
}

/// What is written between the header and the end of an element.
fn written(encode: &Block) -> Result<Block> {
	let [
		head @ ..,
		Stmt::Let {
			op: content, ..
		},
		put,
	] = encode.stmts.as_slice()
	else {
		bail!("an element is written as its content after a header");
	};
	ensure!(
		is_extern(put, "asn1.put_tlv"),
		"content of an element is written after its header"
	);
	let mut stmts = head.to_vec();
	match content {
		Op::CaptureEncode { body, .. } => stmts.extend(body.stmts.iter().cloned()),
		op => stmts.push(Stmt::Do(op.clone())),
	}
	Ok(Block {
		stmts,
		ret: encode.ret.clone(),
	})
}

/// Parts which are sorted before they are written take the same space unsorted.
fn unsorted(written: &Block) -> Block {
	let mut blk = written.clone();
	each_block(&mut blk, &mut |blk| {
		blk.stmts = std::mem::take(&mut blk.stmts)
			.into_iter()
			.flat_map(|stmt| match stmt {
				Stmt::Let {
					op: Op::CaptureEncode { body, .. },
					..
				} => body.stmts,
				Stmt::LetMut { .. } | Stmt::Assign { .. } => vec![],
				stmt if is_extern(&stmt, "asn1.write_set") => vec![],
				stmt => vec![stmt],
			})
			.collect();
	});
	blk
}

/// What is read from the content of an element, which is checked to be all of it by the caller.
fn read(decode: &Block) -> Result<Block> {
	let [
		_,
		Stmt::Let {
			var,
			op: Op::DecodeFrom { body, .. },
			..
		},
	] = decode.stmts.as_slice()
	else {
		bail!("an element is read as its header and then its content");
	};
	let first = |e: &IrExpr| {
		matches!(e, IrExpr::TupleGet { tuple, index: 0 }
			if matches!(tuple.as_ref(), IrExpr::Var(v) if v == var))
	};
	let mut out = body.clone();
	out.stmts.retain(|s| !is_extern(s, "asn1.check_done"));
	out.ret = match &decode.ret {
		e if first(e) => out.ret,
		IrExpr::Construct {
			ty,
			kind: ConstructKind::Wrap(e),
		} if first(e) => IrExpr::Construct {
			ty: *ty,
			kind: ConstructKind::Wrap(Box::new(out.ret)),
		},
		e => bail!("content of an element is read as {e:?}"),
	};
	Ok(out)
}

/// Functions of an element whose content is made of other elements.
pub fn functions(ctx: &RustCodecCx, rules_of: Rules) -> Result<rust::Tokens> {
	check(ctx)?;
	let core = &ctx.core;
	let Some(own) = own(core.types, core.id)? else {
		bail!("{} has no tag", core.types[core.id].name.readable_name());
	};
	let ir = CodecRuntime::new(core.elab).lower(core.id, ctx.codec())?;
	let written = written(&ir.encode)?;
	let content = emit_content(ctx, &written, &unsorted(&written), &read(&ir.decode)?)?;
	let body = Body {
		ser: content.serialize,
		de: quote! {
			$(asn1())::constructed(constructed)?;
			$(content.deserialize)
		},
		size: content.size_of,
	};
	Ok(tlv_functions(ctx, rules_of, own, body))
}
