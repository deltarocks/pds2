use anyhow::{Context as _, Result, anyhow, ensure};
use pds2_core::ast::Ident;
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::VALUE;
use pds2_core::specializer::eval::{Scope, Target, Val, const_eq};
use pds2_core::specializer::expr::describe;
use pds2_core::specializer::reflect::{count_arg, list_of, native_variant, use_of};
use pds2_specializer_protodef::container;

use crate::pattern::Pattern;

pub use pds2_specializer_bits::{Encoder, Encoding, Input, Output, read, register_encoder, skip};

pub fn choose(input: &Input, patterns: &[&Pattern]) -> Result<usize> {
	let at = input.position();
	let shown = || {
		patterns
			.iter()
			.map(|p| p.shown())
			.collect::<Vec<_>>()
			.join(" | ")
	};
	let strs: Vec<_> = patterns.iter().map(|p| p.bitslice()).collect();
	let chosen = match patterns.first().is_some_and(|p| p.lh()) {
		true => pds_bits_runtime::csn1::choose_lh(input, &strs),
		false => pds_bits_runtime::csn1::choose(input, &strs),
	};
	chosen.map_err(|e| {
		let text = match e {
			pds_bits_runtime::Error::NotEnoughData(_) => {
				format!("bit {at}: the input ends inside {{ {} }}", shown())
			}
			_ => format!("bit {at}: none of {{ {} }} matches", shown()),
		};
		anyhow::Error::new(e).context(text)
	})
}

pub struct Container;

impl Encoder for Container {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		container::view(native)
			.into_iter()
			.flatten()
			.map(|f| cx.min_size(f.ty.target))
			.fold(0, usize::saturating_add)
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let fields = container::view(v.native).ok_or_else(|| anyhow!("malformed container"))?;
		let scope = v.scope();
		for f in &fields {
			cx.field(v.id, v.c, v.args, f.name)
				.and_then(|value| cx.encode_use(f.ty, &value, &scope, out))
				.with_context(|| format!("field {:?}", f.name))?;
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let fields = container::view(t.native).ok_or_else(|| anyhow!("malformed container"))?;
		let mut read: Vec<(Ident, Expr)> = Vec::new();
		for f in &fields {
			let scope = Scope {
				fields: &read,
				..t.scope()
			};
			let value = cx
				.decode_use(f.ty, &scope, input)
				.with_context(|| format!("field {:?}", f.name))?;
			read.push((f.name.clone(), value));
		}
		let scope = Scope {
			fields: &read,
			..t.scope()
		};
		for f in &fields {
			let Some(from) = f.load_from else {
				continue;
			};
			let expected = cx
				.typed(cx.eval(from, &scope)?, f.ty.target)
				.with_context(|| format!("virtual field {:?}", f.name))?;
			let (_, got) = read
				.iter()
				.find(|(n, _)| n == f.name)
				.expect("every field was read");
			ensure!(
				const_eq(got, &expected),
				"virtual field {:?} reads {}, but its value source gives {}",
				f.name,
				describe(got),
				describe(&expected)
			);
		}
		let stored = read
			.iter()
			.filter(|(n, _)| fields.iter().any(|f| f.name == n && f.load_from.is_none()))
			.cloned()
			.collect();
		Ok(Construction::Record(stored))
	}
}

pub struct Array;

impl Encoder for Array {
	fn min_size(&self, cx: &Encoding, _id: TypeId, native: &mir::NativeType) -> usize {
		match native_variant(native) {
			"inline" => use_of(native, "Count").map_or(0, |c| cx.min_size(c.target)),
			_ => 0,
		}
	}
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()> {
		let items = list_of(v.c)?;
		let scope = v.scope();
		if native_variant(v.native) == "inline" {
			let count = use_of(v.native, "Count")?;
			let n = cx.number(count.target, items.len() as i128)?;
			cx.encode_use(count, &n, &scope, out).context("count")?;
		} else {
			count_arg(v, items.len())?;
		}
		let value = use_of(v.native, VALUE)?;
		for (i, item) in items.iter().enumerate() {
			cx.encode_use(value, item, &scope, out)
				.with_context(|| format!("item {i}"))?;
		}
		Ok(())
	}
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction> {
		let n = if native_variant(t.native) == "inline" {
			let count = use_of(t.native, "Count")?;
			let n = cx.decode_use(count, &t.scope(), input).context("count")?;
			cx.count(&n).context("count")?
		} else {
			let n = t
				.args
				.get(&Ident::new("count"))
				.or_else(|| {
					t.native
						.ref_args
						.iter()
						.find(|(n, _)| n.as_str() == "count")
						.map(|(_, e)| e)
				})
				.ok_or_else(|| anyhow!("{} has no count argument", cx.name(t.id)))?;
			cx.count(n).context("count")?
		};
		let value = use_of(t.native, VALUE)?;
		let items = (0..n)
			.map(|i| {
				cx.decode_use(value, &t.scope(), input)
					.with_context(|| format!("item {i}"))
			})
			.collect::<Result<_>>()?;
		Ok(Construction::List(items))
	}
}
