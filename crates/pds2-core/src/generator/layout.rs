use genco::Tokens;
use genco::lang::{Lang, Rust};
use genco::quote;

use crate::lang::JavaScript;

pub trait Layout: Lang {
	const MAX_WIDTH: usize;
	const CALL_WIDTH: usize;
	const RECORD_WIDTH: usize;
	const ARRAY_WIDTH: usize;
	const MIXED_ARRAYS: bool;
	fn text(t: &Tokens<Self>) -> String;
	fn imports(head: &str) -> String;
}

impl Layout for Rust {
	const MAX_WIDTH: usize = 100;
	const CALL_WIDTH: usize = 60;
	const RECORD_WIDTH: usize = 18;
	const ARRAY_WIDTH: usize = 60;
	const MIXED_ARRAYS: bool = true;
	fn text(t: &Tokens<Self>) -> String {
		t.to_string().unwrap_or_default()
	}
	fn imports(head: &str) -> String {
		super::imports::rust(head)
	}
}

impl Layout for JavaScript {
	const MAX_WIDTH: usize = 80;
	const CALL_WIDTH: usize = 56;
	const RECORD_WIDTH: usize = 72;
	const ARRAY_WIDTH: usize = 72;
	const MIXED_ARRAYS: bool = false;
	fn text(t: &Tokens<Self>) -> String {
		t.to_string().unwrap_or_default()
	}
	fn imports(head: &str) -> String {
		super::imports::javascript(head)
	}
}

pub const TAB: usize = 4;

pub fn use_as(path: String, alias: &str) -> Tokens<Rust> {
	if path.rsplit("::").next() == Some(alias) {
		quote!(pub use $path;)
	} else {
		quote!(pub use $path as $alias;)
	}
}

pub fn sort_uses<L: Layout>(uses: &mut [Tokens<L>]) {
	uses.sort_by_cached_key(|u| super::imports::use_order(&L::text(u)));
}

pub fn text<L: Layout>(t: &Tokens<L>) -> String {
	L::text(t)
}

pub fn text_starts<L: Layout>(t: &Tokens<L>, prefix: &str) -> bool {
	L::text(t).starts_with(prefix)
}

pub fn width<L: Layout>(t: &Tokens<L>) -> Option<usize> {
	let s = L::text(t);
	(!s.contains('\n')).then(|| s.chars().count())
}

pub fn flat_width<L: Layout>(items: &[Tokens<L>], sep: usize) -> Option<usize> {
	let mut total = sep * items.len().saturating_sub(1);
	for item in items {
		total += width(item)?;
	}
	Some(total)
}

fn inline<L: Lang>(out: &mut Tokens<L>, items: Vec<Tokens<L>>, sep: &'static str) {
	for (i, item) in items.into_iter().enumerate() {
		if i > 0 {
			out.append(sep);
			out.space();
		}
		out.append(item);
	}
}

fn vertical<L: Lang>(out: &mut Tokens<L>, items: Vec<Tokens<L>>, trailing: &'static str) {
	out.indent();
	for item in items {
		out.append(item);
		out.append(trailing);
		out.push();
	}
	out.unindent();
}

fn overflows<L: Layout>(items: &[Tokens<L>], max: usize) -> bool {
	let Some((last, init)) = items.split_last() else {
		return false;
	};
	if width(last).is_some() {
		return false;
	}
	let text = L::text(last);
	let first = text.lines().next().unwrap_or_default();
	let opens = first.ends_with('{') || first.ends_with('(') || first.ends_with('[');
	opens && flat_width(init, 2).is_some_and(|w| w + first.len() <= max)
}

pub fn delimited<L: Layout>(
	open: &'static str,
	items: Vec<Tokens<L>>,
	close: &'static str,
	max: usize,
) -> Tokens<L> {
	let mut out = Tokens::new();
	out.append(open);
	if flat_width(&items, 2).is_some_and(|w| w <= max) || overflows(&items, max) {
		inline(&mut out, items, ",");
	} else {
		vertical(&mut out, items, ",");
	}
	out.append(close);
	out
}

pub fn args<L: Layout>(items: Vec<Tokens<L>>) -> Tokens<L> {
	delimited("(", items, ")", L::CALL_WIDTH)
}

pub fn call<L: Layout>(callee: Tokens<L>, items: Vec<Tokens<L>>) -> Tokens<L> {
	let room = L::MAX_WIDTH - TAB - 2;
	let (flat, hang) = match width(&callee) {
		Some(c) if c < room && items.len() == 1 => (room - c, L::CALL_WIDTH.min(room - c)),
		Some(c) if c < room => (L::CALL_WIDTH.min(room - c), L::CALL_WIDTH.min(room - c)),
		_ => (0, 0),
	};
	let mut out = callee;
	out.append("(");
	if flat_width(&items, 2).is_some_and(|w| w <= flat) || overflows(&items, hang) {
		inline(&mut out, items, ",");
	} else {
		vertical(&mut out, items, ",");
	}
	out.append(")");
	out
}

pub fn array<L: Layout>(open: &'static str, items: Vec<Tokens<L>>) -> Tokens<L> {
	array_at(open, items, 2)
}

pub fn array_at<L: Layout>(open: &'static str, items: Vec<Tokens<L>>, indent: usize) -> Tokens<L> {
	let max = match items.as_slice() {
		[_] => L::MAX_WIDTH,
		_ => L::ARRAY_WIDTH,
	};
	let mut out = Tokens::new();
	out.append(open);
	let widths: Vec<Option<usize>> = items.iter().map(width).collect();
	let short =
		L::MIXED_ARRAYS && items.len() > 1 && widths.iter().all(|w| w.is_some_and(|w| w <= 10));
	if flat_width(&items, 2).is_some_and(|w| w <= max) {
		inline(&mut out, items, ",");
	} else if short {
		out.indent();
		let mut col = indent * TAB;
		for (i, (item, w)) in items.into_iter().zip(widths).enumerate() {
			let w = w.unwrap_or(0) + 1;
			if i > 0 {
				if col + 1 + w > L::MAX_WIDTH {
					out.push();
					col = indent * TAB;
				} else {
					out.space();
					col += 1;
				}
			}
			out.append(item);
			out.append(",");
			col += w;
		}
		out.unindent();
	} else {
		vertical(&mut out, items, ",");
	}
	out.append("]");
	out
}

pub fn call_at<L: Layout>(callee: Tokens<L>, items: Vec<Tokens<L>>, used: usize) -> Tokens<L> {
	let fits = match (width(&callee), flat_width(&items, 2)) {
		(Some(c), Some(a)) => used + c + a + 2 <= L::MAX_WIDTH,
		_ => false,
	};
	if fits || items.is_empty() {
		return call(callee, items);
	}
	let mut out = callee;
	out.append(delimited("(", items, ")", 0));
	out
}

pub fn assign<L: Layout>(
	lhs: Tokens<L>,
	rhs: Tokens<L>,
	indent: usize,
	tail: Tokens<L>,
) -> Tokens<L> {
	let text = L::text(&rhs);
	let mut lines = text.lines();
	let first = lines.next().unwrap_or_default().chars().count();
	let single = lines.next().is_none();
	let end = if single { width(&tail).unwrap_or(0) } else { 0 };
	let fits = width(&lhs).is_some_and(|l| indent * TAB + l + 3 + first + end <= L::MAX_WIDTH);
	let mut out = lhs;
	out.space();
	out.append("=");
	if fits {
		out.space();
		out.append(rhs);
		out.append(tail);
		return out;
	}
	out.indent();
	out.append(rhs);
	out.append(tail);
	out.unindent();
	out
}

pub fn field<L: Layout>(name: &str, value: Tokens<L>) -> Tokens<L> {
	let mut out = Tokens::new();
	if L::text(&value) == name {
		out.append(value);
		return out;
	}
	out.append(name.to_owned());
	out.append(":");
	out.space();
	out.append(value);
	out
}

pub fn record<L: Layout>(head: Tokens<L>, fields: Vec<Tokens<L>>) -> Tokens<L> {
	record_within(head, fields, L::RECORD_WIDTH)
}

pub fn record_within<L: Layout>(head: Tokens<L>, fields: Vec<Tokens<L>>, max: usize) -> Tokens<L> {
	let mut out = head;
	if !out.is_empty() {
		out.space();
	}
	out.append("{");
	if fields.is_empty() {
		out.append("}");
		return out;
	}
	if flat_width(&fields, 2).is_some_and(|w| w <= max) {
		out.space();
		inline(&mut out, fields, ",");
		out.space();
	} else {
		vertical(&mut out, fields, ",");
	}
	out.append("}");
	out
}

pub fn block<L: Lang>(stmts: Vec<Tokens<L>>) -> Tokens<L> {
	let mut out = Tokens::new();
	out.append("{");
	let stmts: Vec<Tokens<L>> = stmts.into_iter().filter(|s| !s.is_empty()).collect();
	if !stmts.is_empty() {
		out.indent();
		for s in stmts {
			out.append(s);
			out.push();
		}
		out.unindent();
	}
	out.append("}");
	out
}

pub fn lines<L: Lang>(items: impl IntoIterator<Item = Tokens<L>>) -> Tokens<L> {
	let mut out = Tokens::new();
	for item in items.into_iter().filter(|s| !s.is_empty()) {
		out.append(item);
		out.push();
	}
	out
}

pub fn paragraphs<L: Lang>(items: impl IntoIterator<Item = Tokens<L>>) -> Tokens<L> {
	let mut out = Tokens::new();
	for item in items.into_iter().filter(|s| !s.is_empty()) {
		out.append(item);
		out.line();
	}
	out
}

pub fn binary<L: Layout>(
	operands: Vec<Tokens<L>>,
	op: &'static str,
	max: usize,
	tail: Tokens<L>,
) -> Tokens<L> {
	let mut out = Tokens::new();
	let fits = flat_width(&operands, op.len() + 2).is_some_and(|w| w <= max);
	let mut it = operands.into_iter();
	let Some(first) = it.next() else {
		return out;
	};
	out.append(first);
	if fits {
		for o in it {
			out.space();
			out.append(op);
			out.space();
			out.append(o);
		}
		out.append(tail);
		return out;
	}
	out.indent();
	for (i, o) in it.enumerate() {
		if i > 0 {
			out.push();
		}
		out.append(op);
		out.space();
		out.append(o);
	}
	out.append(tail);
	out.unindent();
	out
}

pub const CHAIN_WIDTH: usize = 60;

pub fn chain<L: Layout>(root: Tokens<L>, links: Vec<Tokens<L>>, tail: Tokens<L>) -> Tokens<L> {
	chain_at(root, links, tail, TAB)
}

pub fn chain_at<L: Layout>(
	root: Tokens<L>,
	links: Vec<Tokens<L>>,
	tail: Tokens<L>,
	used: usize,
) -> Tokens<L> {
	let root_width = width(&root);
	let fits = match (root_width, flat_width(&links, 0), width(&tail)) {
		(Some(r), Some(l), Some(t)) => l <= CHAIN_WIDTH && used + r + l + t <= L::MAX_WIDTH,
		_ => false,
	};
	let mut out = root;
	if fits || links.is_empty() {
		for link in links {
			out.append(link);
		}
		out.append(tail);
		return out;
	}
	if root_width.is_none() {
		for link in links {
			out.push();
			out.append(link);
		}
		out.append(tail);
		return out;
	}
	let mut links = links.into_iter();
	if root_width.is_some_and(|r| r <= TAB)
		&& let Some(first) = links.next()
	{
		out.append(first);
	}
	out.indent();
	for (i, link) in links.enumerate() {
		if i > 0 {
			out.push();
		}
		out.append(link);
	}
	out.append(tail);
	out.unindent();
	out
}

pub fn arm<L: Layout>(
	pat: Tokens<L>,
	stmts: Vec<Tokens<L>>,
	value: Tokens<L>,
	indent: usize,
) -> Tokens<L> {
	let stmts: Vec<Tokens<L>> = stmts.into_iter().filter(|s| !s.is_empty()).collect();
	let inline = stmts.is_empty()
		&& match (width(&pat), width(&value)) {
			(Some(p), Some(v)) => {
				let slack = usize::from(L::text(&value).starts_with("return "));
				indent * TAB + p + v + 5 + slack <= L::MAX_WIDTH
			}
			(Some(p), None) => {
				let text = L::text(&value);
				let first = text.lines().next().unwrap_or_default();
				let opens = first.ends_with('{') || first.ends_with('(') || first.ends_with('[');
				opens && indent * TAB + p + first.len() + 4 <= L::MAX_WIDTH
			}
			_ => false,
		};
	let mut out = pat;
	out.space();
	out.append("=>");
	out.space();
	if inline {
		out.append(value);
		out.append(",");
	} else {
		let mut body = stmts;
		if L::text(&value).starts_with("return ") {
			body.push(quote!($value;));
		} else {
			body.push(value);
		}
		out.append(block(body));
	}
	out
}

pub const TS_TAB: usize = 2;

pub fn ternary<L: Layout>(
	cond: Tokens<L>,
	yes: Tokens<L>,
	no: Tokens<L>,
	used: usize,
	tail: Tokens<L>,
) -> Tokens<L> {
	let fits = match (width(&cond), width(&yes), width(&no), width(&tail)) {
		(Some(c), Some(y), Some(n), Some(t)) => used + c + y + n + t + 6 <= L::MAX_WIDTH,
		_ => false,
	};
	let mut out = cond;
	if fits {
		out.space();
		out.append("?");
		out.space();
		out.append(yes);
		out.space();
		out.append(":");
		out.space();
		out.append(no);
		out.append(tail);
		return out;
	}
	out.indent();
	out.append("?");
	out.space();
	out.append(yes);
	out.push();
	out.append(":");
	out.space();
	out.append(no);
	out.append(tail);
	out.unindent();
	out
}
pub const TS_WIDTH: usize = 80;

pub fn fill<L: Layout>(
	operands: Vec<Tokens<L>>,
	op: &'static str,
	start: usize,
	indent: usize,
	tail: Tokens<L>,
) -> Tokens<L> {
	let tail_width = width(&tail).unwrap_or_default();
	let mut out = Tokens::new();
	let widths: Vec<Option<usize>> = operands.iter().map(width).collect();
	let count = operands.len();
	let mut col = start;
	let mut wrapped = false;
	for (i, (o, w)) in operands.into_iter().zip(widths).enumerate() {
		let w = w.unwrap_or(L::MAX_WIDTH);
		let end = if i + 1 == count {
			tail_width
		} else {
			op.len() + 1
		};
		if i == 0 {
			col += w;
		} else if col + 1 + op.len() + 1 + w + end <= L::MAX_WIDTH {
			out.space();
			out.append(op);
			out.space();
			col += op.len() + 2 + w;
		} else {
			out.space();
			out.append(op);
			if !wrapped {
				out.indent();
				wrapped = true;
			} else {
				out.push();
			}
			col = (indent + 1) * TS_TAB + w;
		}
		out.append(o);
	}
	out.append(tail);
	if wrapped {
		out.unindent();
	}
	out
}

pub fn signature<L: Layout>(
	head: Tokens<L>,
	params: Vec<Tokens<L>>,
	tail: Tokens<L>,
	indent: usize,
) -> Tokens<L> {
	let fits = match (width(&head), flat_width(&params, 2), width(&tail)) {
		(Some(h), Some(p), Some(t)) => indent * TAB + h + p + t + 4 <= L::MAX_WIDTH,
		_ => false,
	};
	let mut out = head;
	out.append("(");
	if fits || params.is_empty() {
		inline(&mut out, params, ",");
	} else {
		vertical(&mut out, params, ",");
	}
	out.append(")");
	out.append(tail);
	out
}
