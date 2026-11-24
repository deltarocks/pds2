use std::cmp::Ordering;

pub fn rust(head: &str) -> String {
	let mut uses: Vec<String> = head
		.lines()
		.filter(|l| !l.is_empty())
		.map(sort_group)
		.collect();
	uses.sort_by_cached_key(|u| use_key(u));
	uses.iter().map(|l| format!("{l}\n")).collect::<String>() + "\n"
}

fn sort_group(line: &str) -> String {
	let Some((path, rest)) = line.split_once('{') else {
		return line.to_owned();
	};
	let Some((names, tail)) = rest.split_once('}') else {
		return line.to_owned();
	};
	let mut names: Vec<&str> = names.split(',').map(str::trim).collect();
	names.sort_by(|a, b| {
		(*a != "self")
			.cmp(&(*b != "self"))
			.then_with(|| version_cmp(a, b))
	});
	format!("{path}{{{}}}{tail}", names.join(", "))
}

pub fn javascript(head: &str) -> String {
	let mut out = String::new();
	for line in head.lines().filter(|l| !l.is_empty()) {
		out.push_str(&named_import(line).unwrap_or_else(|| line.to_owned()));
		out.push('\n');
	}
	out + "\n"
}

fn named_import(line: &str) -> Option<String> {
	let (keyword, rest) = match line.strip_prefix("import type {") {
		Some(rest) => ("import type", rest),
		None => ("import", line.strip_prefix("import {")?),
	};
	let (names, from) = rest.split_once('}')?;
	let mut names: Vec<&str> = names.split(',').map(str::trim).collect();
	names.sort_by(|a, b| {
		let (a, b) = (imported_name(a), imported_name(b));
		a.to_lowercase()
			.cmp(&b.to_lowercase())
			.then_with(|| a.cmp(b))
	});
	Some(format!("{keyword} {{ {} }}{from}", names.join(", ")))
}

fn imported_name(spec: &str) -> &str {
	spec.strip_prefix("type ").unwrap_or(spec)
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Segment {
	Keyword(u8),
	Name(Version, bool),
	Group,
}

pub(super) fn use_order(line: &str) -> impl Ord + use<> {
	use_key(line)
}

fn use_key(line: &str) -> Vec<Segment> {
	let path = line
		.trim_start_matches("pub ")
		.trim_start_matches("use ")
		.trim_end_matches(';');
	let (path, group) = match path.split_once('{') {
		Some((path, _)) => (path.trim_end_matches("::"), true),
		None => (path, false),
	};
	let mut key: Vec<Segment> = path
		.split("::")
		.map(|s| match s {
			"self" => Segment::Keyword(0),
			"super" => Segment::Keyword(1),
			"crate" => Segment::Keyword(2),
			s => match s.split_once(" as ") {
				Some((name, _)) => {
					Segment::Name(Version(name.trim_start_matches("r#").to_owned()), false)
				}
				None => Segment::Name(Version(s.trim_start_matches("r#").to_owned()), true),
			},
		})
		.collect();
	if group {
		key.push(Segment::Group);
	}
	key
}

#[derive(PartialEq, Eq)]
struct Version(String);

impl PartialOrd for Version {
	fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
		Some(self.cmp(other))
	}
}

impl Ord for Version {
	fn cmp(&self, other: &Self) -> Ordering {
		version_cmp(&self.0, &other.0)
	}
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Chunk<'s> {
	Underscore,
	Number(u128, usize),
	Text(&'s str),
}

fn chunks(s: &str) -> Vec<Chunk<'_>> {
	let mut out = Vec::new();
	let mut rest = s;
	while let Some(c) = rest.chars().next() {
		let len = if c == '_' {
			out.push(Chunk::Underscore);
			1
		} else if c.is_ascii_digit() {
			let len = rest
				.find(|c: char| !c.is_ascii_digit())
				.unwrap_or(rest.len());
			out.push(Chunk::Number(rest[..len].parse().unwrap_or(u128::MAX), len));
			len
		} else {
			let len = rest
				.find(|c: char| c == '_' || c.is_ascii_digit())
				.unwrap_or(rest.len());
			out.push(Chunk::Text(&rest[..len]));
			len
		};
		rest = &rest[len..];
	}
	out
}

fn version_cmp(a: &str, b: &str) -> Ordering {
	chunks(a).cmp(&chunks(b)).then_with(|| a.cmp(b))
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn rust_uses_follow_rustfmt() {
		let head = "use crate::pds::{Error, Input};\nuse crate::pds::protobuf::{expect, len};\nuse crate::pds::stack;\nuse super::foo;\nuse std::fmt;\nuse crate::pds_native::pds_u8;\nuse crate::pds as p;\nuse crate::pds;\n\n";
		assert_eq!(
			rust(head),
			"use super::foo;\nuse crate::pds as p;\nuse crate::pds;\nuse crate::pds::protobuf::{expect, len};\nuse crate::pds::stack;\nuse crate::pds::{Error, Input};\nuse crate::pds_native::pds_u8;\nuse std::fmt;\n\n"
		);
	}

	#[test]
	fn names_sort_by_version() {
		let mut names = vec!["i16", "aB", "a_b", "i8", "Zed", "A_b"];
		names.sort_by(|a, b| version_cmp(a, b));
		assert_eq!(names, ["A_b", "Zed", "a_b", "aB", "i8", "i16"]);
	}

	#[test]
	fn js_named_imports_are_spaced_and_sorted() {
		assert_eq!(
			javascript(
				"import * as pds$a from \"./a.ts\";\nimport {Input, Output, PdsError, equal} from \"../pds.ts\";\n\n"
			),
			"import * as pds$a from \"./a.ts\";\nimport { equal, Input, Output, PdsError } from \"../pds.ts\";\n\n"
		);
	}

	#[test]
	fn js_type_imports_are_spaced_and_sorted_by_name() {
		assert_eq!(
			javascript(
				"import type * as pds$a from \"./a.ts\";\nimport type {Remote, Call} from \"../pds.ts\";\nimport {type Output, PdsError, type Input, equal} from \"../pds.ts\";\n\n"
			),
			"import type * as pds$a from \"./a.ts\";\nimport type { Call, Remote } from \"../pds.ts\";\nimport { equal, type Input, type Output, PdsError } from \"../pds.ts\";\n\n"
		);
	}
}
