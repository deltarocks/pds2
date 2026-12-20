use std::collections::{BTreeMap, BTreeSet, VecDeque};

use pds2_core::ast::{self, Block, Ident, Item, ItemArgs, Path, Statement, Value};
use pds2_core::specializer::{RustDefault, TsDefault, output_root};
use pds2_specializer_bytes::Bytes;

use anyhow::{Context as _, Result, anyhow, bail};
use protobuf_descriptor::{
	DescriptorProto, Edition, EnumDescriptorProto, FeatureSet, FeatureSetFieldPresence,
	FieldDescriptorProto, FileDescriptorProto, FileDescriptorSet, Label, Type,
};

const PRELUDE_IMPORTS: &[&str] = &[
	"double", "float", "int64", "uint64", "int32", "fixed64", "fixed32", "bool", "string",
	"bytes", "uint32", "sfixed32", "sfixed64", "sint32", "sint64", "message", "enum",
];

fn prelude_statement() -> Statement {
	let mut args = ItemArgs::builder().arg(Value::String {
		string: "specializer:protobuf".to_owned(),
		is_block: false,
	});
	for name in PRELUDE_IMPORTS {
		args = args.arg(Value::new_simple_item(*name));
	}
	Statement::simple(vec![Item::simple_builder("import").argsb(args).build().into()])
}

enum Kind<'a> {
	Message(&'a DescriptorProto),
	Enum(&'a EnumDescriptorProto),
}

struct Decl<'a> {
	package: Vec<String>,
	local: String,
	kind: Kind<'a>,
	presence: Presence,
}

#[derive(Clone, Copy)]
enum Presence {
	Explicit,
	Implicit,
	Required,
}

fn overridden(base: Presence, features: Option<&FeatureSet>) -> Result<Presence> {
	Ok(match features.and_then(|f| f.field_presence.as_ref()) {
		None | Some(FeatureSetFieldPresence::FieldPresenceUnknown) => base,
		Some(FeatureSetFieldPresence::Explicit) => Presence::Explicit,
		Some(FeatureSetFieldPresence::Implicit) => Presence::Implicit,
		Some(FeatureSetFieldPresence::LegacyRequired) => Presence::Required,
		Some(FeatureSetFieldPresence::Unknown(n)) => bail!("unknown field presence {n}"),
	})
}

fn file_presence(file: &FileDescriptorProto) -> Result<Presence> {
	let base = match file.syntax.as_deref() {
		None | Some("" | "proto2") => Presence::Explicit,
		Some("proto3") => Presence::Implicit,
		Some("editions") => match &file.edition {
			Some(Edition::EditionProto3) => Presence::Implicit,
			Some(
				Edition::EditionProto2
				| Edition::Edition2023
				| Edition::Edition2024
				| Edition::Edition2026,
			) => Presence::Explicit,
			e => bail!("edition {e:?} is not supported"),
		},
		Some(s) => bail!("unknown syntax {s:?}"),
	};
	overridden(
		base,
		file.options.as_ref().and_then(|o| o.features.as_ref()),
	)
}

fn name(n: &Option<String>) -> Result<&str> {
	n.as_deref()
		.ok_or_else(|| anyhow!("descriptor without a name"))
}

fn collect_message<'a>(
	out: &mut BTreeMap<String, Decl<'a>>,
	package: &[String],
	scope: &str,
	prefix: &str,
	msg: &'a DescriptorProto,
	inherited: Presence,
) -> Result<()> {
	let n = name(&msg.name)?;
	let full = format!("{scope}.{n}");
	let local = if prefix.is_empty() {
		n.to_owned()
	} else {
		format!("{prefix}_{n}")
	};
	let presence = overridden(
		inherited,
		msg.options.as_ref().and_then(|o| o.features.as_ref()),
	)?;
	for nested in &msg.nested_type {
		collect_message(out, package, &full, &local, nested, presence)?;
	}
	for e in &msg.enum_type {
		let en = name(&e.name)?;
		out.insert(
			format!("{full}.{en}"),
			Decl {
				package: package.to_vec(),
				local: format!("{local}_{en}"),
				kind: Kind::Enum(e),
				presence,
			},
		);
	}
	out.insert(
		full,
		Decl {
			package: package.to_vec(),
			local,
			kind: Kind::Message(msg),
			presence,
		},
	);
	Ok(())
}

fn scalar(ty: &Type) -> Result<Option<&'static str>> {
	Ok(Some(match ty {
		Type::TypeDouble => "double",
		Type::TypeFloat => "float",
		Type::TypeInt64 => "int64",
		Type::TypeUint64 => "uint64",
		Type::TypeInt32 => "int32",
		Type::TypeFixed64 => "fixed64",
		Type::TypeFixed32 => "fixed32",
		Type::TypeBool => "bool",
		Type::TypeString => "string",
		Type::TypeBytes => "bytes",
		Type::TypeUint32 => "uint32",
		Type::TypeSfixed32 => "sfixed32",
		Type::TypeSfixed64 => "sfixed64",
		Type::TypeSint32 => "sint32",
		Type::TypeSint64 => "sint64",
		Type::TypeMessage | Type::TypeEnum => return Ok(None),
		Type::TypeGroup => bail!("proto2 groups are not supported"),
		other => bail!("unknown field type {other:?}"),
	}))
}

fn path(decl: &Decl) -> Path {
	Path {
		absolute: true,
		path: decl.package.iter().map(|p| Ident::new(p)).collect(),
		item: Ident::new(&decl.local),
	}
}

fn field_type<'a>(
	decls: &'a BTreeMap<String, Decl>,
	f: &FieldDescriptorProto,
) -> Result<(Path, Option<&'a str>)> {
	let ty = f
		.r#type
		.as_ref()
		.ok_or_else(|| anyhow!("field without a type"))?;
	if let Some(s) = scalar(ty)? {
		return Ok((
			Path {
				absolute: true,
				path: Vec::new(),
				item: Ident::new(s),
			},
			None,
		));
	}
	let type_name = f
		.type_name
		.as_deref()
		.ok_or_else(|| anyhow!("message field without a type name"))?;
	let (full, decl) = decls
		.get_key_value(type_name)
		.ok_or_else(|| anyhow!("unknown type {type_name}"))?;
	Ok((path(decl), Some(full.as_str())))
}

type Extensions<'a> = BTreeMap<String, Vec<(String, &'a FieldDescriptorProto)>>;

fn collect_extensions<'a>(
	out: &mut Extensions<'a>,
	scope: &str,
	fields: &'a [FieldDescriptorProto],
) -> Result<()> {
	for f in fields {
		let extendee = f
			.extendee
			.as_deref()
			.ok_or_else(|| anyhow!("extension {:?} without an extendee", f.name))?;
		out.entry(extendee.to_owned())
			.or_default()
			.push((format!("{scope}.{}", name(&f.name)?), f));
	}
	Ok(())
}

fn collect_message_extensions<'a>(
	out: &mut Extensions<'a>,
	scope: &str,
	msg: &'a DescriptorProto,
) -> Result<()> {
	let full = format!("{scope}.{}", name(&msg.name)?);
	collect_extensions(out, &full, &msg.extension)?;
	for nested in &msg.nested_type {
		collect_message_extensions(out, &full, nested)?;
	}
	Ok(())
}

fn message(
	decls: &BTreeMap<String, Decl>,
	local: &str,
	msg: &DescriptorProto,
	presence: Presence,
	extensions: &[(String, &FieldDescriptorProto)],
) -> Result<Vec<Statement>> {
	let output = Statement::implied_output(
		&[
			output_root::<Bytes, RustDefault>(),
			output_root::<Bytes, TsDefault>(),
		],
		&[Path::new_simple(Ident::new(local))],
	);
	let mut fields = Vec::new();
	let mut taken = BTreeSet::new();
	for f in &msg.field {
		let fname = name(&f.name)?;
		taken.insert(fname.to_owned());
		let oneof = match (f.oneof_index, f.proto3_optional) {
			(Some(i), None | Some(false)) => Some(
				msg.oneof_decl
					.get(usize::try_from(i)?)
					.and_then(|o| o.name.as_deref())
					.ok_or_else(|| anyhow!("field {fname} has a dangling oneof index {i}"))?,
			),
			_ => None,
		};
		let explicit = f.proto3_optional == Some(true)
			|| matches!(f.r#type, Some(Type::TypeMessage | Type::TypeGroup));
		let item = match oneof {
			Some(g) => ItemKind::Oneof(g),
			None if matches!(f.label, Some(Label::LabelRequired)) => ItemKind::Required,
			None => match overridden(
				presence,
				f.options.as_ref().and_then(|o| o.features.as_ref()),
			)? {
				Presence::Required => ItemKind::Required,
				Presence::Implicit if !explicit => ItemKind::Implicit,
				Presence::Implicit | Presence::Explicit => ItemKind::Optional,
			},
		};
		fields.push(message_field(decls, fname, f, item)?);
	}
	for (full, f) in extensions {
		let mut fname = full.trim_start_matches('.').replace('.', "_");
		while !taken.insert(fname.clone()) {
			fname.push('_');
		}
		fields.push(
			message_field(decls, &fname, f, ItemKind::Optional)
				.with_context(|| format!("extension {full}"))?,
		);
	}
	let def = Statement::simple(vec![
		Item::simple_builder("def")
			.argsb(ItemArgs::builder().arg(Value::new_simple_item(local)))
			.build()
			.into(),
		Item::simple_builder("message")
			.block(Block {
				statements: fields,
				..Default::default()
			})
			.build()
			.into(),
	]);
	Ok(vec![output, def])
}

enum ItemKind<'a> {
	Required,
	Implicit,
	Optional,
	Oneof(&'a str),
}

fn message_field(
	decls: &BTreeMap<String, Decl>,
	fname: &str,
	f: &FieldDescriptorProto,
	item: ItemKind,
) -> Result<Statement> {
	let number = f
		.number
		.ok_or_else(|| anyhow!("field {fname} without a number"))?;
	let (ty, _) = field_type(decls, f).with_context(|| format!("field {fname}"))?;
	let (head, group) = if matches!(f.label, Some(Label::LabelRepeated)) {
		("repeated", None)
	} else {
		match item {
			ItemKind::Required => ("field", None),
			ItemKind::Implicit => ("implicit", None),
			ItemKind::Optional => ("optional", None),
			ItemKind::Oneof(g) => ("oneof", Some(g)),
		}
	};
	let mut args = ItemArgs::builder()
		.arg(Value::new_simple_item(fname))
		.named("number", Value::Int(i128::from(number)));
	if let Some(g) = group {
		args = args.named(
			"group",
			Value::String {
				string: g.to_owned(),
				is_block: false,
			},
		);
	}
	Ok(Statement::simple(vec![
		Item::simple_builder(head).argsb(args).build().into(),
		Item::path_builder(ty).build().into(),
	]))
}

fn enumeration(local: &str, e: &EnumDescriptorProto) -> Result<Statement> {
	let mut values = Vec::with_capacity(e.value.len());
	for v in &e.value {
		let vname = name(&v.name)?;
		let number = v
			.number
			.ok_or_else(|| anyhow!("enum value {vname} without a number"))?;
		values.push(Statement::simple(vec![
			Item::simple_builder("value")
				.argsb(
					ItemArgs::builder()
						.arg(Value::new_simple_item(vname))
						.named("number", Value::Int(i128::from(number))),
				)
				.build()
				.into(),
		]));
	}
	let tag = Path {
		absolute: true,
		path: Vec::new(),
		item: Ident::new("int32"),
	};
	Ok(Statement::simple(vec![
		Item::simple_builder("def")
			.argsb(ItemArgs::builder().arg(Value::new_simple_item(local)))
			.build()
			.into(),
		Item::simple_builder("enum")
			.argsb(ItemArgs::builder().named("Tag", Item::path_builder(tag).build().into()))
			.block(Block {
				statements: values,
				..Default::default()
			})
			.build()
			.into(),
	]))
}

#[derive(Default)]
struct Namespace {
	defs: Vec<Statement>,
	inner: BTreeMap<String, Namespace>,
}

impl Namespace {
	fn into_statements(self) -> Vec<Statement> {
		let mut statements = self.defs;
		for (n, ns) in self.inner {
			statements.push(Statement::simple(vec![
				Item::simple_builder("namespace")
					.argsb(ItemArgs::builder().arg(Value::new_simple_item(n.as_str())))
					.block(Block {
						statements: ns.into_statements(),
						..Default::default()
					})
					.build()
					.into(),
			]));
		}
		statements
	}
}

pub fn convert(set: &FileDescriptorSet, roots: &[String]) -> Result<String> {
	let mut decls = BTreeMap::new();
	let mut extensions = Extensions::new();
	let mut queue = VecDeque::new();
	for file in &set.file {
		let package: Vec<String> = file
			.package
			.as_deref()
			.filter(|p| !p.is_empty())
			.map(|p| p.split('.').map(str::to_owned).collect())
			.unwrap_or_default();
		let scope = package
			.iter()
			.fold(String::new(), |s, p| format!("{s}.{p}"));
		let is_root = roots.is_empty() || roots.iter().any(|r| file.name.as_deref() == Some(r));
		let before: BTreeSet<String> = decls.keys().cloned().collect();
		let presence = file_presence(file).with_context(|| format!("in {:?}", file.name))?;
		collect_extensions(&mut extensions, &scope, &file.extension)?;
		for msg in &file.message_type {
			collect_message(&mut decls, &package, &scope, "", msg, presence)?;
			collect_message_extensions(&mut extensions, &scope, msg)?;
		}
		for e in &file.enum_type {
			let en = name(&e.name)?;
			decls.insert(
				format!("{scope}.{en}"),
				Decl {
					package: package.clone(),
					local: en.to_owned(),
					kind: Kind::Enum(e),
					presence,
				},
			);
		}
		if is_root {
			queue.extend(decls.keys().filter(|k| !before.contains(*k)).cloned());
		}
	}
	if queue.is_empty() {
		bail!("no types in the root files {roots:?}");
	}

	let mut reachable = BTreeSet::new();
	while let Some(full) = queue.pop_front() {
		if !reachable.insert(full.clone()) {
			continue;
		}
		if let Some(Decl {
			kind: Kind::Message(m),
			..
		}) = decls.get(&full)
		{
			let extended = extensions.get(&full).into_iter().flatten().map(|(_, f)| *f);
			for f in m.field.iter().chain(extended) {
				if let (_, Some(dep)) =
					field_type(&decls, f).with_context(|| format!("in {full}"))?
				{
					queue.push_back(dep.to_owned());
				}
			}
		}
	}

	let mut root = Namespace::default();
	for full in &reachable {
		let decl = &decls[full];
		let stmts = match decl.kind {
			Kind::Message(m) => message(
				&decls,
				&decl.local,
				m,
				decl.presence,
				extensions.get(full).map_or(&[], Vec::as_slice),
			),
			Kind::Enum(e) => enumeration(&decl.local, e).map(|s| vec![s]),
		}
		.with_context(|| format!("in {full}"))?;
		let mut ns = &mut root;
		for p in &decl.package {
			ns = ns.inner.entry(p.clone()).or_default();
		}
		ns.defs.extend(stmts);
	}

	let mut statements = vec![prelude_statement()];
	statements.extend(root.into_statements());
	Ok(ast::format(&Block {
		attributes: Default::default(),
		statements,
		root: true,
	}))
}
