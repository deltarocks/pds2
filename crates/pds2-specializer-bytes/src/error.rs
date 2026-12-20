use std::path::PathBuf;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use genco::prelude::*;
use pds2_core::ast::{self, Attributes, Block, Ident, Item, ItemArgs, Path, Statement, Value};
use pds2_core::definition::{Definition, DefinitionUse, ExtraModule, LowerCtx, Lowered};
use pds2_core::generator::GeneratorOutput;
use pds2_core::generator::naming;
use pds2_core::generator::rust::DefinitionRustCtx;
use pds2_core::hir::TypeId;
use pds2_core::mir::{TypeKind, TypeMap};
use pds2_core::specializer::Registry;

pub struct ErrorDef;

#[derive(Debug, Clone)]
pub struct ErrorData {
	pub name: Ident,
	pub namespace: Vec<Ident>,
	pub full_name: String,
	pub display: Option<String>,
	/// the errors a parent error is one of, as written
	pub nested: Vec<Path>,
	/// the fields of the error, as written
	pub fields: Vec<Statement>,
}

impl ErrorData {
	pub fn is_parent(&self) -> bool {
		!self.nested.is_empty()
	}
}

fn path_text(path: &Path) -> String {
	let mut out = String::new();
	if path.absolute {
		out.push_str("root::");
	}
	for segment in &path.path {
		out.push_str(segment.as_str());
		out.push_str("::");
	}
	out.push_str(path.item.as_str());
	out
}

/// the parent error an error is nested in
fn parent_of<'a>(all: &'a [DefinitionUse], data: &ErrorData) -> Result<Option<&'a DefinitionUse>> {
	let mut found = None;
	for u in all.iter().filter(|u| u.definition.as_str() == "error") {
		let parent = u.data::<ErrorData>()?;
		let nests = parent.nested.iter().any(|n| {
			let text = path_text(n);
			let n = text.strip_prefix("root::").unwrap_or(&text);
			n == data.full_name || n == data.name.as_str()
		});
		if nests {
			ensure!(
				found.is_none(),
				"error {} is nested in two errors, its TypeScript class extends one",
				data.full_name
			);
			found = Some(u);
		}
	}
	Ok(found)
}

/// the stored fields of an error, by their schema names
pub fn fields(types: &TypeMap, type_id: TypeId, data: &ErrorData) -> Result<Vec<String>> {
	let TypeKind::Native(native) = &types[type_id].kind else {
		bail!("error {} did not lower to a container", data.full_name);
	};
	Ok(native
		.body
		.iter()
		.filter(|item| item.kind.as_str() == "field")
		.filter_map(|item| item.name.as_ref())
		.map(|name| name.as_str().to_owned())
		.collect())
}

pub fn type_of(types: &TypeMap, u: &DefinitionUse, data: &ErrorData) -> Result<TypeId> {
	types
		.0
		.iter()
		.find(|(_, def)| Some(&def.name) == u.paths.first())
		.map(|(id, _)| *id)
		.ok_or_else(|| anyhow!("no generated type for error {}", data.full_name))
}

/// the file of the generated TypeScript module of a type, and the way up from it
pub fn ts_module(types: &TypeMap, type_id: TypeId) -> Result<(PathBuf, String)> {
	let modules = naming::raw_modules(types)?;
	let path_segs = modules.path(type_id);
	let (dir, file) = path_segs.split_at(path_segs.len() - 1);
	let file_path = PathBuf::from(
		dir.iter()
			.map(|m| m.stem.as_str())
			.chain([format!("{}.ts", file[0].stem).as_str()])
			.collect::<Vec<_>>()
			.join("/"),
	);
	Ok((file_path, "../".repeat(dir.len() + 1)))
}

pub fn generate_typescript_plain(
	uses: &[&DefinitionUse],
	all: &[DefinitionUse],
	types: &TypeMap,
	output: &mut GeneratorOutput,
) -> Result<()> {
	for u in uses {
		let data = u.data::<ErrorData>()?;
		let Ok(type_id) = type_of(types, u, data) else {
			continue;
		};
		let (file_path, up) = ts_module(types, type_id)?;
		let base = match parent_of(all, data)? {
			Some(parent) => {
				let parent_data = parent.data::<ErrorData>()?;
				let (parent_file, _) = ts_module(types, type_of(types, parent, parent_data)?)?;
				let depth = file_path.components().count() - 1;
				let import = format!(
					"import {{ Error as Parent }} from \"./{}{}\";\n",
					"../".repeat(depth),
					parent_file.display()
				);
				(import, "Parent".to_owned())
			}
			None => (
				format!("import {{ ThrownError }} from \"{up}pds.ts\";\n"),
				"ThrownError<unknown>".to_owned(),
			),
		};
		if data.is_parent() {
			let existing = output
				.get_mut(&file_path)
				.ok_or_else(|| anyhow!("missing generated file {}", file_path.display()))?;
			existing.insert_str(0, &base.0);
			existing.push_str(&format!(
				"\nexport class Error extends {} {{}}\n",
				base.1
			));
			continue;
		}
		let field_names = fields(types, type_id, data)?;
		let display_expr = ts_display_expr(data.name.as_str(), &field_names, data.display.as_deref())
			.with_context(|| format!("in error {}", data.full_name))?;
		let ctor_param = if field_names.is_empty() {
			"data: Ty = {}"
		} else {
			"data: Ty"
		};
		let existing = output
			.get_mut(&file_path)
			.ok_or_else(|| anyhow!("missing generated file {}", file_path.display()))?;
		existing.insert_str(0, &base.0);
		existing.push_str(&format!(
			"\nexport class Error extends {} {{\n\tdeclare readonly data: Ty;\n\tconstructor({ctor_param}) {{\n\t\tsuper({}, {display_expr}, data);\n\t}}\n}}\n",
			base.1,
			js_string(&data.full_name),
		));
	}
	Ok(())
}

fn parse_display_template(template: &str, fields: &[String]) -> Result<Vec<DisplayPart>> {
	let mut parts = Vec::new();
	let mut lit = String::new();
	let mut chars = template.chars().peekable();
	while let Some(c) = chars.next() {
		match c {
			'{' => {
				if chars.peek() == Some(&'{') {
					chars.next();
					lit.push('{');
					continue;
				}
				if !lit.is_empty() {
					parts.push(DisplayPart::Literal(std::mem::take(&mut lit)));
				}
				let mut spec = String::new();
				let mut closed = false;
				for ch in chars.by_ref() {
					if ch == '}' {
						closed = true;
						break;
					}
					spec.push(ch);
				}
				ensure!(closed, "unclosed `{{` in `@display` template");
				let (name, debug) = if let Some(n) = spec.strip_suffix(":?") {
					(n, true)
				} else {
					(spec.as_str(), false)
				};
				ensure!(
					fields.iter().any(|f| f == name),
					"`@display` references unknown field `{name}`"
				);
				parts.push(DisplayPart::Field {
					name: name.to_owned(),
					debug,
				});
			}
			'}' => {
				if chars.peek() == Some(&'}') {
					chars.next();
					lit.push('}');
				} else {
					bail!("unmatched `}}` in `@display` template");
				}
			}
			other => lit.push(other),
		}
	}
	if !lit.is_empty() {
		parts.push(DisplayPart::Literal(lit));
	}
	Ok(parts)
}

enum DisplayPart {
	Literal(String),
	Field { name: String, debug: bool },
}

pub fn rust_display_body(
	error_name: &str,
	fields: &[(String, String)],
	display: Option<&str>,
) -> Result<genco::lang::rust::Tokens> {
	let pds_names: Vec<String> = fields.iter().map(|(pds, _)| pds.clone()).collect();
	if let Some(template) = display {
		let parts = parse_display_template(template, &pds_names)?;
		let mut fmt_str = String::new();
		let mut args = Vec::new();
		for part in parts {
			match part {
				DisplayPart::Literal(s) => {
					for ch in s.chars() {
						match ch {
							'{' => fmt_str.push_str("{{"),
							'}' => fmt_str.push_str("}}"),
							c => fmt_str.push(c),
						}
					}
				}
				DisplayPart::Field { name, debug } => {
					let rust_name = &fields
						.iter()
						.find(|(pds, _)| pds == &name)
						.expect("validated by parse_display_template")
						.1;
					fmt_str.push_str(if debug { "{:?}" } else { "{}" });
					args.push(quote!(&self.$rust_name));
				}
			}
		}
		if args.is_empty() {
			return Ok(quote!(f.write_str($(quoted(fmt_str.as_str())))));
		}
		return Ok(quote!(write!(f, $(quoted(fmt_str.as_str())), $(for a in args join (, ) => $a))));
	}
	if fields.is_empty() {
		return Ok(quote!(f.write_str($(quoted(error_name)))));
	}
	let fmt_fields = fields
		.iter()
		.map(|(pds, _)| format!("{pds}={{:?}}"))
		.collect::<Vec<_>>()
		.join(", ");
	let fmt_str = format!("{error_name}({fmt_fields})");
	let args: Vec<genco::lang::rust::Tokens> =
		fields.iter().map(|(_, rust_name)| quote!(&self.$rust_name)).collect();
	Ok(quote!(write!(f, $(quoted(fmt_str.as_str())), $(for a in args join (, ) => $a))))
}

pub fn js_string(s: &str) -> String {
	let mut out = String::with_capacity(s.len() + 2);
	out.push('"');
	for ch in s.chars() {
		match ch {
			'\\' => out.push_str("\\\\"),
			'"' => out.push_str("\\\""),
			'\n' => out.push_str("\\n"),
			'\r' => out.push_str("\\r"),
			'\t' => out.push_str("\\t"),
			c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
			c => out.push(c),
		}
	}
	out.push('"');
	out
}

pub fn ts_display_expr(
	error_name: &str,
	fields: &[String],
	display: Option<&str>,
) -> Result<String> {
	if let Some(template) = display {
		let parts = parse_display_template(template, fields)?;
		let mut chunks = Vec::new();
		for part in parts {
			match part {
				DisplayPart::Literal(s) => chunks.push(js_string(&s)),
				DisplayPart::Field { name, .. } => chunks.push(format!("String(data.{name})")),
			}
		}
		if chunks.is_empty() {
			return Ok("\"\"".to_owned());
		}
		return Ok(chunks.join(" + "));
	}
	if fields.is_empty() {
		return Ok(js_string(error_name));
	}
	let mut chunks = vec![js_string(&format!("{error_name}("))];
	for (i, f) in fields.iter().enumerate() {
		let prefix = if i == 0 {
			format!("{f}=")
		} else {
			format!(", {f}=")
		};
		chunks.push(js_string(&prefix));
		chunks.push(format!("String(data.{f})"));
	}
	chunks.push("\")\"".to_owned());
	Ok(chunks.join(" + "))
}

impl Definition for ErrorDef {
	fn lower(
		&self,
		mut attributes: Attributes,
		item: Item,
		chain: Vec<Value>,
		ctx: &LowerCtx,
	) -> Result<Lowered> {
		let Item { args, block, .. } = item;
		let name: Ident = args.arg(0, "error name")?;
		args.verify_unused()?;
		ensure!(chain.is_empty(), "error takes no `=> type`");
		let mut nested = Vec::new();
		for statement in &block.statements {
			let Some(head) = statement.head().filter(|h| h.head_name() == Some("nested")) else {
				continue;
			};
			match head.args.positional() {
				[Value::Item(error)] => nested.push(error.name.clone()),
				_ => bail!("a parent error lists `nested(Error);`"),
			}
		}
		if !nested.is_empty() {
			ensure!(
				nested.len() == block.statements.len(),
				"error {name:?} nests other errors, so it has no fields of its own"
			);
			ensure!(attributes.is_empty(), "a parent error takes no attributes");
			let full_name = ctx
				.namespace
				.iter()
				.chain([&name])
				.map(Ident::as_str)
				.collect::<Vec<_>>()
				.join("::");
			let mut error_stmts: Vec<Statement> = nested
				.iter()
				.map(|p| {
					Statement::simple(vec![
						Item::simple_builder("nested")
							.argsb(ItemArgs::builder().arg(Item::path_builder(p.clone()).build().into()))
							.build()
							.into(),
					])
				})
				.collect();
			error_stmts.push(Statement::simple(vec![Value::new_simple_item("generated")]));
			let def_native = Statement::simple(vec![
				Item::simple_builder("def_native")
					.argsb(ItemArgs::builder().arg(Value::new_simple_item(name.as_str())))
					.block(Block {
						statements: vec![Statement::simple(vec![
							Item::simple_builder("error")
								.block(Block {
									statements: error_stmts,
									..Default::default()
								})
								.build()
								.into(),
						])],
						..Default::default()
					})
					.build()
					.into(),
			]);
			return Ok(Lowered {
				statements: vec![def_native],
				data: Box::new(ErrorData {
					name: name.clone(),
					namespace: ctx.namespace.to_vec(),
					full_name,
					display: None,
					nested,
					fields: Vec::new(),
				}),
				paths: vec![Path {
					absolute: true,
					path: ctx.namespace.to_vec(),
					item: name,
				}],
			});
		}
		let display = if let Some(values) = attributes.remove(&Ident::new("display")) {
			ensure!(
				values.len() == 1,
				"`@display` expects a single string argument"
			);
			match &values[0] {
				Value::String { string, .. } => Some(string.clone()),
				_ => bail!("`@display` expects a string literal"),
			}
		} else {
			None
		};
		let full_name = ctx
			.namespace
			.iter()
			.chain([&name])
			.map(Ident::as_str)
			.collect::<Vec<_>>()
			.join("::");
		let path = Path {
			absolute: true,
			path: ctx.namespace.to_vec(),
			item: name.clone(),
		};
		let def_item = Item::simple_builder("def")
			.argsb(ItemArgs::builder().arg(Value::new_simple_item(name.as_str())))
			.block(Block {
				statements: vec![Statement::simple(vec![Value::new_simple_item("error")])],
				..Default::default()
			})
			.build();
		let fields: Vec<Statement> = block
			.statements
			.iter()
			.filter(|s| s.head().is_some_and(|h| h.head_name() == Some("field")))
			.cloned()
			.collect();
		let declares_container = ctx.root.statements.iter().any(|s| {
			s.head().is_some_and(|head| {
				head.head_name() == Some("def_native")
					&& matches!(head.args.positional(), [Value::Item(native)] if native.head_name() == Some("container"))
			})
		});
		let mut statements = Vec::new();
		let container = if declares_container {
			"container"
		} else {
			statements.push(Statement::simple(vec![
				Item::simple_builder("import")
					.argsb(
						ItemArgs::builder()
							.arg(Value::String {
								string: "specializer:protodef".to_owned(),
								is_block: false,
							})
							.arg(Value::Renamed(
								Path::new_simple(Ident::new("container")),
								Ident::new("error_container"),
							)),
					)
					.build()
					.into(),
			]));
			"error_container"
		};
		let container_item = Item::simple_builder(container).block(block).build();
		statements.push(Statement {
			attributes,
			items: vec![Value::Item(def_item), Value::Item(container_item)],
		});
		Ok(Lowered {
			statements,
			data: Box::new(ErrorData {
				name,
				namespace: ctx.namespace.to_vec(),
				full_name,
				display,
				nested: Vec::new(),
				fields,
			}),
			paths: vec![path],
		})
	}

	fn generate_rust(
		&self,
		uses: &[&DefinitionUse],
		ctx: &DefinitionRustCtx,
	) -> Result<Vec<ExtraModule>> {
		let mut out = Vec::new();
		for u in uses {
			let data = u.data::<ErrorData>()?;
			if data.is_parent() {
				continue;
			}
			let Ok(type_id) = ctx.type_id(&u.paths[0]) else {
				continue;
			};
			let names = ctx.names_in(&u.namespace)?;
			let ty = names.ty(type_id);
			let field_names: Vec<(String, String)> = fields(ctx.types(), type_id, data)?
				.into_iter()
				.map(|name| {
					let rust = names.field(type_id, &name);
					(name, rust)
				})
				.collect();
			let display_body =
				rust_display_body(data.name.as_str(), &field_names, data.display.as_deref())
					.with_context(|| format!("in error {}", data.full_name))?;
			out.push(ExtraModule {
				namespace: u.namespace.clone(),
				tokens: quote! {
					impl ::core::fmt::Display for $(&ty) {
						fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
							$display_body
						}
					}

					impl ::core::error::Error for $ty {}
				},
				file: None,
			});
		}
		Ok(out)
	}

	fn import_library(
		&self,
		uses: &[&DefinitionUse],
		_all: &[DefinitionUse],
		types: &TypeMap,
	) -> Result<String> {
		let mut statements = Vec::new();
		for u in uses {
			let data = u.data::<ErrorData>()?;
			if type_of(types, u, data).is_err() {
				continue;
			}
			let body = if data.is_parent() {
				let nested_stmts = data
					.nested
					.iter()
					.map(|p| {
						Statement::simple(vec![
							Item::simple_builder("nested")
								.argsb(ItemArgs::builder().arg(Item::path_builder(p.clone()).build().into()))
								.build()
								.into(),
						])
					})
					.collect();
				vec![Statement::simple(vec![
					Item::simple_builder("error")
						.block(Block {
							statements: nested_stmts,
							..Default::default()
						})
						.build()
						.into(),
				])]
			} else {
				let mut stmts = vec![Statement::simple(vec![Value::new_simple_item("error")])];
				stmts.extend(data.fields.iter().cloned());
				stmts
			};
			statements.push(Statement::simple(vec![
				Item::simple_builder("def_native")
					.argsb(ItemArgs::builder().arg(Value::new_simple_item(data.name.as_str())))
					.block(Block {
						statements: body,
						..Default::default()
					})
					.build()
					.into(),
			]));
		}
		if statements.is_empty() {
			return Ok(String::new());
		}
		Ok(ast::format(&Block {
			attributes: Default::default(),
			statements,
			root: true,
		}))
	}

	fn generate_typescript(
		&self,
		uses: &[&DefinitionUse],
		all: &[DefinitionUse],
		types: &TypeMap,
		_reg: &Registry,
		output: &mut GeneratorOutput,
	) -> Result<()> {
		generate_typescript_plain(uses, all, types, output)
	}
}


