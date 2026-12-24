use std::collections::BTreeMap;
use std::rc::Rc;

use anyhow::{Context as _, Result, bail};
use genco::prelude::*;

use crate::ast::Ident;
use crate::generator::common::{self, Inlining, sanitize, scalar_of};
use crate::generator::naming::{self, Modules};
use crate::generator::requirements::{self, Bounds, Requirements};
use crate::hir::TypeId;
use crate::lang::{JavaScript, js};
use crate::mir::{self, TypeKind, TypeMap, Value};
use crate::specializer::{
	Direction, Names, Registry, Scalar, StructCodegen, TsDefault, Wire, specialization_use,
};

pub(super) type Tokens = js::Tokens;

pub(super) struct TsMeta<'a> {
	pub(super) raw_names: Rc<BTreeMap<TypeId, String>>,
	pub(super) modules: Rc<Modules>,
	pub(super) fields: Rc<BTreeMap<TypeId, naming::Scope>>,
	pub(super) variants: Rc<BTreeMap<TypeId, naming::Scope>>,
	pub(super) here: Vec<String>,
	pub(super) types: &'a TypeMap,
	pub(super) reg: &'a Registry,
	pub(super) inlining: Inlining,
	pub(super) wire: Wire,
	pub(super) codecs: Rc<common::Codecs>,
	pub(super) requirements: Rc<Requirements<'a, JavaScript>>,
	pub(super) codec: Option<Rc<str>>,
}

impl<'a> TsMeta<'a> {
	pub(super) fn new(types: &'a TypeMap, reg: &'a Registry) -> Result<Self> {
		let mut fields = BTreeMap::new();
		let mut variants = BTreeMap::new();
		for (id, def) in &types.0 {
			if let Some(truthy) = &def.ts_bool {
				let TypeKind::Native(n) = &def.kind else {
					bail!("ts_bool on {:?}, which is not a union", def.name);
				};
				reg.codegen_as::<TsDefault>(n)
					.with_context(|| format!("no TypeScript codegen for {:?}", def.name))?
					.check_ts_bool(types, n, truthy)
					.with_context(|| format!("in {:?}", def.name))?;
			}
			if def.mangle
				&& let TypeKind::Native(n) = &def.kind
			{
				let m = reg.members_of(types, *id, n);
				if !m.fields.is_empty() {
					fields.insert(
						*id,
						naming::Scope::mangled(
							naming::Case::Snake,
							m.fields.iter().map(Ident::as_str),
						),
					);
				}
				if !m.variants.is_empty() {
					variants.insert(
						*id,
						naming::Scope::mangled(
							naming::Case::Snake,
							m.variants.iter().map(Ident::as_str),
						),
					);
				}
			}
		}
		let codecs = common::codecs::<TsDefault>(types, reg)?;
		let requirements = requirements::analyze::<TsDefault>(types, reg, &codecs)?;
		Ok(Self {
			raw_names: Rc::new(common::raw_names(types)),
			modules: Rc::new(naming::raw_modules(types)?),
			fields: Rc::new(fields),
			variants: Rc::new(variants),
			here: vec![],
			types,
			reg,
			inlining: Inlining::default(),
			wire: Wire::Bytes,
			codecs: Rc::new(codecs),
			requirements: Rc::new(requirements),
			codec: None,
		})
	}
	pub(super) fn at(&self, id: TypeId) -> Self {
		let path = self.modules.path(id);
		Self {
			raw_names: self.raw_names.clone(),
			modules: self.modules.clone(),
			fields: self.fields.clone(),
			variants: self.variants.clone(),
			here: path[..path.len() - 1]
				.iter()
				.map(|m| m.stem.clone())
				.collect(),
			types: self.types,
			reg: self.reg,
			inlining: Inlining::default(),
			wire: crate::mir::domain::wire(self.types, self.reg, id).unwrap_or(Wire::Bytes),
			codecs: self.codecs.clone(),
			requirements: self.requirements.clone(),
			codec: self.codec.clone(),
		}
	}
	pub(super) fn requirements(&self, id: TypeId) -> Bounds<JavaScript> {
		self.requirements_in(id, self.codec.as_deref())
	}
	pub(super) fn requirements_in(&self, id: TypeId, codec: Option<&str>) -> Bounds<JavaScript> {
		let codec = self.codecs.codec_for(id, codec);
		let declared = |bound: &str| -> Tokens {
			quote!($(js::import(format!("{}pds_native.ts", self.up()), bound).into_type()))
		};
		self.requirements.of(id, codec, self, &declared)
	}
	pub(super) fn io_type(&self, item: &str) -> Tokens {
		match self.reg.ts_io(self.wire).and_then(|io| io.namespace) {
			Some(namespace) => quote!($(Names::runtime_type(self, namespace)).$item),
			None => Names::runtime_type(self, item),
		}
	}
	pub(super) fn with_codec(&self, id: TypeId, codec: Option<&str>) -> Self {
		Self {
			codec: codec.map(Rc::from),
			..self.at(id)
		}
	}
	fn codec_name(&self, id: TypeId, name: &str, codec: Option<&str>) -> String {
		match codec.and_then(|c| self.codecs.codec_for(id, Some(c))) {
			Some(c) => format!("{name}_{c}"),
			None => name.to_owned(),
		}
	}
	pub(super) fn up(&self) -> String {
		"../".repeat(self.here.len() + 1)
	}
	pub(super) fn name_str(&self, id: TypeId) -> String {
		assert!(id.is_valid());
		format!("pds_{}", self.raw_names[&id])
	}
	fn module(&self, id: TypeId) -> js::Import {
		let path = self.modules.path(id);
		let (dir, file) = path.split_at(path.len() - 1);
		let here: Vec<&str> = self.here.iter().map(String::as_str).collect();
		let dir: Vec<&str> = dir.iter().map(|m| m.stem.as_str()).collect();
		let (up, rest) = naming::relative(&here, &dir);
		let prefix = if up == 0 {
			"./".to_owned()
		} else {
			"../".repeat(up)
		};
		let target = rest
			.into_iter()
			.chain([file[0].stem.as_str()])
			.collect::<Vec<_>>()
			.join("/");
		let alias = std::iter::once("pds")
			.chain(path.iter().map(|m| m.ident.as_str()))
			.collect::<Vec<_>>()
			.join("$");
		js::import(format!("{prefix}{target}.ts"), alias).into_wildcard()
	}
	pub(super) fn item(&self, id: TypeId, item: impl Into<String>) -> Tokens {
		let module = self.module(id);
		let item = item.into();
		quote!($module.$item)
	}
	fn inline_ty(&self, id: TypeId) -> Option<Tokens> {
		let TypeKind::Native(native) = &self.types[id].kind else {
			return None;
		};
		let codegen = self.reg.codegen_as::<TsDefault>(native)?;
		self.inlining
			.try_inline(id, || codegen.inline_ty(id, native, self))
	}
	fn native_codegen(
		&self,
		id: TypeId,
	) -> Option<(&mir::NativeType, &dyn StructCodegen<JavaScript, TsDefault>)> {
		let TypeKind::Native(native) = &self.types[id].kind else {
			return None;
		};
		Some((native, self.reg.codegen_as::<TsDefault>(native)?))
	}
	fn nullable(&self, id: TypeId) -> bool {
		let id = common::resolve_alias(self.types, id);
		self.types.is_void(id) || self.native_codegen(id).is_some_and(|(n, c)| c.nullable(n))
	}
	pub(super) fn literal(&self, value: &Value, ty: TypeId) -> Tokens {
		if let Value::UnionDescriminator(id) = value
			&& ty.is_valid()
		{
			if let Some(b) = self.types.ts_bool(ty, id.as_str()) {
				return quote!($(b.to_string()));
			}
			return quote!({ kind: $(quoted(Names::variant(self, ty, id.as_str()))) });
		}
		literal(self.types, value, ty)
	}
}

pub(crate) fn literal(types: &TypeMap, value: &Value, ty: TypeId) -> Tokens {
	let scalar = ty.is_valid().then(|| scalar_of(types, ty)).flatten();
	let wide = matches!(scalar, Some(Scalar::I64 | Scalar::U64));
	let bytes = |b: &[u8]| quote!(new Uint8Array([$(for b in b join(, ) => $(*b))]));
	let int = |n: String| -> Tokens {
		if wide {
			quote!($(format!("{n}n")))
		} else {
			quote!($n)
		}
	};
	match value {
		Value::Signed(n) => int(n.to_string()),
		Value::Unsigned(n) => int(n.to_string()),
		Value::Bool(b) => quote!($(b.to_string())),
		Value::Float(f) => quote!($(format!("{f:?}"))),
		Value::Bytes(b) => bytes(b),
		Value::Bits(b) => {
			let text: String = b.iter().map(|b| if b { '1' } else { '0' }).collect();
			quote!($(quoted(text)))
		}
		Value::Nibbles(n) => {
			let text: String = n.iter().map(|d| format!("{d:x}")).collect();
			quote!($(quoted(text)))
		}
		Value::String(s) if scalar == Some(Scalar::Bytes) => bytes(s.as_bytes()),
		Value::String(s) => quote!($(quoted(s.as_str()))),
		Value::UnionDescriminator(id) => {
			quote!({ kind: $(quoted(sanitize(id.as_str()))) })
		}
	}
}

impl Names<JavaScript> for TsMeta<'_> {
	fn ty(&self, id: TypeId) -> Tokens {
		self.inline_ty(id).unwrap_or_else(|| {
			let module = self.module(id).into_type();
			quote!($module.Ty)
		})
	}
	fn serialize(&self, id: TypeId) -> Tokens {
		self.codec_fn(id, "serialize", None)
	}
	fn deserialize(&self, id: TypeId) -> Tokens {
		self.codec_fn(id, "deserialize", None)
	}
	fn size_of(&self, id: TypeId) -> Tokens {
		self.codec_fn(id, "size_of", None)
	}
	fn from_ir(&self, id: TypeId, codec: &str) -> bool {
		let id = common::resolve_alias(self.types, id);
		let TypeKind::Native(native) = &self.types[id].kind else {
			return false;
		};
		(self.reg.functions_as::<TsDefault>(native).iter()).any(|(name, f)| *name == codec && f.from_ir())
	}
	fn requires(&self, id: TypeId, direction: Direction) -> bool {
		let codec = self.codecs.codec_for(id, self.codec.as_deref());
		self.requirements.has(id, codec, direction)
	}
	fn codec_fn(&self, id: TypeId, name: &str, codec: Option<&str>) -> Tokens {
		let name = self.codec_name(id, name, codec.or(self.codec.as_deref()));
		self.item(id, &name)
	}
	fn boxed(&self, owner: TypeId, slot: &Ident) -> bool {
		self.native_codegen(owner).is_some_and(|(n, c)| {
			c.wraps_nullable(n, slot)
				&& specialization_use(n, slot.as_str()).is_some_and(|u| self.nullable(u.target))
		})
	}
	fn slot_ty(&self, owner: TypeId, slot: &Ident, target: TypeId) -> Tokens {
		let ty = Names::ty(self, target);
		if self.boxed(owner, slot) {
			quote!({ value: $ty })
		} else {
			ty
		}
	}
	fn slot_new(&self, owner: TypeId, slot: &Ident, value: Tokens) -> Tokens {
		if self.boxed(owner, slot) {
			quote!({ value: $value })
		} else {
			value
		}
	}
	fn nominal(&self, id: TypeId) -> bool {
		self.types.nominal(id).is_some()
	}
	fn scalar(&self, id: TypeId) -> Option<Scalar> {
		common::resolved_scalar_of(self.types, self.reg, id)
	}
	fn item(&self, id: TypeId, name: &str) -> Tokens {
		TsMeta::item(self, id, name)
	}
	fn runtime(&self, item: &str) -> Tokens {
		quote!($(js::import(format!("{}pds.ts", self.up()), item)))
	}
	fn runtime_type(&self, item: &str) -> Tokens {
		quote!($(js::import(format!("{}pds.ts", self.up()), item).into_type()))
	}
	fn field(&self, owner: TypeId, name: &str) -> String {
		let id = common::resolve_alias(self.types, owner);
		self.fields
			.get(&id)
			.map_or_else(|| name.to_owned(), |s| s.get(name))
	}
	fn variant(&self, owner: TypeId, name: &str) -> String {
		let id = common::resolve_alias(self.types, owner);
		self.variants
			.get(&id)
			.map_or_else(|| name.to_owned(), |s| s.get(name))
	}
	fn arg(&self, _owner: TypeId, name: &str) -> String {
		common::arg_local(&Ident::new(name))
	}
}
