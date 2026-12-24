use anyhow::{Result, anyhow, ensure};
use genco::Tokens;
use genco::lang::{Lang, Rust, rust};
use genco::prelude::*;

use super::expr::Elaborator;
use super::helpers::specialization_use;
use super::repr::{
	Codec, LanguageTokens, RustIo, RustRepr, RustSignature, RustWireCodec, TsDefault, TsIo,
	TsWireCodec, Wire, ts_narrowed, ts_size_context,
};
use super::traits::{Direction, IoRequirements, Names, Scalar};
use crate::ast::Ident;
use crate::generator::layout::{self, Layout};
use crate::hir::TypeId;
use crate::lang::JavaScript;
use crate::mir;

pub struct NativeCx<'a, L: Lang> {
	pub id: TypeId,
	/// the selected def_native overload
	pub variant: &'a Ident,
	pub native: &'a mir::NativeType,
	/// value params of the def (`argument(size)` + closure-converted captures), with
	/// resolved types
	pub params: &'a [(Ident, TypeId)],
	pub names: &'a dyn Names<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub lower: &'a dyn Fn(&mir::Expr, bool) -> Result<Tokens<L>>,
	pub match_branch: &'a dyn Fn(Tokens<L>, &mir::Pattern, Tokens<L>) -> Result<Tokens<L>>,
	pub match_test: &'a dyn Fn(Tokens<L>, &mir::Pattern) -> Result<Tokens<L>>,
}

impl<'a, L: Lang> AsRef<NativeCx<'a, L>> for NativeCx<'a, L> {
	fn as_ref(&self) -> &NativeCx<'a, L> {
		self
	}
}

/// Everything a native codegen needs to emit the module contents for one concrete
/// (monomorphized) native instance.
pub struct CodeCx<'a, L: Lang> {
	/// the `pub struct Args<'a> { ... }` declaration for this def's params (empty
	/// tokens when there are none)
	pub args_struct: &'a dyn Fn() -> Tokens<L>,
	pub args_param: &'a dyn Fn() -> Tokens<L>,
	pub pass_args: &'a dyn Fn(&mir::Type) -> Tokens<L>,
	pub exprs: &'a [mir::Expr],
	pub cast_to: &'a [TypeId],
	pub virtual_used: &'a dyn Fn(&str) -> bool,
	pub read: &'a dyn Fn(&mir::Expr, bool) -> Tokens<L>,
}

pub struct RustCx<'a> {
	pub core: NativeCx<'a, Rust>,
	pub code: CodeCx<'a, Rust>,
	pub requirements: IoRequirements<'a, Rust>,
	pub operand: &'a dyn Fn(&mir::Expr, bool) -> rust::Tokens,
	pub view: bool,
	pub take: bool,
	pub type_name: Option<&'a str>,
	pub move_only: bool,
	pub converts: bool,
}

pub struct TsCx<'a> {
	pub core: NativeCx<'a, JavaScript>,
	pub code: CodeCx<'a, JavaScript>,
	pub requirements: IoRequirements<'a, JavaScript>,
}

impl<'a> AsRef<NativeCx<'a, Rust>> for RustCx<'a> {
	fn as_ref(&self) -> &NativeCx<'a, Rust> {
		&self.core
	}
}

impl<'a> AsRef<NativeCx<'a, JavaScript>> for TsCx<'a> {
	fn as_ref(&self) -> &NativeCx<'a, JavaScript> {
		&self.core
	}
}

pub trait CodecCx<'a, L: LanguageTokens> {
	fn core(&self) -> &NativeCx<'a, L>;
	fn code(&self) -> &CodeCx<'a, L>;
	fn codec(&self) -> &'static str;
	fn func(&self, name: &str) -> String {
		format!("{name}_{}", self.codec())
	}
	/// a full `deserialize(input, args...)` call expression for a type-use,
	/// threading the use's bound arguments (assumes `input`/`args` in scope)
	fn deserialize_call(&self, u: &mir::Type) -> Tokens<L>
	where
		L: Layout,
	{
		self.deserialize_from(u, quote!(input))
	}
	fn deserialize_at(&self, u: &mir::Type, used: usize) -> Tokens<L>
	where
		L: Layout,
	{
		let pass = (self.code().pass_args)(u);
		let args = std::iter::once(quote!(input))
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call_at(self.core().names.deserialize(u.target), args, used)
	}
	fn deserialize_from(&self, u: &mir::Type, input: Tokens<L>) -> Tokens<L>
	where
		L: Layout,
	{
		let pass = (self.code().pass_args)(u);
		let args = std::iter::once(input)
			.chain((!pass.is_empty()).then_some(pass))
			.collect();
		layout::call(self.core().names.deserialize(u.target), args)
	}
	fn de_params(&self, input: Tokens<L>) -> Tokens<L> {
		let args = (self.code().args_param)();
		quote!(($input$(if !args.is_empty() => , $args)))
	}
}

pub struct RustCodecCx<'c, 'a> {
	cx: &'c RustCx<'a>,
	pub(crate) io: RustIo,
	pub wire: Wire,
	codec: &'static str,
}

impl<'a> std::ops::Deref for RustCodecCx<'_, 'a> {
	type Target = RustCx<'a>;
	fn deref(&self) -> &RustCx<'a> {
		self.cx
	}
}

impl<'a> CodecCx<'a, Rust> for RustCodecCx<'_, 'a> {
	fn core(&self) -> &NativeCx<'a, Rust> {
		&self.cx.core
	}
	fn code(&self) -> &CodeCx<'a, Rust> {
		&self.cx.code
	}
	fn codec(&self) -> &'static str {
		self.codec
	}
}

impl RustCodecCx<'_, '_> {
	pub fn signature(&self) -> RustSignature {
		self.io
			.signature(
				self.cx.requirements,
				self.cx.core.names.result(),
				self.cx.view,
			)
	}
	pub fn io(&self) -> (rust::Tokens, rust::Tokens, rust::Tokens) {
		let signature = self.signature();
		(signature.input, signature.output, signature.result)
	}
	pub fn input(&self) -> rust::Tokens {
		self.signature().input
	}
	pub fn scratch_output(&self) -> Result<rust::Tokens> {
		let core = &self.cx.core;
		self.cx
			.requirements
			.own_io(Direction::Output, core.types, core.id)?;
		Ok(quote!($(self.io.output())::new()))
	}
	pub fn de_generics(&self) -> rust::Tokens {
		self.signature().de_generics
	}
	pub fn de_where(&self) -> rust::Tokens {
		self.signature().de_where
	}
	pub fn ser_generics(&self) -> rust::Tokens {
		self.signature().ser_generics
	}
	pub fn ser_where(&self) -> rust::Tokens {
		self.signature().ser_where
	}
	pub fn size_generics(&self) -> rust::Tokens {
		self.signature().size_generics
	}
	pub fn size_context(&self) -> rust::Tokens {
		self.signature().size_context
	}
	pub fn size_where(&self) -> rust::Tokens {
		self.signature().size_where
	}
	pub fn sink(&self) -> rust::Tokens {
		quote!(output.sink_mut())
	}
}

pub struct TsCodecCx<'c, 'a> {
	cx: &'c TsCx<'a>,
	io: TsIo,
	pub wire: Wire,
	codec: &'static str,
}

impl<'a> std::ops::Deref for TsCodecCx<'_, 'a> {
	type Target = TsCx<'a>;
	fn deref(&self) -> &TsCx<'a> {
		self.cx
	}
}

impl<'a> CodecCx<'a, JavaScript> for TsCodecCx<'_, 'a> {
	fn core(&self) -> &NativeCx<'a, JavaScript> {
		&self.cx.core
	}
	fn code(&self) -> &CodeCx<'a, JavaScript> {
		&self.cx.code
	}
	fn codec(&self) -> &'static str {
		self.codec
	}
}

impl TsCodecCx<'_, '_> {
	fn io_type(&self, item: &str) -> Tokens<JavaScript> {
		let names = self.cx.core.names;
		match self.io.namespace {
			None => names.runtime_type(item),
			Some(namespace) => quote!($(names.runtime_type(namespace)).$item),
		}
	}
	pub fn own_io(&self, direction: Direction) -> Result<()> {
		let core = &self.cx.core;
		self.cx.requirements.own_io(direction, core.types, core.id)
	}
	pub fn input(&self) -> Tokens<JavaScript> {
		ts_narrowed(self.io_type("Input"), self.cx.requirements.input)
	}
	pub fn output(&self) -> Tokens<JavaScript> {
		ts_narrowed(self.io_type("Output"), self.cx.requirements.output)
	}
	pub fn size_context(&self) -> Tokens<JavaScript> {
		ts_size_context(self.cx.requirements.size)
	}
	pub fn sink(&self) -> Tokens<JavaScript> {
		quote!(output)
	}
}

impl<'a> RustCx<'a> {
	pub fn of_codec<C: RustWireCodec<R>, R: RustRepr>(&self) -> RustCodecCx<'_, 'a> {
		RustCodecCx {
			cx: self,
			io: C::IO,
			wire: C::WIRE,
			codec: <C as Codec<R>>::NAME,
		}
	}
}

impl<'a> TsCx<'a> {
	pub fn of_codec<C: TsWireCodec>(&self) -> TsCodecCx<'_, 'a> {
		TsCodecCx {
			cx: self,
			io: C::IO,
			wire: C::WIRE,
			codec: <C as Codec<TsDefault>>::NAME,
		}
	}
}

pub struct LowerCx<'a, L: Lang> {
	pub names: &'a dyn Names<L>,
	pub types: &'a mir::TypeMap,
	pub elab: &'a Elaborator<'a>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
}

impl<L: Lang> NativeCx<'_, L> {
	pub fn specialization_use(&self, name: &str) -> Result<&mir::Type> {
		specialization_use(self.native, name)
			.ok_or_else(|| anyhow!("generic {name:?} is not bound"))
	}
	pub fn specialization(&self, name: &str) -> Result<TypeId> {
		Ok(self.specialization_use(name)?.target)
	}
	pub fn helper(&self, name: &str, scalar: Scalar) -> Result<TypeId> {
		let id = self.specialization(name)?;
		ensure!(
			self.names.scalar(id) == Some(scalar),
			"`{name}` is {}, it has to be a `@scalar {}`",
			self.types[id].name.readable_name(),
			format!("{scalar:?}").to_lowercase()
		);
		Ok(id)
	}
	pub fn boxed(&self, slot: &Ident) -> bool {
		self.names.boxed(self.id, slot)
	}
	pub fn slot_ty(&self, slot: &Ident, target: TypeId) -> Tokens<L> {
		self.names.slot_ty(self.id, slot, target)
	}
	pub fn slot_new(&self, slot: &Ident, value: Tokens<L>) -> Tokens<L> {
		self.names.slot_new(self.id, slot, value)
	}
	pub fn field(&self, name: &str) -> String {
		self.names.field(self.id, name)
	}
	pub fn variant(&self, name: &str) -> String {
		self.names.variant(self.id, name)
	}
	pub fn member_type(&self, name: &str) -> String {
		self.names.member_type(self.id, name)
	}
	pub fn arg(&self, name: &str) -> String {
		self.names.arg(self.id, name)
	}
	pub fn runtime(&self, item: &str) -> Tokens<L> {
		self.names.runtime(item)
	}
	pub fn runtime_type(&self, item: &str) -> Tokens<L> {
		self.names.runtime_type(item)
	}
	pub fn error(&self) -> Tokens<L> {
		self.names.error()
	}
	/// an error the native lists in its `throws`
	pub fn thrown_id(&self, name: &str) -> Result<TypeId> {
		self.native
			.throws
			.iter()
			.find(|(_, id)| self.types[*id].name.item.as_str() == name)
			.map(|(_, id)| *id)
			.ok_or_else(|| {
				anyhow!(
					"{} fails with {name}: import the native from its library, or import {name} and list it in `throws`",
					self.types[self.id].name.readable_name()
				)
			})
	}
	pub fn thrown(&self, name: &str) -> Result<Tokens<L>> {
		Ok(self.names.ty(self.thrown_id(name)?))
	}
	/// the declared type of a virtual field, if the variant declares it
	pub fn virtual_field(&self, name: &str) -> Option<TypeId> {
		self.native
			.virtual_fields
			.iter()
			.find(|(n, _)| n.as_str() == name)
			.map(|(_, t)| t.target)
	}
}

impl RustCx<'_> {
	pub fn lt(&self) -> rust::Tokens {
		if self.view { quote!(<'i>) } else { quote!() }
	}
	pub fn this(&self) -> rust::Tokens {
		quote!(Ty$(self.lt()))
	}
	pub fn nominal(&self) -> rust::Tokens {
		match self.type_name {
			Some(name) => quote!($name$(self.lt())),
			None => self.this(),
		}
	}
	pub fn derive(&self) -> rust::Tokens {
		self.derive_with(false, false)
	}
	pub fn derive_with(&self, default: bool, error: bool) -> rust::Tokens {
		let extra = self
			.core
			.types
			.0
			.get(&self.core.id)
			.map(|d| d.derives.as_slice())
			.unwrap_or_default();
		let mut traits: Vec<rust::Tokens> = if self.move_only {
			vec![quote!(Debug)]
		} else {
			vec![quote!(Debug), quote!(Clone), quote!(PartialEq)]
		};
		if default {
			traits.push(quote!(Default));
		}
		for d in extra {
			traits.push(quote!($(d.as_str())));
		}
		if error {
			traits.push(quote!(thiserror::Error));
		}
		quote!(#[derive($(for t in traits join (, ) => $t))])
	}
	pub fn owned_this(&self) -> rust::Tokens {
		self.core.names.owned(self.core.id)
	}
	pub fn into_path(&self) -> rust::Tokens {
		if self.take {
			self.owned_this()
		} else {
			quote!(Ty)
		}
	}
	pub fn into_view_fn(&self, body: rust::Tokens) -> rust::Tokens {
		let owned = self.owned_this();
		if self.take {
			quote! {
				pub fn into_view(value: &mut $(&owned)) -> $(&owned) {
					$body
				}
			}
		} else {
			quote! {
				pub fn into_view<'i>(value: &'i mut $(&owned)) -> Ty<'i> {
					$body
				}
			}
		}
	}
}

pub struct CheckCx<'a, L: Lang> {
	pub requirement: &'a dyn Fn(TypeId, Option<&str>, Direction) -> Option<String>,
	pub label: &'a str,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a dyn Names<L>,
	pub lower: &'a dyn Fn(&mir::Expr) -> Result<Tokens<L>>,
	pub repr: &'a str,
}
