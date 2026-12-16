use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::Deref;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr, Value};
use pds2_core::specializer::eval::{Args, Scope, Target, Val};
use pds2_core::specializer::expr::Traced;
use pds2_core::specializer::expr::{Elaborator, describe};
use pds2_core::specializer::{CheckCx, Facets, Function, Registry, Wire, check};

pub use pds_bits_runtime::{Input, Output};

pub trait Encoder {
	fn encode(&self, cx: &Encoding, v: &Val, out: &mut Output) -> Result<()>;
	fn decode(&self, cx: &Encoding, t: &Target, input: &Input) -> Result<Construction>;
	fn min_size(&self, _cx: &Encoding, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
}

pub fn register_encoder(reg: &mut Facets, name: &str, encoder: impl Encoder + 'static) {
	reg.set_domain(
		name,
		pds2_core::specializer::Domain::On(pds2_core::specializer::Wire::Bits),
	);
	reg.register_encoder::<dyn Encoder>(name, Box::new(encoder));
}

pub fn read(input: &Input, n: u32) -> Result<u64> {
	let at = input.position();
	input
		.read(n)
		.map_err(|_| anyhow!("bit {at}: {n} bits needed, {} left", input.remaining()))
}

pub fn skip(input: &Input, n: usize) -> Result<()> {
	let at = input.position();
	input
		.skip(n)
		.map_err(|_| anyhow!("bit {at}: {n} bits needed, {} left", input.remaining()))
}

pub struct Encoding<'a> {
	pub elab: &'a Elaborator<'a>,
	sizes: RefCell<BTreeMap<TypeId, Option<usize>>>,
}

impl<'a> Deref for Encoding<'a> {
	type Target = Elaborator<'a>;
	fn deref(&self) -> &Elaborator<'a> {
		self.elab
	}
}

impl<'a> Encoding<'a> {
	pub fn new(elab: &'a Elaborator<'a>) -> Self {
		Encoding {
			elab,
			sizes: RefCell::default(),
		}
	}

	pub fn min_size(&self, id: TypeId) -> usize {
		let id = self.elab.resolve(id);
		if self.types().is_void(id) {
			return 0;
		}
		if let Some(known) = self.sizes.borrow().get(&id) {
			return known.unwrap_or(0);
		}
		let Ok((native, encoder)) = self.encoder(id) else {
			return 0;
		};
		self.sizes.borrow_mut().insert(id, None);
		let n = encoder.min_size(self, id, native);
		self.sizes.borrow_mut().insert(id, Some(n));
		n
	}

	fn encoder(&self, id: TypeId) -> Result<(&'a mir::NativeType, &'a dyn Encoder)> {
		let (native, name) = self.elab.encoder_name(id)?;
		let reg = self.elab.reg;
		let encoder = reg
			.encoder_of::<dyn Encoder>(native, name.as_str())
			.ok_or_else(|| {
				if reg.has_encoder_of(native, name.as_str()) {
					anyhow!(
						"{} uses encoder {name:?}, which doesn't write bits",
						self.name(id)
					)
				} else {
					anyhow!(
						"no encoder {name:?} is registered, {} uses it",
						self.name(id)
					)
				}
			})?;
		Ok((native, encoder))
	}

	pub fn encode(&self, e: &Expr, args: &Args, out: &mut Output) -> Result<()> {
		let Expr::Construct(id, c) = e else {
			bail!("{} is not a constant value", describe(e));
		};
		if self.types().is_void(*id) {
			return Ok(());
		}
		let (native, encoder) = self.encoder(*id)?;
		encoder.encode(
			self,
			&Val {
				id: *id,
				native,
				c,
				args,
			},
			out,
		)
	}

	pub fn encode_use(
		&self,
		u: &mir::Type,
		value: &Expr,
		scope: &Scope,
		out: &mut Output,
	) -> Result<()> {
		let value = self.typed(value.clone(), u.target)?;
		let args = self.use_args(u, scope)?;
		self.encode(&value, &args, out)
	}

	pub fn encode_root(&self, e: &Expr) -> Result<Vec<u8>> {
		let mut out = Output::new();
		self.encode(e, &Args::new(), &mut out)?;
		Ok(out.into_inner())
	}

	pub fn decode(&self, id: TypeId, args: &Args, input: &Input) -> Result<Expr> {
		let id = self.elab.resolve(id);
		if self.types().is_void(id) {
			return Ok(Expr::Construct(id, Construction::Record(vec![])));
		}
		let (native, encoder) = self.encoder(id)?;
		let c = encoder.decode(self, &Target { id, native, args }, input)?;
		Ok(Expr::Construct(id, c))
	}

	pub fn decode_use(&self, u: &mir::Type, scope: &Scope, input: &Input) -> Result<Expr> {
		let args = self.use_args(u, scope)?;
		self.decode(u.target, &args, input)
	}

	pub fn decode_root(&self, id: TypeId, bytes: &[u8]) -> Result<Expr> {
		let input = Input::new(bytes);
		let root = mir::Type {
			target: id,
			args: vec![],
		};
		let value = self.decode_use(&root, &Scope::of(&Args::new()), &input)?;
		let left = input.remaining();
		ensure!(
			left < 8 && read(&input, left as u32)? == 0,
			"{left} bits are left after {}",
			self.name(id)
		);
		Ok(value)
	}
}

pub struct Serialized;

impl Function for Serialized {
	fn call(&self, cx: &Elaborator, _ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let [value] = args else {
			bail!("`bits::serialized(value)` takes one value");
		};
		let value = cx.elaborate(value.clone())?;
		let bytes = Encoding::new(cx)
			.encode_root(&value)
			.context("bits::serialized(...)")?;
		Ok(Some(Expr::Const(Value::Bytes(bytes))))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<genco::lang::rust::Tokens>> {
		check::rust_serialized(cx, call, Wire::Bits)
	}
	fn ts_check(
		&self,
		cx: &CheckCx<pds2_core::lang::JavaScript>,
		call: &Traced,
	) -> Result<Option<pds2_core::lang::js::Tokens>> {
		check::ts_serialized_wire(cx, call, Wire::Bits)
	}
}

pub struct Deserialized;

impl Function for Deserialized {
	fn call(&self, cx: &Elaborator, ty: Option<TypeId>, args: &[Expr]) -> Result<Option<Expr>> {
		let Some(ty) = ty else {
			return Ok(None);
		};
		let [bytes] = args else {
			bail!("`bits::deserialized(bytes)` takes one value");
		};
		let bytes = match bytes {
			Expr::Call(..) => cx.elaborate(bytes.clone())?,
			e => cx.operand(e.clone())?,
		};
		let bytes = match bytes {
			Expr::Const(v) | Expr::Construct(_, Construction::Literal(v))
				if let Some(b) = v.bytes() =>
			{
				b
			}
			e => bail!("bits::deserialized(...) takes bytes, got {}", describe(&e)),
		};
		let value = Encoding::new(cx)
			.decode_root(ty, &bytes)
			.with_context(|| format!("bits::deserialized(...) as {}", cx.name(ty)))?;
		Ok(Some(value))
	}
	fn rust_check(
		&self,
		cx: &CheckCx<genco::lang::Rust>,
		call: &Traced,
	) -> Result<Option<genco::lang::rust::Tokens>> {
		check::rust_deserialized(cx, call, Wire::Bits)
	}
	fn ts_check(
		&self,
		cx: &CheckCx<pds2_core::lang::JavaScript>,
		call: &Traced,
	) -> Result<Option<pds2_core::lang::js::Tokens>> {
		check::ts_deserialized_wire(cx, call, Wire::Bits)
	}
}

pub fn register(reg: &mut Registry) {
	reg.library("bits")
		.set_codec(pds2_core::specializer::Wire::Bits)
		.register_function("serialized", Serialized)
		.register_function("deserialized", Deserialized);
}
