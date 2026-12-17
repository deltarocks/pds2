use std::cell::RefCell;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::ops::Deref;

use anyhow::{Result, anyhow, bail, ensure};
use pds2_core::hir::TypeId;
use pds2_core::mir::{self, Construction, Expr};
use pds2_core::specializer::{
	Codec, Facets, Registry, RustDefault, RustBacking, RustIo, RustShared, RustView, RustWireCodec, TsDefault,
	TsIo, TsWireCodec, Wire, WireCodec,
};
use pds2_core::specializer::eval::{Args, Scope, Target, Val};
use pds2_core::specializer::expr::{Elaborator, describe};

use crate::Input;

pub struct Bytes;

impl WireCodec for Bytes {
	const NAME: &'static str = "bytes";
	const WIRE: Wire = Wire::Bytes;
}

const BORROWED: RustIo = RustIo {
	input: ("crate::pds", "Input"),
	output: ("crate::pds", "Output"),
	from_slice: "new",
	backing: None,
};

const SHARED: RustIo = RustIo {
	from_slice: "copy_from_slice",
	backing: Some(RustBacking {
		bound: ("crate::pds", "Backing"),
		over_slice: ("crate::pds", "BytesInput"),
	}),
	..BORROWED
};

impl Codec<RustDefault> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustDefault> for Bytes {
	const IO: RustIo = BORROWED;
}

impl Codec<RustShared> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustShared> for Bytes {
	const IO: RustIo = SHARED;
}

impl Codec<RustView> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl RustWireCodec<RustView> for Bytes {
	const IO: RustIo = BORROWED;
}

impl Codec<TsDefault> for Bytes {
	const NAME: &'static str = <Self as WireCodec>::NAME;
}

impl TsWireCodec for Bytes {
	const IO: TsIo = TsIo { namespace: None };
}

pub trait Encoder<C: WireCodec = Bytes> {
	fn encode(&self, cx: &Encoding<C>, v: &Val, out: &mut Vec<u8>) -> Result<()>;
	fn decode(&self, cx: &Encoding<C>, t: &Target, input: &mut Input) -> Result<Construction>;
	fn min_size(&self, _cx: &Encoding<C>, _id: TypeId, _native: &mir::NativeType) -> usize {
		0
	}
}

pub fn register_encoder<C: WireCodec>(
	reg: &mut Facets,
	name: &str,
	encoder: impl Encoder<C> + 'static,
) {
	reg.register_encoder::<dyn Encoder<C>>(name, C::NAME, Box::new(encoder));
}

pub struct CodecRoots {
	pub encode: fn(&Elaborator, &Expr) -> Result<Vec<u8>>,
	pub decode: fn(&Elaborator, TypeId, &[u8]) -> Result<(Expr, BTreeMap<String, usize>)>,
}

pub fn register_codec<C: WireCodec>(reg: &mut Registry) {
	reg.register_codec_wire::<C>();
	reg.register_codec_roots(
		C::NAME,
		CodecRoots {
			encode: |elab, value| Encoding::<C>::new(elab).encode_root(value),
			decode: |elab, ty, bytes| {
				let enc = Encoding::<C>::new(elab);
				let value = enc.decode_root(ty, bytes)?;
				Ok((value, enc.skipped()))
			},
		},
	);
}

pub fn write_varint(out: &mut Vec<u8>, mut v: u64) {
	while v >= 0x80 {
		out.push((v as u8) | 0x80);
		v >>= 7;
	}
	out.push(v as u8);
}

pub struct Encoding<'a, C: WireCodec = Bytes> {
	pub elab: &'a Elaborator<'a>,
	skipped: RefCell<BTreeMap<String, usize>>,
	sizes: RefCell<BTreeMap<TypeId, Option<usize>>>,
	codec: PhantomData<C>,
}

impl<'a, C: WireCodec> Deref for Encoding<'a, C> {
	type Target = Elaborator<'a>;
	fn deref(&self) -> &Elaborator<'a> {
		self.elab
	}
}

impl<'a, C: WireCodec> Encoding<'a, C> {
	pub fn new(elab: &'a Elaborator<'a>) -> Self {
		Encoding {
			elab,
			skipped: RefCell::default(),
			sizes: RefCell::default(),
			codec: PhantomData,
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

	pub fn skip(&self, what: String) {
		*self.skipped.borrow_mut().entry(what).or_default() += 1;
	}

	pub fn skipped(&self) -> BTreeMap<String, usize> {
		self.skipped.take()
	}

	pub fn encode_number(&self, ty: TypeId, n: i128, out: &mut Vec<u8>) -> Result<()> {
		self.encode(&self.number(ty, n)?, &Args::new(), out)
	}

	fn encoder(&self, id: TypeId) -> Result<(&'a mir::NativeType, &'a dyn Encoder<C>)> {
		let (native, name) = self.elab.encoder_name(id)?;
		let reg = self.elab.reg;
		let encoder = reg
			.encoder_of::<dyn Encoder<C>>(native, name.as_str())
			.ok_or_else(|| {
				if reg.has_encoder_of(native, name.as_str()) {
					anyhow!(
						"{} uses encoder {name:?}, which doesn't write {}",
						self.name(id),
						C::NAME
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

	pub fn encode(&self, e: &Expr, args: &Args, out: &mut Vec<u8>) -> Result<()> {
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

	pub fn encode_root(&self, e: &Expr) -> Result<Vec<u8>> {
		let mut out = Vec::new();
		self.encode(e, &Args::new(), &mut out)?;
		Ok(out)
	}

	pub fn encode_use(
		&self,
		u: &mir::Type,
		value: &Expr,
		scope: &Scope,
		out: &mut Vec<u8>,
	) -> Result<()> {
		let value = self.typed(value.clone(), u.target)?;
		let args = self.use_args(u, scope)?;
		self.encode(&value, &args, out)
	}

	pub fn decode(&self, id: TypeId, args: &Args, input: &mut Input) -> Result<Expr> {
		let named = self.types().nominal(id);
		let id = self.elab.resolve(id);
		if self.types().is_void(id) {
			return Ok(Expr::Construct(id, Construction::Record(vec![])));
		}
		let (native, encoder) = self.encoder(id)?;
		let c = encoder.decode(self, &Target { id, native, args }, input)?;
		Ok(Expr::Construct(named.unwrap_or(id), c))
	}

	pub fn decode_use(&self, u: &mir::Type, scope: &Scope, input: &mut Input) -> Result<Expr> {
		let args = self.use_args(u, scope)?;
		self.decode(u.target, &args, input)
	}

	pub fn decode_root(&self, id: TypeId, bytes: &[u8]) -> Result<Expr> {
		let mut input = Input::new(bytes);
		let root = mir::Type {
			target: id,
			args: vec![],
		};
		let value = self.decode_use(&root, &Scope::of(&Args::new()), &mut input)?;
		ensure!(
			input.remaining() == 0,
			"{} bytes are left after {}",
			input.remaining(),
			self.name(id)
		);
		Ok(value)
	}
}
