use anyhow::{Context as _, Result, anyhow, bail, ensure};
use pds2_core::ast::{FieldRefSegment, Ident};
use pds2_core::codec::builder::eq;
use pds2_core::codec::{
	CodecError, CodecIr, CodecLowering, ConstructKind, IrExpr, IrType, LoweringCx, MirScope,
};
use pds2_core::hir::{self, HirSpecializerCtx, TypeId};
use pds2_core::generator::common::scalar_of;
use pds2_core::mir::{self, Construction, Expr, FieldItem, TypeKind, TypeMap};
use pds2_core::specializer::expr::{Elaborator, ValueModel};
use pds2_core::specializer::{AstHir, BoxCost, Scalar, ViewPolicy};
use pds2_core::struct_ir::{Field, StructEnv, StructIr, StructLowering, Type};

#[derive(Clone, Copy)]
pub struct Container;

pub struct ContainerField<'a> {
	pub name: &'a Ident,
	pub ty: &'a mir::Type,
	pub load_from: Option<&'a Expr>,
	pub computed: Option<&'a Expr>,
}

pub fn view(native: &mir::NativeType) -> Option<Vec<ContainerField<'_>>> {
	let (spec, _) = native.specializer.as_ref()?;
	if spec.as_str() != "container" {
		return None;
	}
	native
		.body
		.iter()
		.zip(native.fields.iter())
		.map(|(item, (name, ty))| {
			let load_from = match item.kind.as_str() {
				"field" | "computed_field" => None,
				"virtual_field" => Some(item.arg("value")?),
				_ => return None,
			};
			Some(ContainerField {
				name,
				ty,
				load_from,
				computed: match item.kind.as_str() {
					"computed_field" => Some(item.arg("value")?),
					_ => None,
				},
			})
		})
		.collect()
}

pub fn is_container(types: &TypeMap, id: TypeId) -> bool {
	matches!(&types[id].kind, TypeKind::Native(n) if view(n).is_some())
}

fn downs(f: &mir::Field) -> Option<Vec<&Ident>> {
	f.0.iter()
		.map(|i| match &i.segment {
			FieldRefSegment::Down { to, .. } => Some(to),
			_ => None,
		})
		.collect()
}

fn written_from(e: &Expr, fields: &[ContainerField]) -> Result<Expr> {
	let sub = |e: &Expr| written_from(e, fields).map(Box::new);
	Ok(match e {
		Expr::Field(f) => {
			let virt = f.0.first().and_then(|i| match &i.segment {
				FieldRefSegment::Down { to, .. } => fields
					.iter()
					.find(|s| s.name == to)
					.and_then(|s| s.load_from),
				_ => None,
			});
			match virt {
				Some(from) => {
					ensure!(f.0.len() == 1, "{f:?} reads a part of a virtual field");
					from.clone()
				}
				None => e.clone(),
			}
		}
		Expr::Construct(_, Construction::Literal(_)) => e.clone(),
		Expr::Cast(e, to) => Expr::Cast(sub(e)?, *to),
		Expr::Binary(op, a, b) => Expr::Binary(*op, sub(a)?, sub(b)?),
		Expr::Compare(op, a, b, ty) => Expr::Compare(*op, sub(a)?, sub(b)?, *ty),
		_ => bail!("a computed field takes references, numbers and arithmetic"),
	})
}

fn computed_parts(
	types: &TypeMap,
	fields: &[ContainerField],
	path: &mut Vec<FieldItem>,
	value: &Expr,
	out: &mut Vec<(Expr, Expr)>,
) -> Result<()> {
	if let Expr::Construct(id, Construction::Record(parts)) = value {
		for (name, part) in parts {
			let to = part
				.ty()
				.ok_or_else(|| anyhow!("{name:?} has no type"))?;
			path.push(FieldItem {
				from: (*id).into(),
				segment: FieldRefSegment::Down {
					to: name.clone(),
					ignore_delegation: false,
				},
				to: to.into(),
				local: false.into(),
			});
			computed_parts(types, fields, path, part, out)
				.with_context(|| format!("{name:?}"))?;
			path.pop();
		}
		return Ok(());
	}
	let ty = value.ty().ok_or_else(|| anyhow!("value has no type"))?;
	ensure!(
		scalar_of(types, ty).is_some_and(|s| s.is_number() || s == Scalar::Bool),
		"a computed field is a number, a bool or a record of them"
	);
	let written = written_from(value, fields)?;
	let stored = mir::Field(path.clone());
	if let Expr::Field(f) = &written
		&& downs(f).is_some_and(|f| Some(f) == downs(&stored))
	{
		return Ok(());
	}
	out.push((written, Expr::Field(stored)));
	Ok(())
}

fn computed_checks(
	types: &TypeMap,
	holder: TypeId,
	fields: &[ContainerField],
) -> Result<Vec<(Ident, Expr, Expr)>> {
	let mut out = Vec::new();
	for (idx, f) in fields.iter().enumerate() {
		let Some(value) = f.computed else {
			continue;
		};
		let mut late = None;
		value.walk(&mut |e| {
			if let Expr::Field(r) = e
				&& let Some(FieldRefSegment::Down { to, .. }) = r.0.first().map(|i| &i.segment)
				&& !fields[..idx].iter().any(|s| s.name == to)
			{
				late = Some(to.clone());
			}
		});
		if let Some(late) = late {
			bail!(
				"computed field {:?} uses {late:?}, which is not read before it",
				f.name
			);
		}
		let mut path = vec![FieldItem {
			from: holder.into(),
			segment: FieldRefSegment::Down {
				to: f.name.clone(),
				ignore_delegation: false,
			},
			to: f.ty.target.into(),
			local: false.into(),
		}];
		let mut parts = Vec::new();
		computed_parts(types, fields, &mut path, value, &mut parts)
			.with_context(|| format!("computed field {:?}", f.name))?;
		out.extend(parts.into_iter().map(|(a, b)| (f.name.clone(), a, b)));
	}
	Ok(out)
}

impl AstHir for Container {
	fn fields(&self, ctx: &HirSpecializerCtx) -> Result<Vec<(Ident, hir::TypeKind)>> {
		ctx.body
			.iter()
			.map(|f| {
				let name = f.expect_name()?;
				if f.kind.as_str() == "virtual_field" {
					ensure!(
						!matches!(
							f.args.get(&Ident::new("value")),
							Some(hir::Expr::Const(_)) | None
						),
						"virtual_field {name:?} needs a `value` computed from the container"
					);
				}
				let ty =
					f.ty.clone()
						.ok_or_else(|| anyhow!("field {name:?} has no type"))?;
				Ok((name.clone(), ty))
			})
			.collect()
	}
}

impl StructLowering for Container {
	fn is_nominal(&self) -> bool {
		true
	}
	fn view_policy(&self) -> ViewPolicy {
		ViewPolicy::Composite
	}
	fn lower_struct(&self, env: &StructEnv) -> Result<StructIr> {
		let fields = view(env.native).ok_or_else(|| anyhow!("malformed container"))?;
		if let Some(types) = env.types {
			computed_checks(types, TypeId::default(), &fields)?;
		}
		let defs = fields
			.into_iter()
			.map(|f| match f.load_from {
				Some(_) => Field::comment(f.name.clone()),
				None => Field::named(
					f.name.clone(),
					Type::ref_boxable(f.ty.target, f.name.clone(), BoxCost::High),
				),
			})
			.collect();
		Ok(StructIr::nominal(Type::product(defs)))
	}
	fn lower_field(
		&self,
		cx: &LoweringCx,
		base: IrExpr,
		id: TypeId,
		native: &mir::NativeType,
		name: &Ident,
		scope: &MirScope,
	) -> Result<IrExpr> {
		let fields = view(native).ok_or_else(|| anyhow!("malformed container"))?;
		let f = fields
			.iter()
			.find(|f| f.name == name)
			.ok_or_else(|| anyhow!("{} has no field {name:?}", cx.name(id)))?;
		match f.load_from {
			Some(from) => {
				let mut sub = scope.clone();
				sub.self_val = Some((id, base));
				let val = cx.lower_mir(from, &sub)?;
				Ok(IrExpr::Coerce {
					val: Box::new(val),
					ty: f.ty.target,
				})
			}
			None => Ok(IrExpr::RecordField {
				base: Box::new(base),
				field: name.clone(),
			}),
		}
	}
}

impl ValueModel for Container {
	fn construct(
		&self,
		cx: &Elaborator,
		id: TypeId,
		native: &mir::NativeType,
		value: &Expr,
	) -> Result<Construction> {
		let Expr::Record(given) = value else {
			bail!(
				"{} is written as a record `(field: value, ...)`",
				cx.name(id)
			);
		};
		let fields = view(native).ok_or_else(|| anyhow!("malformed container"))?;
		let stored: Vec<&ContainerField> =
			fields.iter().filter(|f| f.load_from.is_none()).collect();
		for (n, _) in given {
			ensure!(
				stored.iter().any(|f| f.name == n),
				"{} has no stored field {n:?}",
				cx.name(id)
			);
		}
		let mut out = Vec::new();
		for f in stored {
			let e = match given.iter().find(|(n, _)| n == f.name) {
				Some((_, e)) => cx
					.coerce(e.clone(), f.ty.target)
					.with_context(|| format!("field {:?}", f.name))?,
				None if cx.types.is_void(f.ty.target) => {
					cx.build(f.ty.target, &Expr::Record(vec![]))?
				}
				None => bail!("{} needs field {:?}", cx.name(id), f.name),
			};
			out.push((f.name.clone(), e));
		}
		Ok(Construction::Record(out))
	}
}

impl CodecLowering for Container {
	fn lower(&self, cx: &LoweringCx) -> Result<CodecIr> {
		let fields = view(cx.native).ok_or_else(|| anyhow!("malformed container"))?;

		let enc_scope = MirScope::for_self(cx.id);
		let mut enc = cx.block();
		for (name, written, stored) in computed_checks(cx.types, cx.id, &fields)? {
			let got = cx.lower_mir(&stored, &enc_scope)?;
			let expected = cx.lower_mir(&written, &enc_scope)?;
			enc.guard(
				eq(got.clone(), expected.clone()),
				CodecError::VirtualFieldMismatch {
					field: name,
					got: Box::new(got),
					expected: Box::new(expected),
				},
			);
		}
		for f in fields.iter().filter(|f| f.computed.is_none()) {
			let val = cx
				.lower_field(cx.id, IrExpr::SelfVal, f.name, &enc_scope)
				.with_context(|| format!("field {:?}", f.name))?;
			cx.encode_use(&mut enc, f.ty, val, &enc_scope)
				.with_context(|| format!("field {:?}", f.name))?;
		}

		let mut dec = cx.block();
		let mut read: Vec<(Ident, IrExpr)> = Vec::new();
		for f in &fields {
			let scope = MirScope::empty().with_fields(read.clone());
			if let Some(value) = f.computed {
				let val = cx
					.lower_mir(value, &scope)
					.with_context(|| format!("computed field {:?}", f.name))?;
				let val = dec.let_val(f.name.as_str(), IrType::Pds(f.ty.target), val);
				read.push((f.name.clone(), val));
				continue;
			}
			let val = cx
				.decode_use(&mut dec, f.name.as_str(), f.ty, &scope)
				.with_context(|| format!("field {:?}", f.name))?;
			read.push((f.name.clone(), val));
		}
		let full_scope = MirScope::empty().with_fields(read.clone());
		for f in &fields {
			let Some(from) = f.load_from else {
				continue;
			};
			let expected = IrExpr::Coerce {
				val: Box::new(
					cx.lower_mir(from, &full_scope)
						.with_context(|| format!("virtual field {:?}", f.name))?,
				),
				ty: f.ty.target,
			};
			let (_, got) = read
				.iter()
				.find(|(n, _)| n == f.name)
				.expect("every field was read");
			dec.guard(
				eq(got.clone(), expected.clone()),
				CodecError::VirtualFieldMismatch {
					field: f.name.clone(),
					got: Box::new(got.clone()),
					expected: Box::new(expected),
				},
			);
		}
		let stored: Vec<(Ident, IrExpr)> = read
			.into_iter()
			.filter(|(n, _)| fields.iter().any(|f| f.name == n && f.load_from.is_none()))
			.collect();
		let ret = IrExpr::Construct {
			ty: cx.id,
			kind: ConstructKind::Record(stored),
		};
		Ok(cx.ir(enc.finish_unit(), dec.finish(ret)))
	}
}

pds2_core::delegate_rust_codec_ir!(Container);
pds2_core::delegate_ts_codec_ir!(Container);

