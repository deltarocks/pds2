use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, anyhow, bail};

use crate::ast::Ident;
use crate::codec::{
	BitPattern, Block, CmpOp, CodecError, CodecIr, CodecRuntime, ConstructKind, Endian, IntBinOp,
	IrConst, IrExpr, IrPattern, IrType, IrVisitor, Op, Stmt, VarId, walk_op,
};
use crate::generator::common::scalar_of;
use crate::hir::TypeId;
use crate::mir::{self, ConstKind, ConstVal, TypeKind, TypeMap, Value};
use crate::specializer::expr::Elaborator;
use crate::specializer::model::ident;
use crate::specializer::{Registry, Scalar, Wire};

/// Lean 4 runtime namespace emitted inside `namespace Pds` whenever wire codecs are generated.
pub const LEAN_CODEC_PRELUDE: &str = r#"namespace Codec

inductive Error where
  | notEnoughData
  | exceedsFixedSize
  | invalidLength
  | invalidUtf8
  | noArmMatched
  | integerOverflow
  | unsortedSet
  | unknownEnumValue (value : Int)
  | defaultEncoded
  | duplicateMapKey
  | invalidPadding
  | virtualFieldMismatch (field : String)
  | thrown (name : String)
  | other (msg : String)
  deriving Repr, BEq, DecidableEq

abbrev EncodeBytesM (α : Type) := StateT (List UInt8) (Except Error) α
abbrev BytesM (α : Type) := StateT (List UInt8) (Except Error) α

structure BitState where
  bits : List Bool
  pos : Nat
  deriving Repr, BEq

abbrev EncodeBitsM (α : Type) := StateT BitState (Except Error) α
abbrev BitsM (α : Type) := StateT BitState (Except Error) α

def runEncodeBytes (m : EncodeBytesM Unit) : Except Error (List UInt8) :=
  match m.run [] with
  | .ok (_, out) => .ok out
  | .error e => .error e

def runEncodeBits (m : EncodeBitsM Unit) : Except Error (List Bool) :=
  match m.run { bits := [], pos := 0 } with
  | .ok (_, st) => .ok st.bits
  | .error e => .error e

class ToInt (α : Type) where
  toIntVal : α → Int

instance : ToInt Int where toIntVal x := x
instance : ToInt Nat where toIntVal x := Int.ofNat x
instance : ToInt Bool where toIntVal b := if b then 1 else 0
instance : ToInt UInt8 where toIntVal x := Int.ofNat x.toNat
instance : ToInt UInt16 where toIntVal x := Int.ofNat x.toNat
instance : ToInt UInt32 where toIntVal x := Int.ofNat x.toNat
instance : ToInt UInt64 where toIntVal x := Int.ofNat x.toNat
instance : ToInt Int8 where toIntVal x := x.toInt
instance : ToInt Int16 where toIntVal x := x.toInt
instance : ToInt Int32 where toIntVal x := x.toInt
instance : ToInt Int64 where toIntVal x := x.toInt
instance {n : Nat} : ToInt (Fin n) where toIntVal x := Int.ofNat x.val

class FromInt (α : Type) where
  fromIntVal : Int → α

instance : FromInt Int where fromIntVal x := x
instance : FromInt Nat where fromIntVal x := x.toNat
instance : FromInt Bool where fromIntVal x := x != 0
instance : FromInt UInt8 where fromIntVal x := UInt8.ofNat (Int.emod x 256).toNat
instance : FromInt UInt16 where fromIntVal x := UInt16.ofNat (Int.emod x 65536).toNat
instance : FromInt UInt32 where fromIntVal x := UInt32.ofNat (Int.emod x 4294967296).toNat
instance : FromInt UInt64 where fromIntVal x := UInt64.ofNat (Int.emod x 18446744073709551616).toNat
instance : FromInt Int8 where fromIntVal x := Int8.ofInt x
instance : FromInt Int16 where fromIntVal x := Int16.ofInt x
instance : FromInt Int32 where fromIntVal x := Int32.ofInt x
instance : FromInt Int64 where fromIntVal x := Int64.ofInt x
instance {n : Nat} [NeZero n] : FromInt (Fin n) where
  fromIntVal x := Fin.ofNat n (Int.emod x (Int.ofNat n)).toNat

class ToFloat (α : Type) where
  toFloatVal : α → Float

instance : ToFloat Float where toFloatVal x := x
instance : ToFloat Float32 where toFloatVal x := x.toFloat
instance : ToFloat Int where toFloatVal x := Float.ofInt x

class FromFloat (α : Type) where
  fromFloatVal : Float → α

instance : FromFloat Float where fromFloatVal x := x
instance : FromFloat Float32 where fromFloatVal x := x.toFloat32

def maskBits (n : Int) (bits : Nat) : Int :=
  if bits == 0 then 0
  else Int.emod n (Int.ofNat (1 <<< bits))

def signExtend (n : Int) (bits : Nat) : Int :=
  if bits == 0 then 0
  else
    let m : Int := Int.ofNat (1 <<< bits)
    let u := Int.emod n m
    if u ≥ Int.ofNat (1 <<< (bits - 1)) then u - m else u

def intBitAnd (a b : Int) : Int := Int.ofNat (a.toNat &&& b.toNat)
def intBitOr (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)
def intBitXor (a b : Int) : Int := Int.ofNat (a.toNat ^^^ b.toNat)
def intShl (a b : Int) : Int := a * Int.ofNat (1 <<< b.toNat)
def intShr (a b : Int) : Int := Int.fdiv a (Int.ofNat (1 <<< b.toNat))
def intNextMultipleOf (a b : Int) : Int :=
  let r := Int.emod a b
  if r == 0 then a else a + (b - r)
def intDivCeil (a b : Int) : Int :=
  if a ≤ 0 then 0 else (a + b - 1) / b
def floatToInt (f : Float) : Int :=
  if f < 0.0 then -(Int.ofNat (-f).toUInt64.toNat) else Int.ofNat f.toUInt64.toNat

def sliceList {α : Type} (xs : List α) (start stop : Int) : List α :=
  (xs.drop start.toNat).take (stop.toNat - start.toNat)

def startsWith (bs prefix_ : List UInt8) : Bool :=
  prefix_.isPrefixOf bs

def anyNonZero (bs : List UInt8) : Bool :=
  bs.any (· != 0)

def anyMaskedNonZero (bs : List UInt8) (mask : UInt8) : Bool :=
  bs.any (fun b => (b &&& mask) != 0)

def withByteAt (bs : List UInt8) (idx : Int) (v : Int) : List UInt8 :=
  bs.set idx.toNat (FromInt.fromIntVal v)

def bytesOrd : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => bytesOrd as bs
    | o => o

def utf8Encode (s : String) : List UInt8 :=
  s.toUTF8.toList

def utf8Decode (bs : List UInt8) : Except Error String :=
  match String.fromUTF8? (ByteArray.mk bs.toArray) with
  | some s => .ok s
  | none => .error .invalidUtf8

def bitsToBytes (bits : List Bool) : List UInt8 :=
  let rec go : List Bool → List UInt8
    | [] => []
    | x :: xs =>
      let all := x :: xs
      let chunk := all.take 8
      let byte := (List.range chunk.length).foldl (fun acc i =>
        if chunk.getD i false then acc ||| (UInt8.ofNat (1 <<< (7 - i))) else acc) 0
      byte :: go (all.drop 8)
  termination_by l => l.length
  decreasing_by simp; omega
  go bits

def bytesToBits (bs : List UInt8) : List Bool :=
  bs.flatMap fun b =>
    (List.range 8).map fun i => ((b.toNat >>> (7 - i)) &&& 1) == 1

def writeBytes (bs : List UInt8) : EncodeBytesM Unit :=
  modify (· ++ bs)

def writeZeroBytes (n : Nat) : EncodeBytesM Unit :=
  modify (· ++ List.replicate n 0)

def readBytes (n : Nat) : BytesM (List UInt8) := do
  let input ← get
  if input.length < n then
    throw .notEnoughData
  set (input.drop n)
  pure (input.take n)

def readRestBytes : BytesM (List UInt8) := do
  let input ← get
  set ([] : List UInt8)
  pure input

def remainingBytes : BytesM Int := do
  pure (Int.ofNat (← get).length)

def subBytes {α : Type} (n : Nat) (m : BytesM α) : BytesM α := do
  let sub ← readBytes n
  match m.run sub with
  | .ok (v, _) => pure v
  | .error e => throw e

def captureBytes (m : EncodeBytesM Unit) : Except Error (List UInt8) :=
  runEncodeBytes m

def decodeFromBytes {α : Type} (buf : List UInt8) (m : BytesM α) : Except Error (α × Int) :=
  match m.run buf with
  | .ok (v, rest) => .ok (v, Int.ofNat (buf.length - rest.length))
  | .error e => .error e

def measureReadBytes {α : Type} (m : BytesM α) : BytesM (α × List UInt8) := do
  let before ← get
  let v ← m
  let after ← get
  pure (v, before.take (before.length - after.length))

def measureWriteBytes (m : EncodeBytesM Unit) : EncodeBytesM Int := do
  let before := (← get).length
  m
  let after := (← get).length
  pure (Int.ofNat (after - before))

def tryCommit {σ α : Type} (m : StateT σ (Except Error) (Bool × α)) : StateT σ (Except Error) (Bool × α) := do
  let saved ← get
  let (commit, v) ← m
  if !commit then
    set saved
  pure (commit, v)

def peekAndConsumeBytes {α : Type} (f : List UInt8 → Except Error (α × Int)) : BytesM α := do
  let rest ← get
  match f rest with
  | .ok (v, consumed) =>
    set (rest.drop consumed.toNat)
    pure v
  | .error e => throw e

def mapErr {σ α : Type} (expected : Error) (replacement : Error) (m : StateT σ (Except Error) α) : StateT σ (Except Error) α := fun s =>
  match m s with
  | .ok r => .ok r
  | .error e => if e == expected then .error replacement else .error e

def natToFixedBytes (raw : Nat) (width : Nat) (be : Bool) : List UInt8 :=
  let le := (List.range width).map fun i => UInt8.ofNat ((raw >>> (i * 8)) &&& 0xff)
  if be then le.reverse else le

def fixedBytesToNat (bs : List UInt8) (be : Bool) : Nat :=
  let le := if be then bs.reverse else bs
  (List.range le.length).foldl (fun acc i => acc ||| ((le.getD i 0).toNat <<< (i * 8))) 0

def writeFixedInt (n : Int) (width : Nat) (be : Bool) : EncodeBytesM Unit :=
  writeBytes (natToFixedBytes (maskBits n (width * 8)).toNat width be)

def readFixedInt (width : Nat) (signed : Bool) (be : Bool) : BytesM Int := do
  let bs ← readBytes width
  let raw := Int.ofNat (fixedBytesToNat bs be)
  pure (if signed then signExtend raw (width * 8) else raw)

def writeFixedBool (n : Int) (be : Bool) : EncodeBytesM Unit :=
  writeFixedInt n 1 be

def readFixedBool (be : Bool) : BytesM Bool := do
  let v ← readFixedInt 1 false be
  pure (v != 0)

def writeFixedF32 (f : Float) (be : Bool) : EncodeBytesM Unit :=
  writeBytes (natToFixedBytes f.toFloat32.toBits.toNat 4 be)

def readFixedF32 (be : Bool) : BytesM Float := do
  let bs ← readBytes 4
  pure (Float32.ofBits (UInt32.ofNat (fixedBytesToNat bs be))).toFloat

def writeFixedF64 (f : Float) (be : Bool) : EncodeBytesM Unit :=
  writeBytes (natToFixedBytes f.toBits.toNat 8 be)

def readFixedF64 (be : Bool) : BytesM Float := do
  let bs ← readBytes 8
  pure (Float.ofBits (UInt64.ofNat (fixedBytesToNat bs be)))

partial def writeVarint (n : Int) : EncodeBytesM Unit := do
  let mut v := n.toNat
  while v ≥ 0x80 do
    writeBytes [UInt8.ofNat ((v &&& 0x7f) ||| 0x80)]
    v := v >>> 7
  writeBytes [UInt8.ofNat (v &&& 0x7f)]

partial def readVarint : BytesM Int := do
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  repeat do
    if shift ≥ 64 then
      throw .integerOverflow
    let b ← readBytes 1
    let byte := (b.getD 0 0).toNat
    acc := acc ||| ((byte &&& 0x7f) <<< shift)
    if (byte &&& 0x80) == 0 then
      break
    shift := shift + 7
  pure (Int.ofNat acc)

def padBit (pos : Nat) : Bool :=
  ((0x2b >>> (7 - (pos % 8))) &&& 1) == 1

def writeBits (val : Int) (count : Nat) : EncodeBitsM Unit := do
  let raw := (maskBits val count).toNat
  let bits := (List.range count).map fun i => ((raw >>> (count - 1 - i)) &&& 1) == 1
  modify fun st => { bits := st.bits ++ bits, pos := st.pos + count }

def writeZeroBits (count : Nat) : EncodeBitsM Unit :=
  modify fun st => { bits := st.bits ++ List.replicate count false, pos := st.pos + count }

def writeBitPattern (pat : List Bool) (lh : Bool) : EncodeBitsM Unit := do
  let st ← get
  let bits := (List.range pat.length).map fun i =>
    let b := pat.getD i false
    if lh then b != padBit (st.pos + i) else b
  set (BitState.mk (st.bits ++ bits) (st.pos + pat.length))

def writeCsn1Padding (extra : Option Nat) : EncodeBitsM Unit := do
  let st ← get
  let count := match extra with
    | some n => n
    | none => (8 - (st.pos % 8)) % 8
  let bits := (List.range count).map fun i => padBit (st.pos + i)
  set (BitState.mk (st.bits ++ bits) (st.pos + count))

def readBits (count : Nat) : BitsM Int := do
  let st ← get
  if st.bits.length < count then
    throw .notEnoughData
  let chunk := st.bits.take count
  set (BitState.mk (st.bits.drop count) (st.pos + count))
  let raw := chunk.foldl (fun acc b => (acc <<< 1) ||| (if b then 1 else 0)) 0
  pure (Int.ofNat raw)

def skipBits (count : Nat) : BitsM Unit := do
  let st ← get
  if st.bits.length < count then
    throw .notEnoughData
  set (BitState.mk (st.bits.drop count) (st.pos + count))

def readRestBits : BitsM (List Bool) := do
  let st ← get
  set (BitState.mk [] (st.pos + st.bits.length))
  pure st.bits

def remainingBits : BitsM Int := do
  pure (Int.ofNat (← get).bits.length)

def subBits {α : Type} (n : Nat) (m : BitsM α) : BitsM α := do
  let st ← get
  if st.bits.length < n then
    throw .notEnoughData
  let sub : BitState := { bits := st.bits.take n, pos := st.pos }
  set (BitState.mk (st.bits.drop n) (st.pos + n))
  match m.run sub with
  | .ok (v, _) => pure v
  | .error e => throw e

def captureBits (m : EncodeBitsM Unit) : Except Error (List Bool) :=
  runEncodeBits m

def decodeFromBits {α : Type} (buf : List Bool) (m : BitsM α) : Except Error (α × Int) :=
  match m.run { bits := buf, pos := 0 } with
  | .ok (v, rest) => .ok (v, Int.ofNat (buf.length - rest.bits.length))
  | .error e => .error e

def measureReadBits {α : Type} (m : BitsM α) : BitsM (α × List Bool) := do
  let before ← get
  let v ← m
  let after ← get
  pure (v, before.bits.take (before.bits.length - after.bits.length))

def measureWriteBits (m : EncodeBitsM Unit) : EncodeBitsM Int := do
  let before := (← get).bits.length
  m
  let after := (← get).bits.length
  pure (Int.ofNat (after - before))

def peekAndConsumeBits {α : Type} (f : List Bool → Except Error (α × Int)) : BitsM α := do
  let st ← get
  match f st.bits with
  | .ok (v, consumed) =>
    set (BitState.mk (st.bits.drop consumed.toNat) (st.pos + consumed.toNat))
    pure v
  | .error e => throw e

def chooseBitPattern (patterns : List (List Bool × Bool)) : BitsM Int := do
  let st ← get
  let rec go (idx : Nat) : List (List Bool × Bool) → BitsM Int
    | [] => throw .noArmMatched
    | (pat, lh) :: rest =>
      if st.bits.length < pat.length then
        go (idx + 1) rest
      else
        let ok := (List.range pat.length).all fun i =>
          let got := st.bits.getD i false
          let expected := if lh then (pat.getD i false) != padBit (st.pos + i) else pat.getD i false
          got == expected
        if ok then do
          set (BitState.mk (st.bits.drop pat.length) (st.pos + pat.length))
          pure (Int.ofNat idx)
        else
          go (idx + 1) rest
  go 0 patterns

end Codec
"#;

/// Collect all `(TypeId, codec)` pairs reachable from the initial root `(id, codec)` set.
pub fn collect_reachable(
	elab: &Elaborator,
	roots: &[(TypeId, &'static str)],
) -> Result<(BTreeMap<(TypeId, &'static str), CodecIr>, BTreeSet<TypeId>)> {
	let rt = CodecRuntime::new(elab);
	let mut lowered: BTreeMap<(TypeId, &'static str), CodecIr> = BTreeMap::new();
	let mut extra_types: BTreeSet<TypeId> = BTreeSet::new();
	let mut queue: Vec<(TypeId, &'static str)> = Vec::new();
	for &(id, codec) in roots {
		let resolved = elab.resolve(id);
		if !elab.types.is_void(resolved) {
			queue.push((resolved, codec));
		}
	}
	while let Some((id, codec)) = queue.pop() {
		let id = elab.resolve(id);
		if elab.types.is_void(id) || lowered.contains_key(&(id, codec)) {
			continue;
		}
		if !rt.has_lowering(id, codec) {
			continue;
		}
		let ir = (*rt.lower(id, codec)?).clone();
		let mut calls = Vec::new();
		collect_block_calls(&ir.encode, &mut calls);
		collect_block_calls(&ir.decode, &mut calls);
		for (callees_ty, callees_codec) in calls {
			let resolved = elab.resolve(callees_ty);
			extra_types.insert(resolved);
			if !elab.types.is_void(resolved) && !lowered.contains_key(&(resolved, callees_codec)) {
				queue.push((resolved, callees_codec));
			}
		}
		lowered.insert((id, codec), ir);
	}
	Ok((lowered, extra_types))
}

/// Collect `CodecIr` for all types reachable from proof roots (`selection` / `totality`),
/// picking each type's natural wire codec when not explicitly requested.
pub fn collect_for_proofs(
	elab: &Elaborator,
	roots: &[TypeId],
	existing: &BTreeMap<(TypeId, &'static str), CodecIr>,
) -> Result<BTreeMap<TypeId, CodecIr>> {
	let rt = CodecRuntime::new(elab);
	let mut out: BTreeMap<TypeId, CodecIr> = BTreeMap::new();
	for (&(id, _), ir) in existing {
		out.entry(id).or_insert_with(|| ir.clone());
	}
	let mut visited: BTreeSet<TypeId> = BTreeSet::new();
	let mut queue: Vec<(TypeId, Option<&'static str>)> = roots
		.iter()
		.map(|&id| (elab.resolve(id), None))
		.collect();
	while let Some((id, hint)) = queue.pop() {
		let id = elab.resolve(id);
		if elab.types.is_void(id) || !visited.insert(id) {
			continue;
		}
		if let Some(ir) = out.get(&id) {
			let mut calls = Vec::new();
			collect_block_calls(&ir.encode, &mut calls);
			collect_block_calls(&ir.decode, &mut calls);
			for (child, codec) in calls {
				queue.push((elab.resolve(child), Some(codec)));
			}
			continue;
		}
		let codec = hint.filter(|c| rt.has_lowering(id, c)).or_else(|| {
			let TypeKind::Native(n) = &elab.types[id].kind else {
				return None;
			};
			let wire = crate::mir::domain::wire(elab.types, elab.reg, id)
				.unwrap_or(Wire::Bytes);
			let preferred = match wire {
				Wire::Bytes => "bytes",
				Wire::Bits => "bits",
			};
			if rt.has_lowering(id, preferred) {
				return Some(preferred);
			}
			elab.reg
				.codec_names_of(n)
				.into_iter()
				.find(|c| rt.has_lowering(id, c))
		});
		let Some(codec) = codec else {
			continue;
		};
		let ir = (*rt.lower(id, codec)?).clone();
		let mut calls = Vec::new();
		collect_block_calls(&ir.encode, &mut calls);
		collect_block_calls(&ir.decode, &mut calls);
		for (child, child_codec) in calls {
			queue.push((elab.resolve(child), Some(child_codec)));
		}
		out.insert(id, ir);
	}
	Ok(out)
}

fn collect_block_calls(blk: &Block, out: &mut Vec<(TypeId, &'static str)>) {
	struct CallCollector<'a>(&'a mut Vec<(TypeId, &'static str)>);
	impl IrVisitor for CallCollector<'_> {
		fn visit_op(&mut self, op: &Op) {
			if let Op::CallEncode { ty, codec, .. } | Op::CallDecode { ty, codec, .. } = op {
				self.0.push((*ty, *codec));
			}
			walk_op(self, op);
		}
	}
	blk.accept(&mut CallCollector(out));
}

fn block_needs_partial(blk: &Block) -> bool {
	struct PartialChecker(bool);
	impl IrVisitor for PartialChecker {
		fn visit_op(&mut self, op: &Op) {
			if self.0 {
				return;
			}
			if matches!(op, Op::While { .. } | Op::Loop { .. }) {
				self.0 = true;
				return;
			}
			walk_op(self, op);
		}
	}
	let mut c = PartialChecker(false);
	blk.accept(&mut c);
	c.0
}

pub struct LeanCodecEmitter<'a> {
	pub types: &'a TypeMap,
	pub reg: &'a Registry,
	pub elab: &'a Elaborator<'a>,
	pub names: &'a BTreeMap<TypeId, String>,
}

impl<'a> LeanCodecEmitter<'a> {
	pub(crate) fn ty_name(&self, id: TypeId) -> Result<String> {
		self.names
			.get(&id)
			.cloned()
			.or_else(|| self.names.get(&self.elab.resolve(id)).cloned())
			.ok_or_else(|| anyhow!("no Lean name for {}", self.types[id].name.readable_name()))
	}

	pub(crate) fn var_name(v: VarId) -> String {
		format!("v{}", v.0)
	}

	pub(crate) fn is_option_type(&self, id: TypeId) -> bool {
		let id = self.elab.resolve(id);
		matches!(
			&self.types[id].kind,
			TypeKind::Native(n)
				if matches!(
					n.specializer.as_ref().map(|(s, _)| s.as_str()),
					Some("option" | "optional")
				)
		)
	}

	pub(crate) fn is_empty_type(&self, id: TypeId) -> bool {
		let id = self.elab.resolve(id);
		self.types.is_void(id)
			|| matches!(
				&self.types[id].kind,
				TypeKind::Native(n)
					if matches!(
						n.specializer.as_ref().map(|(s, _)| s.as_str()),
						Some("spare" | "fixed")
					)
			)
	}

	fn is_protobuf_message(&self, id: TypeId) -> Option<&'a mir::NativeType> {
		let id = self.elab.resolve(id);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return None;
		};
		let is_pb = n.library.as_ref().map(|l| l.as_str()) == Some("protobuf")
			&& n.specializer.as_ref().map(|(s, _)| s.as_str()) == Some("message");
		is_pb.then_some(n)
	}

	fn proto_field_kind(native: &mir::NativeType, field: &Ident) -> Option<&'static str> {
		for item in &native.body {
			if item.name.as_ref() == Some(field) {
				return Some(match item.kind.as_str() {
					"field" => "required",
					"repeated" => "repeated",
					_ => "optional",
				});
			}
		}
		None
	}

	fn is_union_variant_void(&self, ty: TypeId, variant: &Ident) -> bool {
		let id = self.elab.resolve(ty);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return false;
		};
		if let Some((_, fty)) = n.fields.iter().find(|(f, _)| f == variant) {
			return self.types.is_void(fty.target);
		}
		// Protobuf enum known variants have no payload.
		n.library.as_ref().map(|l| l.as_str()) == Some("protobuf")
			&& n.specializer.as_ref().map(|(s, _)| s.as_str()) == Some("enum")
	}

	fn is_union_default_variant(&self, ty: TypeId, variant: &Ident) -> bool {
		let id = self.elab.resolve(ty);
		let TypeKind::Native(n) = &self.types[id].kind else {
			return false;
		};
		n.body
			.iter()
			.zip(n.fields.iter())
			.any(|(item, (f, _))| item.kind.as_str() == "default" && f == variant)
	}

	fn ir_type(&self, ty: &IrType) -> Result<String> {
		Ok(match ty {
			IrType::Unit => "Unit".to_owned(),
			IrType::Bool => "Bool".to_owned(),
			IrType::Int(_) => "Int".to_owned(),
			IrType::Float(_) => "Float".to_owned(),
			IrType::Bytes => "List UInt8".to_owned(),
			IrType::Bits => "List Bool".to_owned(),
			IrType::String => "String".to_owned(),
			IrType::Pds(id) => {
				if !id.is_valid() || self.is_empty_type(*id) {
					"Unit".to_owned()
				} else {
					self.ty_name(*id)?
				}
			}
			IrType::List(inner) => format!("List ({})", self.ir_type(inner)?),
			IrType::Option(inner) => format!("Option ({})", self.ir_type(inner)?),
			IrType::Tuple(elems) => {
				if elems.is_empty() {
					"Unit".to_owned()
				} else {
					let parts: Vec<String> = elems
						.iter()
						.map(|e| self.ir_type(e))
						.collect::<Result<_>>()?;
					format!("({})", parts.join(" × "))
				}
			}
		})
	}

	pub(crate) fn pds_value(v: &Value) -> Result<String> {
		Ok(match v {
			Value::Unsigned(n) => n.to_string(),
			Value::Signed(n) if *n >= 0 => n.to_string(),
			Value::Signed(n) => format!("({n})"),
			Value::Float(f) => format!("{f:?}"),
			Value::Bool(b) => b.to_string(),
			Value::String(s) => format!("{s:?}"),
			Value::Bytes(bs) => {
				let items: Vec<String> = bs.iter().map(|b| b.to_string()).collect();
				format!("[{}]", items.join(", "))
			}
			Value::UnionDescriminator(name) => format!(".{}", ident(name.as_str())),
			other => bail!("{other:?} is not modelled"),
		})
	}

	pub(crate) fn pds_const(&self, val: &ConstVal) -> Result<String> {
		Ok(match &val.kind {
			ConstKind::Literal(v) => Self::pds_value(v)?,
			ConstKind::Wrap(inner) => {
				let v = self.pds_const(inner)?;
				if val.ty.is_some_and(|ty| self.is_option_type(ty)) {
					format!("(Option.some ({v}))")
				} else {
					v
				}
			}
			ConstKind::Variant(name, payloads) => {
				let ty = val.ty.ok_or_else(|| anyhow!("untyped variant {name:?}"))?;
				let ty_name = self.ty_name(ty)?;
				if self.is_option_type(ty) && name.as_str() == "none" {
					return Ok("Option.none".to_owned());
				}
				let head = format!("{ty_name}.{}", ident(name.as_str()));
				if payloads.is_empty() {
					format!("({head})")
				} else {
					let parts: Vec<String> = payloads
						.iter()
						.map(|e| self.pds_const(e))
						.collect::<Result<_>>()?;
					format!("({head} {})", parts.join(" "))
				}
			}
			ConstKind::Record(fields) => {
				if fields.is_empty() && val.ty.is_none_or(|ty| self.is_empty_type(ty)) {
					return Ok("()".to_owned());
				}
				let ty = val.ty.ok_or_else(|| anyhow!("untyped record constant"))?;
				let ty_name = self.ty_name(ty)?;
				let parts: Vec<String> = fields
					.iter()
					.map(|(n, e)| Ok(format!("{} := {}", ident(n.as_str()), self.pds_const(e)?)))
					.collect::<Result<_>>()?;
				format!("({{ {} }} : {ty_name})", parts.join(", "))
			}
			ConstKind::List(items) => {
				let parts: Vec<String> = items
					.iter()
					.map(|e| self.pds_const(e))
					.collect::<Result<_>>()?;
				format!("[{}]", parts.join(", "))
			}
		})
	}

	fn int_lit(n: i128) -> String {
		if n < 0 {
			format!("({n} : Int)")
		} else {
			format!("({n} : Int)")
		}
	}

	fn emit_const(&self, c: &IrConst) -> Result<String> {
		Ok(match c {
			IrConst::Unit => "()".to_owned(),
			IrConst::Bool(b) => b.to_string(),
			IrConst::Int(n) => Self::int_lit(*n),
			IrConst::Float(f) => format!("({f:?} : Float)"),
			IrConst::Bytes(bs) => {
				let items: Vec<String> = bs.iter().map(|b| format!("{b}")).collect();
				format!("([{}] : List UInt8)", items.join(", "))
			}
			IrConst::Bits(bv) => {
				let items: Vec<String> = bv.iter().map(|b| b.to_string()).collect();
				format!("([{}] : List Bool)", items.join(", "))
			}
			IrConst::String(s) => format!("{s:?}"),
			IrConst::Discriminant(id) => format!(".{}", ident(id.as_str())),
			IrConst::Pds(e) => self.pds_const(e)?,
			IrConst::EmptyList(ty) => format!("([] : List ({}))", self.ir_type(ty)?),
			IrConst::None(ty) => format!("(Option.none : Option ({}))", self.ir_type(ty)?),
		})
	}

	fn emit_error(&self, err: &CodecError, cur_ty: TypeId) -> Result<String> {
		Ok(match err {
			CodecError::Runtime { name, fields, .. } => match *name {
				"NotEnoughData" => "Codec.Error.notEnoughData".to_owned(),
				"ExceedsFixedSize" => "Codec.Error.exceedsFixedSize".to_owned(),
				"InvalidLength" => "Codec.Error.invalidLength".to_owned(),
				"InvalidUtf8" => "Codec.Error.invalidUtf8".to_owned(),
				"NoArmMatched" => "Codec.Error.noArmMatched".to_owned(),
				"IntegerOverflow" => "Codec.Error.integerOverflow".to_owned(),
				"UnsortedSet" => "Codec.Error.unsortedSet".to_owned(),
				"DefaultEncoded" => "Codec.Error.defaultEncoded".to_owned(),
				"DuplicateMapKey" => "Codec.Error.duplicateMapKey".to_owned(),
				"InvalidPadding" => "Codec.Error.invalidPadding".to_owned(),
				"UnknownEnumValue" => {
					if let Some((_, val)) = fields.first() {
						format!(
							"(Codec.Error.unknownEnumValue ({}))",
							self.emit_expr(val, cur_ty)?
						)
					} else {
						"(Codec.Error.unknownEnumValue 0)".to_owned()
					}
				}
				other => format!("(Codec.Error.other {other:?})"),
			},
			CodecError::Thrown { ty, .. } => {
				let name = self.types[*ty].name.readable_name();
				format!("(Codec.Error.thrown {name:?})")
			}
			CodecError::VirtualFieldMismatch { field, .. } => {
				format!("(Codec.Error.virtualFieldMismatch {:?})", field.as_str())
			}
			CodecError::Message(msg) => format!("(Codec.Error.other {msg:?})"),
		})
	}

	fn runtime_err_ctor(name: &str) -> String {
		match name {
			"NotEnoughData" => "Codec.Error.notEnoughData".to_owned(),
			"ExceedsFixedSize" => "Codec.Error.exceedsFixedSize".to_owned(),
			"InvalidLength" => "Codec.Error.invalidLength".to_owned(),
			"InvalidUtf8" => "Codec.Error.invalidUtf8".to_owned(),
			"NoArmMatched" => "Codec.Error.noArmMatched".to_owned(),
			"IntegerOverflow" => "Codec.Error.integerOverflow".to_owned(),
			"UnsortedSet" => "Codec.Error.unsortedSet".to_owned(),
			"DefaultEncoded" => "Codec.Error.defaultEncoded".to_owned(),
			"DuplicateMapKey" => "Codec.Error.duplicateMapKey".to_owned(),
			"InvalidPadding" => "Codec.Error.invalidPadding".to_owned(),
			other => format!("(Codec.Error.other {other:?})"),
		}
	}

	fn emit_pattern(&self, pat: &IrPattern, scrutinee_ty: Option<TypeId>) -> Result<String> {
		Ok(match pat {
			IrPattern::Wildcard => "_".to_owned(),
			IrPattern::Bind(v, _) => Self::var_name(*v),
			IrPattern::At(v, _, inner) => {
				format!("{}@({})", Self::var_name(*v), self.emit_pattern(inner, scrutinee_ty)?)
			}
			IrPattern::Const(c) => match c {
				IrConst::Bool(b) => b.to_string(),
				IrConst::Int(n) => {
					if *n < 0 {
						format!("({n})")
					} else {
						n.to_string()
					}
				}
				IrConst::Pds(e) => self.pds_const(e)?,
				other => self.emit_const(other)?,
			},
			IrPattern::Lit(_) => bail!("non-literal IrPattern::Lit must be lowered as if-chain"),
			IrPattern::Wrap(inner) => {
				if scrutinee_ty.is_some_and(|t| self.is_option_type(t)) {
					format!("Option.some ({})", self.emit_pattern(inner, None)?)
				} else {
					self.emit_pattern(inner, None)?
				}
			}
			IrPattern::Some(inner) => format!("Option.some ({})", self.emit_pattern(inner, None)?),
			IrPattern::None => "Option.none".to_owned(),
			IrPattern::Variant { name, payloads } => {
				if scrutinee_ty.is_some_and(|t| self.is_option_type(t)) && name.as_str() == "none" {
					return Ok("Option.none".to_owned());
				}
				let head = format!(".{}", ident(name.as_str()));
				if payloads.is_empty() {
					// If the Lean inductive constructor actually carries a payload, add wildcard `_`s.
					let extra = match scrutinee_ty {
						Some(t) if self.is_union_default_variant(t, name) => {
							if self.is_union_variant_void(t, name) {
								" _"
							} else {
								" _ _"
							}
						}
						Some(t) if !self.is_union_variant_void(t, name) => " _",
						_ => "",
					};
					format!("{head}{extra}")
				} else {
					let mut parts = Vec::with_capacity(payloads.len());
					for p in payloads {
						let s = self.emit_pattern(p, None)?;
						if s.contains(' ') {
							parts.push(format!("({s})"));
						} else {
							parts.push(s);
						}
					}
					format!("{head} {}", parts.join(" "))
				}
			}
			IrPattern::Record { fields } => {
				let mut parts = Vec::with_capacity(fields.len());
				for (n, p) in fields {
					parts.push(format!(
						"{} := {}",
						ident(n.as_str()),
						self.emit_pattern(p, None)?
					));
				}
				format!("{{ {}, .. }}", parts.join(", "))
			}
		})
	}

	fn emit_expr(&self, expr: &IrExpr, cur_ty: TypeId) -> Result<String> {
		Ok(match expr {
			IrExpr::Var(v) => Self::var_name(*v),
			IrExpr::SelfVal => "self".to_owned(),
			IrExpr::Param(p) => ident(p.as_str()),
			IrExpr::Const(c) => self.emit_const(c)?,

			IrExpr::Construct { ty, kind } => self.emit_construct(*ty, kind, cur_ty)?,
			IrExpr::RecordField { base, field } => {
				format!("({}).{}", self.emit_expr(base, cur_ty)?, ident(field.as_str()))
			}
			IrExpr::OptRecordField { base, field } => {
				let b = self.emit_expr(base, cur_ty)?;
				let f = ident(field.as_str());
				if let Some(native) = self.is_protobuf_message(cur_ty) {
					match Self::proto_field_kind(native, field) {
						Some("required") => format!("(Option.some ({b}).{f})"),
						Some("repeated") => {
							format!("(if ({b}).{f}.isEmpty then Option.none else Option.some ({b}).{f})")
						}
						_ => format!("({b}).{f}"),
					}
				} else {
					format!("({b}).{f}")
				}
			}
			IrExpr::Unwrap(inner) => self.emit_expr(inner, cur_ty)?,

			IrExpr::AsInt(inner) => {
				format!("(Codec.ToInt.toIntVal ({}))", self.emit_expr(inner, cur_ty)?)
			}
			IrExpr::AsFloat(inner) => {
				format!(
					"(Codec.ToFloat.toFloatVal ({}))",
					self.emit_expr(inner, cur_ty)?
				)
			}
			IrExpr::AsBool(inner) => {
				format!("(Codec.ToInt.toIntVal ({}) != 0)", self.emit_expr(inner, cur_ty)?)
			}
			IrExpr::AsBytes(inner) => self.emit_expr(inner, cur_ty)?,
			IrExpr::AsString(inner) => self.emit_expr(inner, cur_ty)?,
			IrExpr::AsList(inner) => self.emit_expr(inner, cur_ty)?,
			IrExpr::Number { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				format!(
					"(Codec.FromInt.fromIntVal ({}) : {ty_name})",
					self.emit_expr(val, cur_ty)?
				)
			}
			IrExpr::FloatVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				format!(
					"(Codec.FromFloat.fromFloatVal ({}) : {ty_name})",
					self.emit_expr(val, cur_ty)?
				)
			}
			IrExpr::BoolVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				format!("(({}) : {ty_name})", self.emit_expr(val, cur_ty)?)
			}
			IrExpr::BytesVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				format!("(({}) : {ty_name})", self.emit_expr(val, cur_ty)?)
			}
			IrExpr::StringVal { ty, val } => {
				let ty_name = self.ty_name(*ty)?;
				format!("(({}) : {ty_name})", self.emit_expr(val, cur_ty)?)
			}
			IrExpr::Coerce { val, ty } => {
				let target = self.elab.resolve(*ty);
				let ty_name = self.ty_name(*ty)?;
				if scalar_of(self.types, target).is_some_and(|s| s.is_number() || s == Scalar::Bool) {
					format!(
						"(Codec.FromInt.fromIntVal (Codec.ToInt.toIntVal ({})) : {ty_name})",
						self.emit_expr(val, cur_ty)?
					)
				} else {
					self.emit_expr(val, cur_ty)?
				}
			}

			IrExpr::IntBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs, cur_ty)?;
				let b = self.emit_expr(rhs, cur_ty)?;
				match op {
					IntBinOp::Add => format!("({a} + {b})"),
					IntBinOp::Sub => format!("({a} - {b})"),
					IntBinOp::Mul => format!("({a} * {b})"),
					IntBinOp::Div => format!("({a} / {b})"),
					IntBinOp::Rem => format!("(Int.emod {a} {b})"),
					IntBinOp::BitAnd => format!("(Codec.intBitAnd {a} {b})"),
					IntBinOp::BitOr => format!("(Codec.intBitOr {a} {b})"),
					IntBinOp::BitXor => format!("(Codec.intBitXor {a} {b})"),
					IntBinOp::Shl => format!("(Codec.intShl {a} {b})"),
					IntBinOp::Shr => format!("(Codec.intShr {a} {b})"),
					IntBinOp::NextMultipleOf => format!("(Codec.intNextMultipleOf {a} {b})"),
					IntBinOp::DivCeil => format!("(Codec.intDivCeil {a} {b})"),
				}
			}
			IrExpr::IntNeg(e) => format!("(-({}))", self.emit_expr(e, cur_ty)?),
			IrExpr::MaskBits { val, bits } => {
				format!("(Codec.maskBits ({}) {bits})", self.emit_expr(val, cur_ty)?)
			}
			IrExpr::SignExtend { val, bits } => {
				format!(
					"(Codec.signExtend ({}) {bits})",
					self.emit_expr(val, cur_ty)?
				)
			}
			IrExpr::WrapScalar { val, scalar } => {
				let v = self.emit_expr(val, cur_ty)?;
				match crate::specializer::eval::width(*scalar) {
					Some(bits) if crate::specializer::eval::signed(*scalar) => {
						format!("(Codec.signExtend ({v}) {bits})")
					}
					Some(bits) => format!("(Codec.maskBits ({v}) {bits})"),
					None => v,
				}
			}
			IrExpr::FloatToInt(e) => {
				format!("(Codec.floatToInt ({}))", self.emit_expr(e, cur_ty)?)
			}
			IrExpr::IntToFloat(e) => {
				format!("(Float.ofInt ({}))", self.emit_expr(e, cur_ty)?)
			}
			IrExpr::FloatBin { op, lhs, rhs } => {
				let a = self.emit_expr(lhs, cur_ty)?;
				let b = self.emit_expr(rhs, cur_ty)?;
				let sym = match op {
					crate::ast::BinOp::Add => "+",
					crate::ast::BinOp::Sub => "-",
					crate::ast::BinOp::Mul => "*",
					crate::ast::BinOp::Div => "/",
					other => bail!("unsupported float binop {other:?}"),
				};
				format!("({a} {sym} {b})")
			}

			IrExpr::IntCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs, cur_ty)?;
				let b = self.emit_expr(rhs, cur_ty)?;
				match op {
					CmpOp::Eq => format!("({a} == {b})"),
					CmpOp::Ne => format!("({a} != {b})"),
					CmpOp::Lt => format!("(decide ({a} < {b}))"),
					CmpOp::Le => format!("(decide ({a} ≤ {b}))"),
					CmpOp::Gt => format!("(decide ({a} > {b}))"),
					CmpOp::Ge => format!("(decide ({a} ≥ {b}))"),
				}
			}
			IrExpr::FloatCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs, cur_ty)?;
				let b = self.emit_expr(rhs, cur_ty)?;
				let sym = match op {
					CmpOp::Eq => "==",
					CmpOp::Ne => "!=",
					CmpOp::Lt => "<",
					CmpOp::Le => "<=",
					CmpOp::Gt => ">",
					CmpOp::Ge => ">=",
				};
				format!("({a} {sym} {b})")
			}
			IrExpr::Eq(lhs, rhs) => {
				format!(
					"(({}) == ({}))",
					self.emit_expr(lhs, cur_ty)?,
					self.emit_expr(rhs, cur_ty)?
				)
			}
			IrExpr::And(lhs, rhs) => {
				format!(
					"(({}) && ({}))",
					self.emit_expr(lhs, cur_ty)?,
					self.emit_expr(rhs, cur_ty)?
				)
			}
			IrExpr::Or(lhs, rhs) => {
				format!(
					"(({}) || ({}))",
					self.emit_expr(lhs, cur_ty)?,
					self.emit_expr(rhs, cur_ty)?
				)
			}
			IrExpr::Not(e) => format!("(!({}))", self.emit_expr(e, cur_ty)?),
			IrExpr::Cond {
				cond,
				then_val,
				else_val,
			} => format!(
				"(if ({}) then ({}) else ({}))",
				self.emit_expr(cond, cur_ty)?,
				self.emit_expr(then_val, cur_ty)?,
				self.emit_expr(else_val, cur_ty)?
			),
			IrExpr::MatchExpr { scrutinee, arms } => {
				let scr = self.emit_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee.as_ref(), IrExpr::SelfVal).then_some(cur_ty);
				if arms.iter().any(|(p, _)| matches!(p, IrPattern::Lit(_))) {
					// Lower as nested if-else chain for expression patterns.
					let mut acc = "default".to_owned();
					for (pat, rhs) in arms.iter().rev() {
						let r = self.emit_expr(rhs, cur_ty)?;
						acc = match pat {
							IrPattern::Wildcard => r,
							IrPattern::Lit(e) => {
								format!("(if ({scr}) == ({}) then ({r}) else ({acc}))", self.emit_expr(e, cur_ty)?)
							}
							IrPattern::Const(c) => {
								format!("(if ({scr}) == ({}) then ({r}) else ({acc}))", self.emit_const(c)?)
							}
							p => format!(
								"(match ({scr}) with | {} => ({r}) | _ => ({acc}))",
								self.emit_pattern(p, scr_ty)?
							),
						};
					}
					acc
				} else {
					let mut parts = Vec::with_capacity(arms.len());
					for (pat, rhs) in arms {
						parts.push(format!(
							"| {} => ({})",
							self.emit_pattern(pat, scr_ty)?,
							self.emit_expr(rhs, cur_ty)?
						));
					}
					format!("(match ({scr}) with {})", parts.join(" "))
				}
			}
			IrExpr::LetExpr { var, val, body, .. } => {
				format!(
					"(let {} := ({}); ({}))",
					Self::var_name(*var),
					self.emit_expr(val, cur_ty)?,
					self.emit_expr(body, cur_ty)?
				)
			}

			IrExpr::Len(e) => format!("(Int.ofNat ({}).length)", self.emit_expr(e, cur_ty)?),
			IrExpr::Index { target, index } => {
				format!(
					"(Codec.ToInt.toIntVal (({}).getD ({}).toNat 0))",
					self.emit_expr(target, cur_ty)?,
					self.emit_expr(index, cur_ty)?
				)
			}
			IrExpr::Slice { target, start, end } => {
				format!(
					"(Codec.sliceList ({}) ({}) ({}))",
					self.emit_expr(target, cur_ty)?,
					self.emit_expr(start, cur_ty)?,
					self.emit_expr(end, cur_ty)?
				)
			}
			IrExpr::Concat(a, b) => {
				format!(
					"(({}) ++ ({}))",
					self.emit_expr(a, cur_ty)?,
					self.emit_expr(b, cur_ty)?
				)
			}
			IrExpr::StartsWith { bytes, prefix } => {
				format!(
					"(Codec.startsWith ({}) ({}))",
					self.emit_expr(bytes, cur_ty)?,
					self.emit_expr(prefix, cur_ty)?
				)
			}
			IrExpr::AnyNonZero(bytes) => {
				format!("(Codec.anyNonZero ({}))", self.emit_expr(bytes, cur_ty)?)
			}
			IrExpr::AnyMaskedNonZero { bytes, mask } => {
				format!(
					"(Codec.anyMaskedNonZero ({}) {mask})",
					self.emit_expr(bytes, cur_ty)?
				)
			}
			IrExpr::WithByteAt { bytes, index, val } => {
				format!(
					"(Codec.withByteAt ({}) ({}) ({}))",
					self.emit_expr(bytes, cur_ty)?,
					self.emit_expr(index, cur_ty)?,
					self.emit_expr(val, cur_ty)?
				)
			}
			IrExpr::BytesCmp { op, lhs, rhs } => {
				let a = self.emit_expr(lhs, cur_ty)?;
				let b = self.emit_expr(rhs, cur_ty)?;
				match op {
					CmpOp::Eq => format!("(Codec.bytesOrd ({a}) ({b}) == .eq)"),
					CmpOp::Ne => format!("(Codec.bytesOrd ({a}) ({b}) != .eq)"),
					CmpOp::Lt => format!("(Codec.bytesOrd ({a}) ({b}) == .lt)"),
					CmpOp::Le => format!("(Codec.bytesOrd ({a}) ({b}) != .gt)"),
					CmpOp::Gt => format!("(Codec.bytesOrd ({a}) ({b}) == .gt)"),
					CmpOp::Ge => format!("(Codec.bytesOrd ({a}) ({b}) != .lt)"),
				}
			}
			IrExpr::ZeroBytes(len) => {
				format!(
					"(List.replicate ({}).toNat (0 : UInt8))",
					self.emit_expr(len, cur_ty)?
				)
			}
			IrExpr::MakeList { items, .. } => {
				let parts: Vec<String> = items
					.iter()
					.map(|e| self.emit_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				format!("[{}]", parts.join(", "))
			}
			IrExpr::ListPush { list, item } => {
				format!(
					"(({}) ++ [{}])",
					self.emit_expr(list, cur_ty)?,
					self.emit_expr(item, cur_ty)?
				)
			}
			IrExpr::ListContains { list, item } => {
				format!(
					"(({}).contains ({}))",
					self.emit_expr(list, cur_ty)?,
					self.emit_expr(item, cur_ty)?
				)
			}
			IrExpr::Tuple(items) => {
				let parts: Vec<String> = items
					.iter()
					.map(|e| self.emit_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				format!("({})", parts.join(", "))
			}
			IrExpr::TupleGet { tuple, index } => {
				let mut expr = format!("({})", self.emit_expr(tuple, cur_ty)?);
				// Lean right-associative nested Prod `(a, (b, c))` projections:
				// index 0 -> `.1`, index 1 -> `.2` (for 2-tuple) or `.2.1` (for 3-tuple).
				// Wait: `(a, b, c)` in Lean is `(a, (b, c))`, so index `k` in a tuple is:
				// `k` times `.2` followed by `.1` unless it's the last element.
				// For 2-tuples (all our core ops: DecodeFrom, MeasureRead, PeekAndConsume, MapP):
				// index 0 -> `.1`, index 1 -> `.2`!
				if *index == 0 {
					expr.push_str(".1");
				} else if *index == 1 {
					expr.push_str(".2");
				} else {
					for _ in 0..*index {
						expr.push_str(".2");
					}
				}
				expr
			}
			IrExpr::Some(e) => format!("(Option.some ({}))", self.emit_expr(e, cur_ty)?),
			IrExpr::IsSome(e) => format!("(({}).isSome)", self.emit_expr(e, cur_ty)?),
			IrExpr::UnwrapOr { opt, default } => {
				format!(
					"(({}).getD ({}))",
					self.emit_expr(opt, cur_ty)?,
					self.emit_expr(default, cur_ty)?
				)
			}
			IrExpr::Utf8Encode(e) => format!("(Codec.utf8Encode ({}))", self.emit_expr(e, cur_ty)?),
			IrExpr::BitsToBytes(e) => {
				format!("(Codec.bitsToBytes ({}))", self.emit_expr(e, cur_ty)?)
			}
			IrExpr::BytesToBits(e) => {
				format!("(Codec.bytesToBits ({}))", self.emit_expr(e, cur_ty)?)
			}
			IrExpr::VirtualCall { body, .. } => self.emit_expr(body, cur_ty)?,
			IrExpr::PdsList(e) => self.emit_expr(e, cur_ty)?,
		})
	}

	fn emit_construct(
		&self,
		ty: TypeId,
		kind: &ConstructKind,
		cur_ty: TypeId,
	) -> Result<String> {
		Ok(match kind {
			ConstructKind::Literal(e) => self.emit_expr(e, cur_ty)?,
			ConstructKind::Wrap(inner) => {
				let v = self.emit_expr(inner, cur_ty)?;
				if self.is_option_type(ty) {
					format!("(Option.some ({v}) : {})", self.ty_name(ty)?)
				} else {
					v
				}
			}
			ConstructKind::Variant(name, payloads) => {
				let ty_name = self.ty_name(ty)?;
				if self.is_option_type(ty) && name.as_str() == "none" {
					return Ok(format!("(Option.none : {ty_name})"));
				}
				let head = format!("{ty_name}.{}", ident(name.as_str()));
				if payloads.is_empty() {
					head
				} else {
					let parts: Vec<String> = payloads
						.iter()
						.map(|e| Ok(format!("({})", self.emit_expr(e, cur_ty)?)))
						.collect::<Result<_>>()?;
					format!("({head} {})", parts.join(" "))
				}
			}
			ConstructKind::Record(fields) => {
				if fields.is_empty() && self.is_empty_type(ty) {
					return Ok("()".to_owned());
				}
				let ty_name = self.ty_name(ty)?;
				let mut parts = Vec::with_capacity(fields.len());
				for (n, e) in fields {
					parts.push(format!(
						"{} := {}",
						ident(n.as_str()),
						self.emit_expr(e, cur_ty)?
					));
				}
				format!("({{ {} }} : {ty_name})", parts.join(", "))
			}
			ConstructKind::SparseRecord(fields) => {
				let ty_name = self.ty_name(ty)?;
				let pb = self.is_protobuf_message(ty);
				let mut parts = Vec::with_capacity(fields.len());
				for (n, opt_e) in fields {
					let e = self.emit_expr(opt_e, cur_ty)?;
					let val = match pb.and_then(|native| Self::proto_field_kind(native, n)) {
						Some("required") => format!("({e}).get!"),
						Some("repeated") => format!("({e}).getD []"),
						_ => e,
					};
					parts.push(format!("{} := {val}", ident(n.as_str())));
				}
				format!("({{ {} }} : {ty_name})", parts.join(", "))
			}
			ConstructKind::List(items) => {
				let parts: Vec<String> = items
					.iter()
					.map(|e| self.emit_expr(e, cur_ty))
					.collect::<Result<_>>()?;
				format!("[{}]", parts.join(", "))
			}
			ConstructKind::ListExpr(e) => self.emit_expr(e, cur_ty)?,
		})
	}

	fn emit_pattern_lit(pat: &BitPattern) -> String {
		let bits: Vec<&str> = pat
			.bits
			.iter()
			.map(|b| if b { "true" } else { "false" })
			.collect();
		format!("([{}], {})", bits.join(", "), pat.lh)
	}

	fn indent(level: usize) -> String {
		"  ".repeat(level)
	}

	fn emit_block_lines(
		&self,
		blk: &Block,
		cur_ty: TypeId,
		wire: Wire,
		level: usize,
		lines: &mut Vec<String>,
	) -> Result<()> {
		let pad = Self::indent(level);
		let mut terminated = false;
		for stmt in &blk.stmts {
			match stmt {
				Stmt::Let { var, op, .. } => {
					let v = Self::var_name(*var);
					match op {
						Op::Eval(e) => {
							lines.push(format!("{pad}let {v} := {}", self.emit_expr(e, cur_ty)?));
						}
						other => {
							let rhs = self.emit_op_expr(other, cur_ty, wire, level)?;
							lines.push(format!("{pad}let {v} ← {rhs}"));
						}
					}
				}
				Stmt::LetMut { var, ty, init, .. } => {
					let v = Self::var_name(*var);
					let t = self.ir_type(ty)?;
					lines.push(format!(
						"{pad}let mut {v} : {t} := {}",
						self.emit_expr(init, cur_ty)?
					));
				}
				Stmt::Assign { var, val } => {
					let v = Self::var_name(*var);
					lines.push(format!("{pad}{v} := {}", self.emit_expr(val, cur_ty)?));
				}
				Stmt::Do(op) => {
					if matches!(op, Op::Eval(IrExpr::Const(IrConst::Unit))) {
						continue;
					}
					if matches!(op, Op::Fail(_)) {
						terminated = true;
					}
					self.emit_op_stmt(op, cur_ty, wire, level, lines)?;
				}
				Stmt::Break(_) => {
					lines.push(format!("{pad}break"));
					terminated = true;
				}
				Stmt::Continue => {
					lines.push(format!("{pad}continue"));
					terminated = true;
				}
			}
		}
		if !terminated {
			if matches!(blk.ret, IrExpr::Const(IrConst::Unit)) && !lines.is_empty() {
				lines.push(format!("{pad}pure ()"));
			} else {
				lines.push(format!("{pad}pure ({})", self.emit_expr(&blk.ret, cur_ty)?));
			}
		}
		Ok(())
	}

	fn emit_op_stmt(
		&self,
		op: &Op,
		cur_ty: TypeId,
		wire: Wire,
		level: usize,
		lines: &mut Vec<String>,
	) -> Result<()> {
		let pad = Self::indent(level);
		match op {
			Op::Guard { cond, err } => {
				lines.push(format!(
					"{pad}if !({}) then",
					self.emit_expr(cond, cur_ty)?
				));
				lines.push(format!(
					"{}throw {}",
					Self::indent(level + 1),
					self.emit_error(err, cur_ty)?
				));
			}
			Op::Fail(err) => {
				lines.push(format!("{pad}throw {}", self.emit_error(err, cur_ty)?));
			}
			Op::NoteSkip(_) => {}
			Op::WithContext { body, .. } => {
				self.emit_block_lines(body, cur_ty, wire, level, lines)?;
			}
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(true)),
				then_blk,
				..
			} => {
				self.emit_block_lines(then_blk, cur_ty, wire, level, lines)?;
			}
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(false)),
				else_blk,
				..
			} => {
				self.emit_block_lines(else_blk, cur_ty, wire, level, lines)?;
			}
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => {
				lines.push(format!("{pad}if ({}) then", self.emit_expr(cond, cur_ty)?));
				self.emit_block_lines(then_blk, cur_ty, wire, level + 1, lines)?;
				if !else_blk.stmts.is_empty()
					|| !matches!(else_blk.ret, IrExpr::Const(IrConst::Unit))
				{
					lines.push(format!("{pad}else"));
					self.emit_block_lines(else_blk, cur_ty, wire, level + 1, lines)?;
				}
			}
			Op::ForEach {
				list,
				item,
				index,
				body,
				..
			} => {
				let idx = Self::var_name(*index);
				let it = Self::var_name(*item);
				lines.push(format!("{pad}let mut {idx} : Int := 0"));
				lines.push(format!("{pad}for {it} in ({}) do", self.emit_expr(list, cur_ty)?));
				self.emit_block_lines(body, cur_ty, wire, level + 1, lines)?;
				lines.push(format!("{}{idx} := {idx} + 1", Self::indent(level + 1)));
			}
			Op::Repeat { count, index, body } => {
				let idx = Self::var_name(*index);
				lines.push(format!(
					"{pad}for {idx}_n in List.range ({}).toNat do",
					self.emit_expr(count, cur_ty)?
				));
				lines.push(format!(
					"{}let {idx} : Int := Int.ofNat {idx}_n",
					Self::indent(level + 1)
				));
				self.emit_block_lines(body, cur_ty, wire, level + 1, lines)?;
			}
			Op::While { cond, body } => {
				lines.push(format!("{pad}while ({}) do", self.emit_expr(cond, cur_ty)?));
				self.emit_block_lines(body, cur_ty, wire, level + 1, lines)?;
			}
			Op::Loop { body } => {
				lines.push(format!("{pad}repeat do"));
				self.emit_block_lines(body, cur_ty, wire, level + 1, lines)?;
			}
			Op::Match { scrutinee, arms } => {
				let scr = self.emit_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee, IrExpr::SelfVal).then_some(cur_ty);
				lines.push(format!("{pad}match ({scr}) with"));
				for (pat, blk) in arms {
					lines.push(format!("{pad}| {} =>", self.emit_pattern(pat, scr_ty)?));
					self.emit_block_lines(blk, cur_ty, wire, level + 1, lines)?;
				}
			}
			other => {
				let expr = self.emit_op_expr(other, cur_ty, wire, level)?;
				// Statement-level non-unit operations need `discard` or `let _ ←` in Lean 4.
				match other {
					Op::ReadBytes(_)
					| Op::ReadRestBytes
					| Op::ReadFixed { .. }
					| Op::Utf8Decode(_)
					| Op::ReadBits(_)
					| Op::ReadRestBits
					| Op::ChooseBitPattern { .. }
					| Op::CallDecode { .. }
					| Op::Remaining
					| Op::MeasureRead { .. }
					| Op::MeasureWriteLen { .. }
					| Op::CaptureEncode { .. }
					| Op::DecodeFrom { .. }
					| Op::TryCommit { .. }
					| Op::PeekAndConsume { .. } => {
						lines.push(format!("{pad}let _ ← {expr}"));
					}
					_ => {
						lines.push(format!("{pad}{expr}"));
					}
				}
			}
		}
		Ok(())
	}

	fn emit_nested_do(
		&self,
		blk: &Block,
		cur_ty: TypeId,
		wire: Wire,
		level: usize,
	) -> Result<String> {
		let mut sub = Vec::new();
		self.emit_block_lines(blk, cur_ty, wire, level + 1, &mut sub)?;
		Ok(format!("(do\n{})", sub.join("\n")))
	}

	fn emit_op_expr(&self, op: &Op, cur_ty: TypeId, wire: Wire, level: usize) -> Result<String> {
		Ok(match op {
			Op::Eval(e) => format!("pure ({})", self.emit_expr(e, cur_ty)?),
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(true)),
				then_blk,
				..
			} => self.emit_nested_do(then_blk, cur_ty, wire, level)?,
			Op::If {
				cond: IrExpr::Const(IrConst::Bool(false)),
				else_blk,
				..
			} => self.emit_nested_do(else_blk, cur_ty, wire, level)?,
			Op::If {
				cond,
				then_blk,
				else_blk,
			} => format!(
				"(if ({}) then {} else {})",
				self.emit_expr(cond, cur_ty)?,
				self.emit_nested_do(then_blk, cur_ty, wire, level)?,
				self.emit_nested_do(else_blk, cur_ty, wire, level)?
			),
			Op::Match { scrutinee, arms } => {
				let scr = self.emit_expr(scrutinee, cur_ty)?;
				let scr_ty = matches!(scrutinee, IrExpr::SelfVal).then_some(cur_ty);
				let pad = Self::indent(level + 1);
				let mut out = format!("(match ({scr}) with");
				for (pat, blk) in arms {
					let body = self.emit_nested_do(blk, cur_ty, wire, level + 1)?;
					out.push_str(&format!("\n{pad}| {} => {body}", self.emit_pattern(pat, scr_ty)?));
				}
				out.push(')');
				out
			}
			Op::Fail(err) => format!("throw {}", self.emit_error(err, cur_ty)?),
			Op::Guard { cond, err } => format!(
				"(if !({}) then throw {} else pure ())",
				self.emit_expr(cond, cur_ty)?,
				self.emit_error(err, cur_ty)?
			),
			Op::MapErr {
				body,
				match_runtime,
				new_err,
			} => format!(
				"Codec.mapErr {} {} {}",
				Self::runtime_err_ctor(match_runtime),
				self.emit_error(new_err, cur_ty)?,
				self.emit_nested_do(body, cur_ty, wire, level)?
			),
			Op::WithContext { body, .. } => self.emit_nested_do(body, cur_ty, wire, level)?,
			Op::NoteSkip(_) => "pure ()".to_owned(),

			Op::CallEncode {
				ty,
				codec,
				val,
				args,
			} => {
				let target = self.elab.resolve(*ty);
				if self.types.is_void(target) {
					return Ok("pure ()".to_owned());
				}
				let ty_name = self.ty_name(target)?;
				let mut parts = vec![format!("{ty_name}.encode_{codec}_m")];
				for (param, _) in &self.types[target].params {
					let arg = args
						.iter()
						.find(|(n, _)| n == param)
						.map(|(_, e)| e)
						.ok_or_else(|| {
							anyhow!(
								"call to {ty_name}.encode_{codec}_m missing param {:?}",
								param
							)
						})?;
					parts.push(format!("({})", self.emit_expr(arg, cur_ty)?));
				}
				parts.push(format!("({})", self.emit_expr(val, cur_ty)?));
				parts.join(" ")
			}
			Op::CallDecode {
				ty, codec, args, ..
			} => {
				let target = self.elab.resolve(*ty);
				if self.types.is_void(target) {
					return Ok("pure ()".to_owned());
				}
				let ty_name = self.ty_name(target)?;
				let mut parts = vec![format!("{ty_name}.decode_{codec}")];
				for (param, _) in &self.types[target].params {
					let arg = args
						.iter()
						.find(|(n, _)| n == param)
						.map(|(_, e)| e)
						.ok_or_else(|| {
							anyhow!("call to {ty_name}.decode_{codec} missing param {:?}", param)
						})?;
					parts.push(format!("({})", self.emit_expr(arg, cur_ty)?));
				}
				parts.join(" ")
			}

			Op::Remaining => match wire {
				Wire::Bytes => "Codec.remainingBytes".to_owned(),
				Wire::Bits => "Codec.remainingBits".to_owned(),
			},
			Op::SubInput { len, body } => {
				let f = match wire {
					Wire::Bytes => "Codec.subBytes",
					Wire::Bits => "Codec.subBits",
				};
				format!(
					"{f} ({}).toNat {}",
					self.emit_expr(len, cur_ty)?,
					self.emit_nested_do(body, cur_ty, wire, level)?
				)
			}
			Op::CaptureEncode { wire: inner, body } => {
				let f = match inner {
					Wire::Bytes => "Codec.captureBytes",
					Wire::Bits => "Codec.captureBits",
				};
				format!(
					"MonadExcept.ofExcept ({f} {})",
					self.emit_nested_do(body, cur_ty, *inner, level)?
				)
			}
			Op::DecodeFrom {
				wire: inner,
				buf,
				body,
			} => {
				let f = match inner {
					Wire::Bytes => "Codec.decodeFromBytes",
					Wire::Bits => "Codec.decodeFromBits",
				};
				format!(
					"MonadExcept.ofExcept ({f} ({}) {})",
					self.emit_expr(buf, cur_ty)?,
					self.emit_nested_do(body, cur_ty, *inner, level)?
				)
			}
			Op::MeasureRead { body } => {
				let f = match wire {
					Wire::Bytes => "Codec.measureReadBytes",
					Wire::Bits => "Codec.measureReadBits",
				};
				format!("{f} {}", self.emit_nested_do(body, cur_ty, wire, level)?)
			}
			Op::MeasureWriteLen { body } => {
				let f = match wire {
					Wire::Bytes => "Codec.measureWriteBytes",
					Wire::Bits => "Codec.measureWriteBits",
				};
				format!("{f} {}", self.emit_nested_do(body, cur_ty, wire, level)?)
			}
			Op::TryCommit { body } => {
				format!(
					"Codec.tryCommit {}",
					self.emit_nested_do(body, cur_ty, wire, level)?
				)
			}
			Op::PeekAndConsume { rest_var, body } => {
				let f = match wire {
					Wire::Bytes => "Codec.peekAndConsumeBytes",
					Wire::Bits => "Codec.peekAndConsumeBits",
				};
				let rv = Self::var_name(*rest_var);
				let mut sub = Vec::new();
				self.emit_block_lines(body, cur_ty, wire, level + 1, &mut sub)?;
				format!("{f} (fun {rv} => do\n{})", sub.join("\n"))
			}

			Op::WriteBytes(e) => format!("Codec.writeBytes ({})", self.emit_expr(e, cur_ty)?),
			Op::ReadBytes(len) => {
				format!("Codec.readBytes ({}).toNat", self.emit_expr(len, cur_ty)?)
			}
			Op::ReadRestBytes => "Codec.readRestBytes".to_owned(),
			Op::WriteFixed {
				scalar,
				endian,
				val,
			} => {
				let be = *endian == Endian::Be;
				let v = self.emit_expr(val, cur_ty)?;
				match scalar {
					Scalar::Bool => format!("Codec.writeFixedBool ({v}) {be}"),
					Scalar::U8 | Scalar::I8 => format!("Codec.writeFixedInt ({v}) 1 {be}"),
					Scalar::U16 | Scalar::I16 => format!("Codec.writeFixedInt ({v}) 2 {be}"),
					Scalar::U32 | Scalar::I32 => format!("Codec.writeFixedInt ({v}) 4 {be}"),
					Scalar::U64 | Scalar::I64 => format!("Codec.writeFixedInt ({v}) 8 {be}"),
					Scalar::F32 => format!("Codec.writeFixedF32 ({v}) {be}"),
					Scalar::F64 => format!("Codec.writeFixedF64 ({v}) {be}"),
					s => bail!("unsupported fixed scalar {s:?} in Lean"),
				}
			}
			Op::ReadFixed { scalar, endian } => {
				let be = *endian == Endian::Be;
				match scalar {
					Scalar::Bool => format!("Codec.readFixedBool {be}"),
					Scalar::U8 => format!("Codec.readFixedInt 1 false {be}"),
					Scalar::I8 => format!("Codec.readFixedInt 1 true {be}"),
					Scalar::U16 => format!("Codec.readFixedInt 2 false {be}"),
					Scalar::I16 => format!("Codec.readFixedInt 2 true {be}"),
					Scalar::U32 => format!("Codec.readFixedInt 4 false {be}"),
					Scalar::I32 => format!("Codec.readFixedInt 4 true {be}"),
					Scalar::U64 => format!("Codec.readFixedInt 8 false {be}"),
					Scalar::I64 => format!("Codec.readFixedInt 8 true {be}"),
					Scalar::F32 => format!("Codec.readFixedF32 {be}"),
					Scalar::F64 => format!("Codec.readFixedF64 {be}"),
					s => bail!("unsupported fixed scalar {s:?} in Lean"),
				}
			}
			Op::Utf8Decode(e) => {
				format!(
					"MonadExcept.ofExcept (Codec.utf8Decode ({}))",
					self.emit_expr(e, cur_ty)?
				)
			}

			Op::WriteBits { val, count } => format!(
				"Codec.writeBits ({}) ({}).toNat",
				self.emit_expr(val, cur_ty)?,
				self.emit_expr(count, cur_ty)?
			),
			Op::ReadBits(count) => {
				format!("Codec.readBits ({}).toNat", self.emit_expr(count, cur_ty)?)
			}
			Op::WriteZeroBits(count) => format!(
				"Codec.writeZeroBits ({}).toNat",
				self.emit_expr(count, cur_ty)?
			),
			Op::SkipBits(count) => {
				format!("Codec.skipBits ({}).toNat", self.emit_expr(count, cur_ty)?)
			}
			Op::ReadRestBits => "Codec.readRestBits".to_owned(),
			Op::WriteBitPattern(pat) => {
				let bits: Vec<&str> = pat
					.bits
					.iter()
					.map(|b| if b { "true" } else { "false" })
					.collect();
				format!("Codec.writeBitPattern [{}] {}", bits.join(", "), pat.lh)
			}
			Op::ChooseBitPattern(patterns) => {
				let pats: Vec<String> = patterns.iter().map(Self::emit_pattern_lit).collect();
				format!("Codec.chooseBitPattern [{}]", pats.join(", "))
			}
			Op::WriteCsn1Padding { extra_bits } => match extra_bits {
				None => "Codec.writeCsn1Padding Option.none".to_owned(),
				Some(e) => format!(
					"Codec.writeCsn1Padding (Option.some ({}).toNat)",
					self.emit_expr(e, cur_ty)?
				),
			},

			Op::Extern { op, .. } => {
				bail!("extern codec op {:?} is not yet supported in Lean", op.name())
			}

			Op::ForEach { .. } | Op::Repeat { .. } | Op::While { .. } | Op::Loop { .. } => {
				let mut lines = Vec::new();
				self.emit_op_stmt(op, cur_ty, wire, level + 1, &mut lines)?;
				format!("(do\n{})", lines.join("\n"))
			}
		})
	}

	/// Emit `encode_<codec>_m`, `encode_<codec>`, and `decode_<codec>` for a lowered `CodecIr`.
	pub fn emit_codec_ir(
		&self,
		id: TypeId,
		codec: &'static str,
		ir: &CodecIr,
		force_partial: bool,
	) -> Result<String> {
		let ty_name = self.ty_name(id)?;
		let mut params = String::new();
		for (p, pty) in &ir.params {
			params.push_str(&format!(
				" ({} : {})",
				ident(p.as_str()),
				self.ty_name(*pty)?
			));
		}
		let param_args: String = ir
			.params
			.iter()
			.map(|(p, _)| format!(" {}", ident(p.as_str())))
			.collect();
		let (enc_m, dec_m, out_ty, run_enc) = match ir.wire {
			Wire::Bytes => (
				"Codec.EncodeBytesM",
				"Codec.BytesM",
				"List UInt8",
				"Codec.runEncodeBytes",
			),
			Wire::Bits => (
				"Codec.EncodeBitsM",
				"Codec.BitsM",
				"List Bool",
				"Codec.runEncodeBits",
			),
		};

		let enc_kw = if force_partial || block_needs_partial(&ir.encode) {
			"partial def"
		} else {
			"def"
		};
		let dec_kw = if force_partial || block_needs_partial(&ir.decode) {
			"partial def"
		} else {
			"def"
		};

		let mut enc_lines = Vec::new();
		self.emit_block_lines(&ir.encode, id, ir.wire, 1, &mut enc_lines)?;
		let mut dec_lines = Vec::new();
		self.emit_block_lines(&ir.decode, id, ir.wire, 1, &mut dec_lines)?;

		let mut out = String::new();
		out.push_str(&format!(
			"{enc_kw} {ty_name}.encode_{codec}_m{params} (self : {ty_name}) : {enc_m} Unit := do\n"
		));
		out.push_str(&enc_lines.join("\n"));
		out.push_str("\n\n");

		out.push_str(&format!(
			"def {ty_name}.encode_{codec}{params} (self : {ty_name}) : Except Codec.Error ({out_ty}) :=\n  {run_enc} ({ty_name}.encode_{codec}_m{param_args} self)\n\n"
		));

		out.push_str(&format!(
			"{dec_kw} {ty_name}.decode_{codec}{params} : {dec_m} {ty_name} := do\n"
		));
		out.push_str(&dec_lines.join("\n"));
		out.push('\n');
		Ok(out)
	}
}
