namespace Codec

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
