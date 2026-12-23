namespace Memory

open Work (Table)

inductive Shape where
  | read (n : Nat)
  | take (fixed each : Nat)
  | alloc (n : Nat)
  | native (i : Nat)
  | skip
  | fail
  | call (i : Nat)
  | seq (a b : Shape)
  | alt (a b : Shape)
  | many (least : Nat) (limit : Option Nat) (weight : Nat) (item : Shape)
  | list (least : Nat) (limit : Option Nat) (claim fixed size : Nat) (item : Shape)
  | items (count claim : Nat) (item : Shape)
  | sub (inner : Shape)
  | twice (inner : Shape)

abbrev Native := Nat → Nat → Nat → Nat → Bool → Prop

structure Allocates (run : Native) (perByte i least : Nat) : Prop where
  inside : ∀ {len used mem ok}, run i len used mem ok → used ≤ len
  least : ∀ {len used mem}, run i len used mem true → least ≤ used
  linear : ∀ {len used mem}, run i len used mem true → mem ≤ perByte * used + perByte
  linear_error : ∀ {len used mem}, run i len used mem false → mem ≤ perByte * len + perByte

inductive Run (types : Table Shape) (natives : Native) :
    Shape → Nat → Nat → Nat → Bool → Prop where
  | read {n len} : n ≤ len → Run types natives (.read n) len n 0 true
  | read_error {n len} : Run types natives (.read n) len 0 0 false
  | take_none {fixed each len} : Run types natives (.take fixed each) len 0 0 true
  | take {fixed each n len} :
      0 < n → n ≤ len → Run types natives (.take fixed each) len n (fixed + each * n) true
  | take_error {fixed each len} : Run types natives (.take fixed each) len 0 0 false
  | alloc {n len mem ok} : mem ≤ n → Run types natives (.alloc n) len 0 mem ok
  | native {i len used mem ok} :
      natives i len used mem ok → Run types natives (.native i) len used mem ok
  | skip {len} : Run types natives .skip len 0 0 true
  | fail {len} : Run types natives .fail len 0 0 false
  | call {i s len used mem ok} :
      types.get i = some s → Run types natives s len used mem ok →
      Run types natives (.call i) len used mem ok
  | seq {a b len u₁ m₁ u₂ m₂ ok} :
      Run types natives a len u₁ m₁ true → Run types natives b (len - u₁) u₂ m₂ ok →
      Run types natives (.seq a b) len (u₁ + u₂) (m₁ + m₂) ok
  | seq_error {a b len used mem} :
      Run types natives a len used mem false → Run types natives (.seq a b) len used mem false
  | alt_left {a b len used mem ok} :
      Run types natives a len used mem ok → Run types natives (.alt a b) len used mem ok
  | alt_right {a b len used mem ok} :
      Run types natives b len used mem ok → Run types natives (.alt a b) len used mem ok
  | many_done {limit weight item len} :
      Run types natives (.many 0 limit weight item) len 0 0 true
  | many_error {least limit weight item len used mem} :
      limit ≠ some 0 → Run types natives item len used mem false →
      Run types natives (.many least limit weight item) len used mem false
  | many_next {least limit weight item len u₁ m₁ u₂ m₂ ok} :
      limit ≠ some 0 → Run types natives item len u₁ m₁ true →
      Run types natives (.many (least - 1) (limit.map (· - 1)) weight item) (len - u₁) u₂ m₂ ok →
      Run types natives (.many least limit weight item) len (u₁ + u₂) (weight + m₁ + m₂) ok
  | list_error {least limit claim fixed size item len} :
      Run types natives (.list least limit claim fixed size item) len 0 0 false
  | list_none {limit claim fixed size item len} :
      Run types natives (.list 0 limit claim fixed size item) len 0 0 true
  | list {least limit claim fixed size item count len used mem ok} :
      0 < count → least ≤ count → (∀ n, limit = some n → count ≤ n) → count * claim ≤ len →
      Run types natives (.items count claim item) len used mem ok →
      Run types natives (.list least limit claim fixed size item) len used
        (fixed + count * size + mem) ok
  | items_done {claim item len} : Run types natives (.items 0 claim item) len 0 0 true
  | items_error {count claim item len used mem} :
      count * claim ≤ len → Run types natives item (len - count * claim) used mem false →
      Run types natives (.items (count + 1) claim item) len used mem false
  | items_next {count claim item len u₁ m₁ u₂ m₂ ok} :
      count * claim ≤ len → Run types natives item (len - count * claim) u₁ m₁ true →
      Run types natives (.items count claim item) (len - u₁) u₂ m₂ ok →
      Run types natives (.items (count + 1) claim item) len (u₁ + u₂) (m₁ + m₂) ok
  | sub {inner n len used mem} :
      n ≤ len → Run types natives inner n used mem true →
      Run types natives (.sub inner) len n mem true
  | sub_error {inner n len used mem} :
      n ≤ len → Run types natives inner n used mem false →
      Run types natives (.sub inner) len 0 mem false
  | twice_first {inner n len used mem} :
      n ≤ len → Run types natives inner n used mem true →
      Run types natives (.twice inner) len n mem true
  | twice {inner n len u₁ m₁ u₂ m₂ ok} :
      n ≤ len → Run types natives inner n u₁ m₁ false → Run types natives inner n u₂ m₂ ok →
      Run types natives (.twice inner) len (if ok then n else 0) (m₁ + m₂) ok

def never : Int := -4611686018427387904

structure Bound where
  ok : Int
  error : Int

structure Bounds where
  slope : Nat
  perByte : Nat
  natives : Table Nat
  types : Table (Option Bound)

def Bounds.of (b : Bounds) (slope : Nat) : Shape → Option Bound
  | .read n => some ⟨-(slope * n : Nat), 0⟩
  | .take fixed each =>
    if each ≤ slope then some ⟨max 0 (fixed + each - slope), 0⟩ else none
  | .alloc n => some ⟨n, n⟩
  | .native i =>
    if b.perByte ≤ slope then
      (b.natives.get i).map fun n =>
        ⟨b.perByte - ((slope - b.perByte) * n : Nat), b.perByte⟩
    else none
  | .skip => some ⟨0, 0⟩
  | .fail => some ⟨never, 0⟩
  | .call i => if slope = b.slope then (b.types.get i).join else none
  | .seq x y =>
    match b.of slope x, b.of slope y with
    | some x, some y => some ⟨x.ok + y.ok, max x.error (x.ok + y.error)⟩
    | _, _ => none
  | .alt x y =>
    match b.of slope x, b.of slope y with
    | some x, some y => some ⟨max x.ok y.ok, max x.error y.error⟩
    | _, _ => none
  | .many least limit weight x =>
    match b.of slope x with
    | none => none
    | some x =>
      if x.ok + weight ≤ 0 then some ⟨least * (x.ok + weight), max 0 x.error⟩
      else limit.map fun (n : Nat) =>
        ⟨n * (x.ok + weight), n * (x.ok + weight) + max 0 x.error⟩
  | .list least limit claim fixed size x =>
    match b.of slope x with
    | none => none
    | some x =>
      if x.ok + size ≤ 0 ∧ size ≤ slope * claim then
        some ⟨if least = 0 then max 0 (fixed + (x.ok + size)) else fixed + least * (x.ok + size),
          fixed + max 0 x.error + size⟩
      else limit.map fun (n : Nat) =>
        ⟨fixed + n * max 0 (x.ok + size), fixed + n * (size + max 0 x.ok) + max 0 x.error⟩
  | .items count claim x =>
    (b.of slope x).map fun x =>
      ⟨count * x.ok, max 0 x.error + (count - 1 : Nat) * max x.ok (-((slope * claim : Nat) : Int))⟩
  | .sub x => b.of slope x
  | .twice x =>
    (b.of (slope / 2) x).map fun x => ⟨x.ok + max 0 x.error, x.error + max 0 x.error⟩

def Bounds.within (b : Bounds) (s : Shape) (x : Bound) : Bool :=
  match b.of b.slope s with
  | some y => decide (y.ok ≤ x.ok) && decide (y.error ≤ x.error)
  | none => false

def agrees (b : Bounds) : Table Shape → Table (Option Bound) → Bool
  | .leaf, .leaf => true
  | .node l s r, .node l' t r' =>
    (match t with
      | none => true
      | some t =>
        match b.of b.slope s with
        | some x => decide (x.ok ≤ t.ok) && decide (x.error ≤ t.error)
        | none => false) && agrees b l l' && agrees b r r'
  | _, _ => false

theorem agrees_get {b : Bounds} : ∀ {ss : Table Shape} {ts : Table (Option Bound)} {i s t},
    agrees b ss ts = true → ss.get i = some s → ts.get i = some (some t) →
    ∃ x, b.of b.slope s = some x ∧ x.ok ≤ t.ok ∧ x.error ≤ t.error
  | .leaf, _, _, _, _, _, h, _ => by simp [Table.get] at h
  | .node _ _ _, .leaf, _, _, _, h, _, _ => by simp [agrees] at h
  | .node l s r, .node l' t r', i, s', t', h, g, g' => by
    simp only [agrees, Bool.and_eq_true] at h
    obtain ⟨⟨h, hl⟩, hr⟩ := h
    unfold Table.get at g g'
    split at g
    · rename_i h0
      simp only [h0, ite_true, Option.some.injEq] at g'
      cases g
      subst g'
      simp only at h
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨x, hx, h.1, h.2⟩
      · cases h
    · rename_i h0
      simp only [h0] at g'
      split at g <;> rename_i h1
      · simp only [h1] at g'
        exact agrees_get hl g g'
      · simp only [h1] at g'
        exact agrees_get hr g g'

theorem Run.bounded {types : Table Shape} {natives : Native} {b : Bounds}
    (agree : agrees b types b.types = true)
    (allocates : ∀ i n, b.natives.get i = some n → Allocates natives b.perByte i n)
    {s len used mem ok} (h : Run types natives s len used mem ok) :
    ∀ {slope x}, b.of slope s = some x → used ≤ len ∧
      (ok = true → (mem : Int) ≤ slope * used + x.ok) ∧
      (ok = false → (mem : Int) ≤ slope * len + x.error) := by
  have mono : ∀ {s a c : Nat}, a ≤ c → (s : Int) * a ≤ s * c := fun h =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg _)
  have pos : ∀ s n : Nat, (0 : Int) ≤ s * n := fun s n =>
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have step : ∀ A u₁ u₂ : Nat, (A : Int) * ((u₁ + u₂ : Nat) : Int) = A * u₁ + A * u₂ :=
    Work.step
  have times : ∀ (n : Nat) {a c : Int}, a ≤ c → (n : Int) * a ≤ n * c := fun n _ _ h =>
    Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)
  have fewer : ∀ {n m : Nat} {a : Int}, 0 ≤ a → n ≤ m → (n : Int) * a ≤ m * a := fun h g =>
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr g) h
  have more : ∀ {n m : Nat} {a : Int}, a ≤ 0 → n ≤ m → (m : Int) * a ≤ n * a := fun h g =>
    Int.mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr g) h
  have next : ∀ (n : Nat) (a : Int), ((n + 1 : Nat) : Int) * a = n * a + a := fun n a => by
    rw [Int.natCast_add, Int.add_mul]; simp
  induction h with
  | read h =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    exact ⟨h, fun _ => by simp only [Int.natCast_mul]; omega, by simp⟩
  | @read_error n len =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    have := pos slope len
    exact ⟨by omega, by simp, fun _ => by simp only; omega⟩
  | @take_none fixed each len =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    cases hx
    exact ⟨by omega, fun _ => by simp only; omega, by simp⟩
  | @take fixed each n len some_bytes h =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    rename_i enough
    cases hx
    refine ⟨h, fun _ => ?_, by simp⟩
    obtain ⟨k, hk⟩ : ∃ k, slope = each + k := ⟨slope - each, by omega⟩
    have all : (slope : Int) * n = ((each * n : Nat) : Int) + (k * n : Nat) := by
      rw [hk, Int.natCast_add, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
    have once : k ≤ k * n := Nat.le_mul_of_pos_right k some_bytes
    simp only
    omega
  | @take_error fixed each len =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    cases hx
    have := pos slope len
    exact ⟨by omega, by simp, fun _ => by simp only; omega⟩
  | @alloc n len mem ok h =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    have := pos slope len
    exact ⟨by omega, fun _ => by simp only; omega, fun _ => by simp only; omega⟩
  | @native i len used mem ok h =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    rename_i enough
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have r := allocates i n hn
    obtain ⟨k, hk⟩ : ∃ k, slope = b.perByte + k := ⟨slope - b.perByte, by omega⟩
    have split : ∀ u : Nat, (slope : Int) * u = ((b.perByte * u : Nat) : Int) + (k * u : Nat) := by
      intro u
      rw [hk, Int.natCast_add, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
    refine ⟨r.inside h, fun e => ?_, fun e => ?_⟩
    · subst e
      have h₁ : k * n ≤ k * used := Nat.mul_le_mul_left k (r.least h)
      have h₂ := r.linear h
      have h₄ := split used
      have h₅ : slope - b.perByte = k := by omega
      simp only [h₅]
      omega
    · subst e
      have h₂ := r.linear_error h
      have h₄ := split len
      simp only
      omega
  | skip =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    exact ⟨by omega, fun _ => by simp, by simp⟩
  | @fail len =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    have := pos slope len
    exact ⟨by omega, by simp, fun _ => by simp only; omega⟩
  | @call i s len used mem ok g _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    rename_i same
    subst same
    simp only [Option.join_eq_some_iff] at hx
    obtain ⟨y, hy, h₁, h₂⟩ := agrees_get agree g hx
    obtain ⟨a, c, d⟩ := ih hy
    exact ⟨a, fun e => by have := c e; omega, fun e => by have := d e; omega⟩
  | @seq a c len u₁ m₁ u₂ m₂ ok _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₃, _⟩ := ih₁ hp
      obtain ⟨b₁, b₃, b₄⟩ := ih₂ hq
      have a₃ := a₃ rfl
      have e := step slope u₁ u₂
      have e' := step slope u₁ (len - u₁)
      rw [Nat.add_sub_cancel' a₁] at e'
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩
      · have := b₃ h; simp only; omega
      · have := b₄ h; simp only; omega
    · cases hx
  | seq_error _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, _, a₄⟩ := ih hp
      have a₄ := a₄ rfl
      exact ⟨a₁, by simp, fun _ => by simp only; omega⟩
    · cases hx
  | alt_left _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₃, a₄⟩ := ih hp
      exact ⟨a₁, fun e => by have := a₃ e; simp only; omega,
        fun e => by have := a₄ e; simp only; omega⟩
    · cases hx
  | alt_right _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₃, a₄⟩ := ih hq
      exact ⟨a₁, fun e => by have := a₃ e; simp only; omega,
        fun e => by have := a₄ e; simp only; omega⟩
    · cases hx
  | @many_done limit weight item len =>
    intro slope x hx
    refine ⟨by omega, fun _ => ?_, by simp⟩
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      split at hx
      · cases hx; simp
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * (y.ok + weight) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @many_error least limit weight item len used mem _ _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      obtain ⟨a₁, _, a₄⟩ := ih hy
      have a₄ := a₄ rfl
      refine ⟨a₁, by simp, fun _ => ?_⟩
      split at hx
      · cases hx; simp only; omega
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * (y.ok + weight) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @many_next least limit weight item len u₁ m₁ u₂ m₂ ok h0 _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      obtain ⟨a₁, a₃, _⟩ := ih₁ hy
      have a₃ := a₃ rfl
      have e := step slope u₁ u₂
      have e' := step slope u₁ (len - u₁)
      rw [Nat.add_sub_cancel' a₁] at e'
      split at hx
      · rename_i h
        cases hx
        obtain ⟨b₁, b₃, b₄⟩ := ih₂ (slope := slope)
          (x := ⟨(least - 1 : Nat) * (y.ok + weight), max 0 y.error⟩) (by
          simp only [Bounds.of, hy, h, ite_true])
        have least_step : ((least - 1 : Nat) : Int) * (y.ok + weight) + (y.ok + weight)
            ≤ least * (y.ok + weight) := by
          cases least with
          | zero => simp; omega
          | succ m => rw [Nat.add_sub_cancel, next]; omega
        refine ⟨by omega, fun h => ?_, fun h => ?_⟩
        · have := b₃ h; simp only at *; omega
        · have := b₄ h; simp only at *; omega
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        subst hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
          have : n ≠ 0 := fun h => h0 (by rw [h])
          omega⟩
        obtain ⟨b₁, b₃, b₄⟩ := ih₂ (slope := slope)
          (x := ⟨m * (y.ok + weight), m * (y.ok + weight) + max 0 y.error⟩) (by
          simp only [Bounds.of, hy, h, ite_false, Option.map_some, Nat.add_sub_cancel])
        have d := next m (y.ok + weight)
        refine ⟨by omega, fun h => ?_, fun h => ?_⟩
        · have := b₃ h; simp only at *; rw [d]; omega
        · have := b₄ h; simp only at *; rw [d]; omega
  | @list_error least limit claim fixed size item len =>
    intro slope x hx
    have := pos slope len
    refine ⟨by omega, by simp, fun _ => ?_⟩
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      split at hx
      · cases hx; simp only; omega
      · simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * (size + max 0 y.ok) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @list_none limit claim fixed size item len =>
    intro slope x hx
    refine ⟨by omega, fun _ => ?_, by simp⟩
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      split at hx
      · cases hx; simp only [ite_true]; omega
      · simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * max 0 (y.ok + size) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @list least limit claim fixed size item count len used mem ok hsome hleast hlimit _ inner ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      obtain ⟨a₁, a₃, a₄⟩ := ih (slope := slope)
        (x := ⟨count * y.ok,
          max 0 y.error + (count - 1 : Nat) * max y.ok (-((slope * claim : Nat) : Int))⟩)
        (by simp only [Bounds.of, hy, Option.map_some])
      have whole : (count : Int) * (y.ok + size) = count * y.ok + (count * size : Nat) := by
        rw [Int.mul_add, Int.natCast_mul]
      obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
      have sized : (((c + 1) * size : Nat) : Int) = c * size + size := by
        rw [Int.natCast_mul]; exact next c size
      split at hx
      · rename_i h
        obtain ⟨h₁, h₂⟩ := h
        cases hx
        have enough := more h₁ hleast
        have one := more h₁ hsome
        refine ⟨a₁, fun e => ?_, fun e => ?_⟩
        · have := a₃ e
          simp only at *
          split
          · have one : ((c + 1 : Nat) : Int) * (y.ok + size) ≤ y.ok + size := by simpa using one
            omega
          · omega
        · have a₄ := a₄ e
          have least_max : max y.ok (-((slope * claim : Nat) : Int)) + (size : Int) ≤ 0 := by omega
          have h₅ := times c least_max
          rw [Int.mul_add] at h₅
          simp only [Nat.add_sub_cancel] at *
          omega
      · simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        have bounded := hlimit n hn
        refine ⟨a₁, fun e => ?_, fun e => ?_⟩
        · have := a₃ e
          have h₅ := times (c + 1) (show y.ok + size ≤ max 0 (y.ok + size) by omega)
          have h₆ := fewer (show 0 ≤ max 0 (y.ok + size) by omega) bounded
          simp only at *; omega
        · have a₄ := a₄ e
          have h₅ := times c
            (show max y.ok (-((slope * claim : Nat) : Int)) ≤ max 0 y.ok by omega)
          have h₆ := fewer (show (0 : Int) ≤ size + max 0 y.ok by omega) bounded
          have h₇ := next c (size + max 0 y.ok)
          have h₉ : (c : Int) * (size + max 0 y.ok) = c * size + c * max 0 y.ok := Int.mul_add ..
          simp only [Nat.add_sub_cancel] at *
          omega
  | items_done =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨by omega, fun _ => by simp, by simp⟩
  | @items_error count claim item len used mem fits _ ih =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, _, a₄⟩ := ih hy
    have a₄ := a₄ rfl
    have e := step slope (count * claim) (len - count * claim)
    rw [Nat.add_sub_cancel' fits] at e
    have h₅ := times count (show -((slope * claim : Nat) : Int)
      ≤ max y.ok (-(slope * claim : Nat)) by omega)
    have h₆ : (slope : Int) * (count * claim : Nat) = -(count * -((slope * claim : Nat) : Int)) := by
      rw [Int.mul_neg, Int.neg_neg]
      exact_mod_cast Nat.mul_left_comm slope count claim
    refine ⟨by omega, by simp, fun _ => ?_⟩
    simp only [Nat.add_sub_cancel]
    omega
  | @items_next count claim item len u₁ m₁ u₂ m₂ ok fits _ rest ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, a₃, _⟩ := ih₁ hy
    have a₃ := a₃ rfl
    obtain ⟨b₁, b₃, b₄⟩ := ih₂ (slope := slope)
      (x := ⟨count * y.ok, max 0 y.error + (count - 1 : Nat) * max y.ok (-(slope * claim : Nat))⟩)
      (by simp only [Bounds.of, hy, Option.map_some])
    have inside : u₁ ≤ len := by omega
    have e := step slope u₁ u₂
    have e' := step slope u₁ (len - u₁)
    rw [Nat.add_sub_cancel' inside] at e'
    have d := next count y.ok
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have := b₃ h; simp only at *; rw [d]; omega
    · have := b₄ h
      subst h
      cases count with
      | zero => cases rest
      | succ c =>
        have h₅ := next c (max y.ok (-(slope * claim : Nat)))
        simp only [Nat.add_sub_cancel] at *
        rw [h₅]
        omega
  | @sub inner n len used mem hn _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    obtain ⟨a₁, a₃, _⟩ := ih hx
    have a₃ := a₃ rfl
    have := mono (s := slope) a₁
    exact ⟨hn, fun _ => by omega, by simp⟩
  | @sub_error inner n len used mem hn _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    obtain ⟨a₁, _, a₄⟩ := ih hx
    have a₄ := a₄ rfl
    have := mono (s := slope) hn
    exact ⟨by omega, by simp, fun _ => by omega⟩
  | @twice_first inner n len used mem hn _ ih =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, a₃, _⟩ := ih hy
    have a₃ := a₃ rfl
    have m₁ : ((slope / 2 : Nat) : Int) * used ≤ (slope / 2 : Nat) * n := mono (s := slope / 2) a₁
    have m₂ : ((slope / 2 : Nat) : Int) * n ≤ slope * n :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    exact ⟨hn, fun _ => by simp only; omega, by simp⟩
  | @twice inner n len u₁ m₁ u₂ m₂ ok hn _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨_, _, a₄⟩ := ih₁ hy
    obtain ⟨b₁, b₃, b₄⟩ := ih₂ hy
    have a₄ := a₄ rfl
    have h : ((slope / 2 : Nat) : Int) * n + (slope / 2 : Nat) * n ≤ slope * n := by
      rw [← Int.add_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have q₁ : ((slope / 2 : Nat) : Int) * u₂ ≤ (slope / 2 : Nat) * n := mono (s := slope / 2) b₁
    have q₂ : (slope : Int) * n ≤ slope * len := mono (s := slope) hn
    cases ok with
    | true =>
      have b₃ := b₃ rfl
      exact ⟨by simpa using hn, fun _ => by simp only [ite_true]; omega, by simp⟩
    | false =>
      have b₄ := b₄ rfl
      exact ⟨by simp, by simp, fun _ => by simp only; omega⟩

theorem Run.total {types : Table Shape} {natives : Native} {b : Bounds}
    (agree : agrees b types b.types = true)
    (allocates : ∀ i n, b.natives.get i = some n → Allocates natives b.perByte i n)
    {s len used mem ok} (h : Run types natives s len used mem ok)
    {x : Bound} {all : Nat} (hx : b.within s x = true)
    (h_ok : x.ok ≤ all) (h_error : x.error ≤ all) : mem ≤ b.slope * len + all := by
  simp only [Bounds.within] at hx
  split at hx
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨a₁, a₃, a₄⟩ := Run.bounded agree allocates h hy
    have m : b.slope * used ≤ b.slope * len := Nat.mul_le_mul_left _ a₁
    have c₁ := Int.natCast_mul b.slope used
    have c₂ := Int.natCast_mul b.slope len
    cases ok with
    | true => have := a₃ rfl; omega
    | false => have := a₄ rfl; omega
  · cases hx

end Memory
