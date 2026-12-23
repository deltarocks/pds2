namespace Work

inductive Shape where
  | read (n : Nat)
  | take
  | native (i : Nat)
  | skip
  | fail
  | peek (steps : Nat)
  | call (i : Nat)
  | seq (a b : Shape)
  | alt (a b : Shape)
  | many (least : Nat) (limit : Option Nat) (item : Shape)
  | sub (inner : Shape)
  | twice (inner : Shape)

inductive Table (α : Type) where
  | leaf
  | node (l : Table α) (v : α) (r : Table α)

def Table.get {α : Type} : Table α → Nat → Option α
  | .leaf, _ => none
  | .node l v r, i =>
    if i == 0 then some v
    else if i % 2 == 1 then l.get (i / 2) else r.get (i / 2 - 1)

abbrev Native := Nat → Nat → Nat → Nat → Bool → Prop

def perByte : Nat := 8

structure Reads (run : Native) (i least : Nat) : Prop where
  inside : ∀ {len used steps ok}, run i len used steps ok → used ≤ len
  least : ∀ {len used steps}, run i len used steps true → least ≤ used
  linear : ∀ {len used steps}, run i len used steps true → steps ≤ perByte * used + perByte
  linear_error : ∀ {len used steps}, run i len used steps false → steps ≤ perByte * len + perByte

inductive Run (types : Table Shape) (natives : Native) :
    Shape → Nat → Nat → Nat → Nat → Bool → Prop where
  | read {n len} : n ≤ len → Run types natives (.read n) len n 0 1 true
  | read_error {n len} : Run types natives (.read n) len 0 0 1 false
  | take {n len} : n ≤ len → Run types natives .take len n 0 1 true
  | take_error {len} : Run types natives .take len 0 0 1 false
  | native {i len used steps ok} :
      natives i len used steps ok → Run types natives (.native i) len used 0 steps ok
  | skip {len} : Run types natives .skip len 0 0 0 true
  | fail {len} : Run types natives .fail len 0 0 0 false
  | peek {n len steps ok} : steps ≤ n → Run types natives (.peek n) len 0 0 steps ok
  | call {i s len used items steps ok} :
      types.get i = some s → Run types natives s len used items steps ok →
      Run types natives (.call i) len used items (steps + 1) ok
  | seq {a b len u₁ n₁ s₁ u₂ n₂ s₂ ok} :
      Run types natives a len u₁ n₁ s₁ true → Run types natives b (len - u₁) u₂ n₂ s₂ ok →
      Run types natives (.seq a b) len (u₁ + u₂) (n₁ + n₂) (s₁ + s₂) ok
  | seq_error {a b len used items steps} :
      Run types natives a len used items steps false →
      Run types natives (.seq a b) len used items steps false
  | alt_left {a b len used items steps ok} :
      Run types natives a len used items steps ok →
      Run types natives (.alt a b) len used items steps ok
  | alt_right {a b len used items steps ok} :
      Run types natives b len used items steps ok →
      Run types natives (.alt a b) len used items steps ok
  | many_done {limit item len} : Run types natives (.many 0 limit item) len 0 0 0 true
  | many_error {least limit item len used items steps} :
      limit ≠ some 0 → Run types natives item len used items steps false →
      Run types natives (.many least limit item) len used items (steps + 1) false
  | many_next {least limit item len u₁ n₁ s₁ u₂ n₂ s₂ ok} :
      limit ≠ some 0 → Run types natives item len u₁ n₁ s₁ true →
      Run types natives (.many (least - 1) (limit.map (· - 1)) item) (len - u₁) u₂ n₂ s₂ ok →
      Run types natives (.many least limit item) len (u₁ + u₂) (n₁ + n₂ + 1) (s₁ + s₂ + 1) ok
  | sub {inner n len used items steps} :
      n ≤ len → Run types natives inner n used items steps true →
      Run types natives (.sub inner) len n items steps true
  | sub_error {inner n len used items steps} :
      n ≤ len → Run types natives inner n used items steps false →
      Run types natives (.sub inner) len 0 items steps false
  | twice_first {inner n len used items steps} :
      n ≤ len → Run types natives inner n used items steps true →
      Run types natives (.twice inner) len n items steps true
  | twice {inner n len u₁ n₁ s₁ u₂ n₂ s₂ ok} :
      n ≤ len → Run types natives inner n u₁ n₁ s₁ false →
      Run types natives inner n u₂ n₂ s₂ ok →
      Run types natives (.twice inner) len (if ok then n else 0) (n₁ + n₂) (s₁ + s₂) ok

def never : Int := -4611686018427387904

structure Bound where
  ok : Int
  error : Int

structure Bounds where
  slope : Nat
  natives : Table Nat
  types : Table Bound

def Bounds.of (b : Bounds) (slope : Nat) : Shape → Option Bound
  | .read n => some ⟨1 - (slope * n : Nat), 1⟩
  | .take => some ⟨1, 1⟩
  | .native i =>
    if perByte ≤ slope then
      (b.natives.get i).map fun n => ⟨perByte - ((slope - perByte) * n : Nat), perByte⟩
    else none
  | .skip => some ⟨0, 0⟩
  | .fail => some ⟨never, 0⟩
  | .peek n => some ⟨n, n⟩
  | .call i =>
    if slope = b.slope then (b.types.get i).map fun t => ⟨t.ok + 1, t.error + 1⟩ else none
  | .seq x y =>
    match b.of slope x, b.of slope y with
    | some x, some y => some ⟨x.ok + y.ok, max x.error (x.ok + y.error)⟩
    | _, _ => none
  | .alt x y =>
    match b.of slope x, b.of slope y with
    | some x, some y => some ⟨max x.ok y.ok, max x.error y.error⟩
    | _, _ => none
  | .many least limit x =>
    match b.of slope x with
    | none => none
    | some x =>
      if x.ok + 1 ≤ 0 then some ⟨least * (x.ok + 1), max 0 (x.error + 1)⟩
      else limit.map fun (n : Nat) => ⟨n * (x.ok + 1), n * (x.ok + 1) + max 0 (x.error + 1)⟩
  | .sub x => (b.of slope x).map fun x => ⟨x.ok, x.error⟩
  | .twice x =>
    (b.of (slope / 2) x).map fun x => ⟨x.ok + max 0 x.error, x.error + max 0 x.error⟩

def Bounds.within (b : Bounds) (s : Shape) (x : Bound) : Bool :=
  match b.of b.slope s with
  | some y => decide (y.ok ≤ x.ok) && decide (y.error ≤ x.error)
  | none => false

def Table.agrees (b : Bounds) : Table Shape → Table Bound → Bool
  | .leaf, .leaf => true
  | .node l s r, .node l' t r' =>
    (match b.of b.slope s with
      | some x => decide (x.ok ≤ t.ok) && decide (x.error ≤ t.error)
      | none => false) && l.agrees b l' && r.agrees b r'
  | _, _ => false

theorem Table.agrees_get {b : Bounds} : ∀ {ss : Table Shape} {ts : Table Bound} {i s},
    ss.agrees b ts = true → ss.get i = some s →
    ∃ t x, ts.get i = some t ∧ b.of b.slope s = some x ∧ x.ok ≤ t.ok ∧ x.error ≤ t.error
  | .leaf, _, _, _, _, h => by simp [Table.get] at h
  | .node _ _ _, .leaf, _, _, h, _ => by simp [Table.agrees] at h
  | .node l s r, .node l' t r', i, s', h, g => by
    simp only [Table.agrees, Bool.and_eq_true] at h
    obtain ⟨⟨h, hl⟩, hr⟩ := h
    unfold Table.get at g ⊢
    split at g
    · cases g
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨t, x, by simp_all, hx, h.1, h.2⟩
      · cases h
    · rename_i h0
      simp only [h0]
      split at g <;> rename_i h1
      · simp only [h1]
        exact Table.agrees_get hl g
      · simp only [h1]
        exact Table.agrees_get hr g

theorem step (A u₁ u₂ : Nat) : (A : Int) * ((u₁ + u₂ : Nat) : Int) = A * u₁ + A * u₂ := by
  rw [Int.natCast_add, Int.mul_add]

theorem Run.bounded {types : Table Shape} {natives : Native} {b : Bounds}
    (agrees : types.agrees b b.types = true)
    (reads : ∀ i n, b.natives.get i = some n → Reads natives i n)
    {s len used items steps ok} (h : Run types natives s len used items steps ok) :
    ∀ {slope x}, b.of slope s = some x → used ≤ len ∧ items ≤ steps ∧
      (ok = true → (steps : Int) ≤ slope * used + x.ok) ∧
      (ok = false → (steps : Int) ≤ slope * len + x.error) := by
  have mono : ∀ {s a c : Nat}, a ≤ c → (s : Int) * a ≤ s * c := fun h =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg _)
  have pos : ∀ s n : Nat, (0 : Int) ≤ s * n := fun s n =>
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  induction h with
  | read h =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    refine ⟨h, by omega, fun _ => ?_, by simp⟩
    simp only [Int.natCast_mul]; omega
  | read_error =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    rename_i n len
    have := pos slope len
    exact ⟨by omega, by omega, by simp, fun _ => by simp only; omega⟩
  | take h =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    rename_i n len
    have := pos slope n
    exact ⟨h, by omega, fun _ => by simp only; omega, by simp⟩
  | take_error =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    rename_i len
    have := pos slope len
    exact ⟨by omega, by omega, by simp, fun _ => by simp only; omega⟩
  | @native i len used steps ok h =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i enough
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      have r := reads i n hn
      obtain ⟨k, hk⟩ : ∃ k, slope = perByte + k := ⟨slope - perByte, by omega⟩
      have split : ∀ u : Nat, (slope : Int) * u = ((perByte * u : Nat) : Int) + (k * u : Nat) := by
        intro u
        rw [hk, Int.natCast_add, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
      refine ⟨r.inside h, by omega, fun e => ?_, fun e => ?_⟩
      · subst e
        have h₁ := r.least h
        have h₂ := r.linear h
        have h₃ : k * n ≤ k * used := Nat.mul_le_mul_left k h₁
        have h₄ := split used
        have h₅ : slope - perByte = k := by omega
        simp only [h₅]
        omega
      · subst e
        have h₂ := r.linear_error h
        have h₄ := split len
        simp only
        omega
    · cases hx
  | skip =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    exact ⟨by omega, by omega, fun _ => by simp, by simp⟩
  | fail =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    rename_i len
    have := pos slope len
    exact ⟨by omega, by omega, by simp, fun _ => by simp only; omega⟩
  | peek h =>
    intro slope x hx; simp only [Bounds.of, Option.some.injEq] at hx; subst hx
    rename_i n len steps ok
    have := pos slope len
    exact ⟨by omega, by omega, fun _ => by simp only; omega, fun _ => by simp only; omega⟩
  | call g _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    case isFalse => cases hx
    rename_i same
    subst same
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', y, ht', hy, h₁, h₂⟩ := Table.agrees_get agrees g
    rw [ht] at ht'; cases ht'
    obtain ⟨a, b', c, d⟩ := ih hy
    exact ⟨a, by omega, fun e => by have := c e; simp only; omega,
      fun e => by have := d e; simp only; omega⟩
  | @seq a c len u₁ n₁ s₁ u₂ n₂ s₂ ok _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₂, a₃, _⟩ := ih₁ hp
      obtain ⟨b₁, b₂, b₃, b₄⟩ := ih₂ hq
      have a₃ := a₃ rfl
      have e := step slope u₁ u₂
      have e' := step slope u₁ (len - u₁)
      rw [Nat.add_sub_cancel' a₁] at e'
      refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
      · have := b₃ h; simp only; omega
      · have := b₄ h; simp only; omega
    · cases hx
  | seq_error _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₂, _, a₄⟩ := ih hp
      have a₄ := a₄ rfl
      exact ⟨a₁, a₂, by simp, fun _ => by simp only; omega⟩
    · cases hx
  | alt_left _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₂, a₃, a₄⟩ := ih hp
      exact ⟨a₁, a₂, fun e => by have := a₃ e; simp only; omega,
        fun e => by have := a₄ e; simp only; omega⟩
    · cases hx
  | alt_right _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · rename_i p q hp hq
      cases hx
      obtain ⟨a₁, a₂, a₃, a₄⟩ := ih hq
      exact ⟨a₁, a₂, fun e => by have := a₃ e; simp only; omega,
        fun e => by have := a₄ e; simp only; omega⟩
    · cases hx
  | @many_done limit item len =>
    intro slope x hx
    refine ⟨by omega, by omega, fun _ => ?_, by simp⟩
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      split at hx
      · cases hx; simp
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * (y.ok + 1) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @many_error least limit item len used items steps _ _ ih =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      obtain ⟨a₁, a₂, _, a₄⟩ := ih hy
      have a₄ := a₄ rfl
      refine ⟨a₁, by omega, by simp, fun _ => ?_⟩
      split at hx
      · cases hx; simp only; omega
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, _, rfl⟩ := hx
        have : (0 : Int) ≤ n * (y.ok + 1) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        simp only; omega
  | @many_next least limit item len u₁ n₁ s₁ u₂ n₂ s₂ ok h0 _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of] at hx
    split at hx
    · cases hx
    · rename_i y hy
      obtain ⟨a₁, a₂, a₃, _⟩ := ih₁ hy
      have a₃ := a₃ rfl
      have e := step slope u₁ u₂
      have e' := step slope u₁ (len - u₁)
      rw [Nat.add_sub_cancel' a₁] at e'
      split at hx
      · rename_i h
        cases hx
        obtain ⟨b₁, b₂, b₃, b₄⟩ := ih₂ (slope := slope)
          (x := ⟨(least - 1 : Nat) * (y.ok + 1), max 0 (y.error + 1)⟩) (by
          simp only [Bounds.of, hy, h, ite_true])
        have least_step : ((least - 1 : Nat) : Int) * (y.ok + 1) + (y.ok + 1) ≤ least * (y.ok + 1) := by
          cases least with
          | zero => simp; omega
          | succ m => rw [Nat.add_sub_cancel, Int.natCast_add, Int.add_mul]; simp
        refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
        · have := b₃ h; simp only at *; omega
        · have := b₄ h; simp only at *; omega
      · rename_i h
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        subst hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
          have : n ≠ 0 := fun h => h0 (by rw [h])
          omega⟩
        obtain ⟨b₁, b₂, b₃, b₄⟩ := ih₂ (slope := slope)
          (x := ⟨m * (y.ok + 1), m * (y.ok + 1) + max 0 (y.error + 1)⟩) (by
          simp only [Bounds.of, hy, h, ite_false, Option.map_some, Nat.add_sub_cancel])
        have d : ((m + 1 : Nat) : Int) * (y.ok + 1) = m * (y.ok + 1) + (y.ok + 1) := by
          rw [Int.natCast_add, Int.add_mul]; simp
        refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
        · have := b₃ h; simp only at *; rw [d]; omega
        · have := b₄ h; simp only at *; rw [d]; omega
  | @sub inner n len used items steps hn _ ih =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, a₂, a₃, _⟩ := ih hy
    have a₃ := a₃ rfl
    have := mono (s := slope) a₁
    exact ⟨hn, a₂, fun _ => by simp only; omega, by simp⟩
  | @sub_error inner n len used items steps hn _ ih =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, a₂, _, a₄⟩ := ih hy
    have a₄ := a₄ rfl
    have := mono (s := slope) hn
    exact ⟨by omega, a₂, by simp, fun _ => by simp only; omega⟩
  | @twice_first inner n len used items steps hn _ ih =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a₁, a₂, a₃, _⟩ := ih hy
    have a₃ := a₃ rfl
    have m₁ : ((slope / 2 : Nat) : Int) * used ≤ (slope / 2 : Nat) * n := mono (s := slope / 2) a₁
    have m₂ : ((slope / 2 : Nat) : Int) * n ≤ slope * n :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    exact ⟨hn, a₂, fun _ => by simp only; omega, by simp⟩
  | @twice inner n len u₁ n₁ s₁ u₂ n₂ s₂ ok hn _ _ ih₁ ih₂ =>
    intro slope x hx
    simp only [Bounds.of, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨_, a₂, _, a₄⟩ := ih₁ hy
    obtain ⟨b₁, b₂, b₃, b₄⟩ := ih₂ hy
    have a₄ := a₄ rfl
    have halves : ∀ k : Nat, ((slope / 2 : Nat) : Int) * k + (slope / 2 : Nat) * k ≤ slope * k := by
      intro k
      rw [← Int.add_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have h := halves n
    have m₁ : ((slope / 2 : Nat) : Int) * u₂ ≤ (slope / 2 : Nat) * n := mono (s := slope / 2) b₁
    have m₂ : (slope : Int) * n ≤ slope * len := mono hn
    cases ok with
    | true =>
      have b₃ := b₃ rfl
      exact ⟨by simpa using hn, by omega, fun _ => by simp only [ite_true]; omega, by simp⟩
    | false =>
      have b₄ := b₄ rfl
      exact ⟨by simp, by omega, by simp, fun _ => by simp only; omega⟩

theorem Run.total {types : Table Shape} {natives : Native} {b : Bounds}
    (agrees : types.agrees b b.types = true)
    (reads : ∀ i n, b.natives.get i = some n → Reads natives i n)
    {s len used items steps ok} (h : Run types natives s len used items steps ok)
    {x : Bound} {most all : Nat} (hx : b.within s x = true)
    (h_ok : x.ok ≤ most) (h_all : most ≤ all) (h_error : x.error ≤ all) :
    used ≤ len ∧ items ≤ steps ∧ steps ≤ b.slope * len + all ∧
      (ok = true → steps ≤ b.slope * used + most) := by
  simp only [Bounds.within] at hx
  split at hx
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨a₁, a₂, a₃, a₄⟩ := Run.bounded agrees reads h hy
    have m : b.slope * used ≤ b.slope * len := Nat.mul_le_mul_left _ a₁
    have c₁ := Int.natCast_mul b.slope used
    have c₂ := Int.natCast_mul b.slope len
    cases ok with
    | true =>
      have := a₃ rfl
      exact ⟨a₁, a₂, by omega, fun _ => by omega⟩
    | false =>
      have := a₄ rfl
      exact ⟨a₁, a₂, by omega, by simp⟩
  · cases hx

inductive Table.All {α : Type} (P : Nat → α → Prop) : (Nat → Nat) → Table α → Prop where
  | leaf {at_} : Table.All P at_ .leaf
  | node {at_ l v r} : Table.All P (fun i => at_ (2 * i + 1)) l → P (at_ 0) v →
      Table.All P (fun i => at_ (2 * i + 2)) r → Table.All P at_ (.node l v r)

theorem Table.All.get {α : Type} {P : Nat → α → Prop} {at_ : Nat → Nat} {t : Table α}
    (h : Table.All P at_ t) : ∀ i n, t.get i = some n → P (at_ i) n := by
  induction h with
  | leaf => intro i n h; simp [Table.get] at h
  | node _ hv _ ihl ihr =>
    intro i n h
    unfold Table.get at h
    split at h
    · rename_i h0
      cases h
      rw [show i = 0 by simpa using h0]; exact hv
    · rename_i h0
      split at h
      · rename_i h1
        have := ihl _ _ h
        simp only at this
        rwa [show 2 * (i / 2) + 1 = i by simp at h1; omega] at this
      · rename_i h1
        have := ihr _ _ h
        simp only at this
        rwa [show 2 * (i / 2 - 1) + 2 = i by simp at h0 h1; omega] at this

end Work
