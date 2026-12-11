import MerkleWE.Circuit
import MerkleWE.Partition
import MerkleWE.Construction

/-!
# The one-hot reduction from circuit-SAT to syndrome decoding

The implementation does not use the gap reduction (Lemma 3.16; its parameters
are astronomically large). It uses a simple *one-hot* reduction with
thresholds `k = n + 2g` and `K = k + 2`, which this file defines and proves
complete, sound and extractable in the sense of Definition 3.15 and the
"Decoding" bullet of Lemma 3.16.

## The system

For a circuit `C` (`MerkleWE.Circuit`) with `n` inputs and `g` gates:

* **Columns** (`Col C`, `M = 2(n+g) + 4g` of them, `card_col`):
  `wire w v` claims "wire `w` has value `v`", and `gate i a b` claims
  "gate `i` reads `(a, b)`".
* **Rows** (`Row C`), each with a column set `cols r` and a target bit
  `target r`:
  * `wireGroup w`: columns `{wire w 0, wire w 1}`, target `1`;
  * `gateGroup i`: columns `{gate i a b | a, b}`, target `1`;
  * `cons i p v` for a *position* `p ∈ {A, B, Out}` and `v : Bool`: columns
    `{wire (wire_p i) v} ∪ {gate i a b | val_p(a, b) = v}`, target `0`, where
    `wire_A = inA i`, `wire_B = inB i`, `wire_Out = n + i`, `val_A(a,b) = a`,
    `val_B(a,b) = b`, `val_Out(a,b) = op i a b`. Rows are keyed by position, so
    when `inA i = inB i` the `A` and `B` rows are distinct rows;
  * `pin`: columns `{wire out 1}`, target `1`.
* A set `S` of columns is a **solution** (`IsSolution`) iff
  `|S ∩ cols r| ≡ target r (mod 2)` for every row `r`. This is the row-wise
  reading of `∑_{c∈S} a_c = s` over `𝔽₂` (`isSolution_iff_sum`), where `a_c` is
  the indicator vector of the rows containing `c` (`colVec`) and `s` is the
  target vector (`targetVec`, nonzero by `targetVec_ne_zero`).

## Results

* `support_isSolution`, `support_card`: **completeness** (Definition 3.15). The
  honest columns of a satisfying input form a solution of size exactly
  `k = n + 2g`.
* `solution_card_ge`, `solution_card_parity`: every solution has at least `k`
  columns, and its size has the parity of `k`.
* `decode_sound`: **soundness and decoding** (Definition 3.15, Lemma 3.16
  "Decoding"). Reading the input wires off any solution with fewer than
  `K = k + 2` columns gives a satisfying input. `unsat_solution_card` is the
  soundness corollary: on an unsatisfiable circuit every solution has at least
  `K` columns.
* `gadget_not_mem_span`, `gadget_extract`: the gadget plugged into §4.4 and
  §4.5 (`MerkleWE.Construction`). `MerkleWE.Scheme` restates the whole chain for
  a numbered matrix `A ∈ 𝔽₂^{ℓ×M}`, and `MerkleWE.Examples` checks the
  definitions on one-gate circuits by evaluation.

## Proof outline

Every column lies in exactly one group row (`Col.group`), so the one-hot
parity argument (`MerkleWE.Partition`) applies: a solution meets every group
oddly, hence has `≥ k` columns of parity `k`, and one with `< k + 2` columns
meets every group exactly once (`solution_eq_labelSet`). Such a set is the set
of columns of a *labeling* (a value for every wire and an input pair for every
gate). A labeling's column set is a solution iff the labeling is *consistent*
(`isSolution_labelSet_iff`): each gate's recorded inputs agree with the wire
values, the gate's output wire agrees with its truth table, and the output wire
is `1`. Strong induction on the wire index (`consistent_wireVal`) shows that a
consistent labeling is the honest evaluation of its own input wires.
-/

namespace MerkleWE

open Circuit

/-! ### Columns and rows -/

/-- The columns of the gadget for circuit `C`. -/
inductive Col (C : Circuit) where
  /-- "Wire `w` has value `v`." -/
  | wire (w : Fin (C.n + C.g)) (v : Bool)
  /-- "Gate `i` reads inputs `(a, b)`." -/
  | gate (i : Fin C.g) (a b : Bool)
  deriving DecidableEq, Fintype

/-- The three positions of a gate: first input, second input, output. -/
inductive Pos where
  | A
  | B
  | Out
  deriving DecidableEq, Fintype

/-- The rows of the gadget for circuit `C`. -/
inductive Row (C : Circuit) where
  /-- Exactly one value per wire (odd, in fact). -/
  | wireGroup (w : Fin (C.n + C.g))
  /-- Exactly one input pair per gate (odd, in fact). -/
  | gateGroup (i : Fin C.g)
  /-- Consistency of gate `i` at position `p` for value `v`. -/
  | cons (i : Fin C.g) (p : Pos) (v : Bool)
  /-- The output wire is `1`. -/
  | pin
  deriving DecidableEq, Fintype

/-- The wire at position `p` of gate `i`: `inA i`, `inB i`, or `n + i`. -/
def Pos.wire (C : Circuit) (i : Fin C.g) : Pos → Fin (C.n + C.g)
  | .A => C.wireA i
  | .B => C.wireB i
  | .Out => C.wireOut i

/-- The value at position `p` of gate `i` when it reads `(a, b)`:
`a`, `b`, or `op i a b`. -/
def Pos.val (C : Circuit) (i : Fin C.g) : Pos → Bool → Bool → Bool
  | .A => fun a _ => a
  | .B => fun _ b => b
  | .Out => C.op i

variable {C : Circuit}

/-- Column `c` lies in row `r`. -/
def Mem : Row C → Col C → Prop
  | .wireGroup w, .wire w' _ => w' = w
  | .wireGroup _, .gate _ _ _ => False
  | .gateGroup _, .wire _ _ => False
  | .gateGroup i, .gate i' _ _ => i' = i
  | .cons i p v, .wire w v' => w = Pos.wire C i p ∧ v' = v
  | .cons i p v, .gate i' a b => i' = i ∧ Pos.val C i p a b = v
  | .pin, .wire w v => w = C.out ∧ v = true
  | .pin, .gate _ _ _ => False

instance (r : Row C) (c : Col C) : Decidable (Mem r c) := by
  cases r <;> cases c <;> dsimp only [Mem] <;> infer_instance

/-- The set of columns of row `r`. -/
def cols (r : Row C) : Finset (Col C) := Finset.univ.filter (Mem r)

/-- The target bit of row `r`: `0` for consistency rows, `1` otherwise. -/
def target : Row C → ℕ
  | .cons _ _ _ => 0
  | _ => 1

/-- `S` is a solution: it meets every row in a number of columns with the
parity of the row's target. This is `∑_{c∈S} a_c = s` read row by row
(`isSolution_iff_sum`). -/
def IsSolution (S : Finset (Col C)) : Prop :=
  ∀ r : Row C, (S ∩ cols r).card % 2 = target r

instance (S : Finset (Col C)) : Decidable (IsSolution S) :=
  inferInstanceAs (Decidable (∀ r : Row C, (S ∩ cols r).card % 2 = target r))

/-- Definition 3.14 for the gadget: the columns of row `r` are those in `r`. -/
@[simp] theorem mem_cols {r : Row C} {c : Col C} : c ∈ cols r ↔ Mem r c := by
  simp [cols]

/-- Definition of the `wireGroup` rows: `{wire w 0, wire w 1}`. -/
theorem cols_wireGroup (w : Fin (C.n + C.g)) :
    cols (.wireGroup w) = {Col.wire w false, Col.wire w true} := by
  ext c; cases c with
  | wire w' v => cases v <;> simp [Mem, eq_comm]
  | gate i a b => simp [Mem]

/-- Definition of the `gateGroup` rows: the four columns `gate i a b`. -/
theorem mem_cols_gateGroup (i : Fin C.g) (c : Col C) :
    c ∈ cols (.gateGroup i) ↔ ∃ a b, c = Col.gate i a b := by
  cases c <;> simp [Mem, eq_comm]

/-- Definition of the consistency rows:
`{wire (wire_p i) v} ∪ {gate i a b | val_p(a, b) = v}`. -/
theorem mem_cols_cons (i : Fin C.g) (p : Pos) (v : Bool) (c : Col C) :
    c ∈ cols (.cons i p v) ↔
      c = Col.wire (Pos.wire C i p) v ∨ ∃ a b, c = Col.gate i a b ∧ Pos.val C i p a b = v := by
  cases c with
  | wire w v' => simp [Mem]
  | gate i' a b =>
    simp only [mem_cols, Mem, reduceCtorEq, false_or, Col.gate.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, b, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨a', b', ⟨rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

/-- Definition of the `pin` row: `{wire out 1}`. -/
theorem cols_pin : cols (.pin : Row C) = {Col.wire C.out true} := by
  ext c; cases c <;> simp [Mem]

/-! ### Sizes -/

/-- Columns as a sum type. -/
def Col.equiv (C : Circuit) : Col C ≃ (Fin (C.n + C.g) × Bool) ⊕ (Fin C.g × Bool × Bool) where
  toFun
    | .wire w v => .inl (w, v)
    | .gate i a b => .inr (i, a, b)
  invFun
    | .inl (w, v) => .wire w v
    | .inr (i, a, b) => .gate i a b
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨w, v⟩ | ⟨i, a, b⟩ <;> rfl

/-- Rows as a sum type. -/
def Row.equiv (C : Circuit) :
    Row C ≃ Fin (C.n + C.g) ⊕ Fin C.g ⊕ (Fin C.g × Pos × Bool) ⊕ Unit where
  toFun
    | .wireGroup w => .inl w
    | .gateGroup i => .inr (.inl i)
    | .cons i p v => .inr (.inr (.inl (i, p, v)))
    | .pin => .inr (.inr (.inr ()))
  invFun
    | .inl w => .wireGroup w
    | .inr (.inl i) => .gateGroup i
    | .inr (.inr (.inl (i, p, v))) => .cons i p v
    | .inr (.inr (.inr ())) => .pin
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with w | i | ⟨i, p, v⟩ | ⟨⟩ <;> rfl

/-- Definition 3.15 for the gadget: it has `M = 2(n + g) + 4g` columns. -/
theorem card_col (C : Circuit) : Fintype.card (Col C) = 2 * (C.n + C.g) + 4 * C.g := by
  rw [Fintype.card_congr (Col.equiv C)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Definition 3.14 for the gadget: `A` has `ℓ = (n + g) + g + 6g + 1` rows. -/
theorem card_row (C : Circuit) : Fintype.card (Row C) = (C.n + C.g) + C.g + 6 * C.g + 1 := by
  rw [Fintype.card_congr (Row.equiv C)]
  have hpos : Fintype.card Pos = 3 := rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hpos,
    Fintype.card_unit]
  ring

/-! ### Groups -/

/-- The group of a column: its wire, or its gate. Every column lies in exactly
one group row (`inter_wireGroup`, `inter_gateGroup`). -/
def Col.group : Col C → Fin (C.n + C.g) ⊕ Fin C.g
  | .wire w _ => .inl w
  | .gate i _ _ => .inr i

/-- Gadget soundness (Definition 3.15): the `wireGroup w` row of the gadget is
the group of wire `w`. -/
theorem inter_wireGroup (S : Finset (Col C)) (w : Fin (C.n + C.g)) :
    S ∩ cols (.wireGroup w) = S.filter fun c => c.group = .inl w := by
  ext c; cases c <;> simp [Mem, Col.group]

/-- Gadget soundness (Definition 3.15): the `gateGroup i` row of the gadget is
the group of gate `i`. -/
theorem inter_gateGroup (S : Finset (Col C)) (i : Fin C.g) :
    S ∩ cols (.gateGroup i) = S.filter fun c => c.group = .inr i := by
  ext c; cases c <;> simp [Mem, Col.group]

/-- Definition 3.15 for the gadget: the number of groups is the completeness
threshold `k = n + 2g`. -/
theorem card_groups (C : Circuit) : Fintype.card (Fin (C.n + C.g) ⊕ Fin C.g) = C.n + 2 * C.g := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- Gadget soundness (Definition 3.15): a solution meets every group in an odd
number of columns, because the group rows have target `1`. -/
theorem odd_group {S : Finset (Col C)} (hS : IsSolution S) (b : Fin (C.n + C.g) ⊕ Fin C.g) :
    Odd (S.filter fun c => c.group = b).card := by
  rcases b with w | i
  · have h := hS (.wireGroup w)
    rw [inter_wireGroup] at h
    exact Nat.odd_iff.2 h
  · have h := hS (.gateGroup i)
    rw [inter_gateGroup] at h
    exact Nat.odd_iff.2 h

/-- **Lower bound on solutions (Definition 3.15).** Every solution of the gadget has at least
`k = n + 2g` columns (one per group). -/
theorem solution_card_ge {S : Finset (Col C)} (hS : IsSolution S) : C.n + 2 * C.g ≤ S.card := by
  have := (partition_card Col.group S (odd_group hS)).1
  rwa [card_groups] at this

/-- **Parity of solutions (Definition 3.15, threshold `K`).** Every solution of
the gadget has the parity of `k = n + 2g`. Hence no solution has `k + 1`
columns, and the soundness threshold is `K = k + 2`. -/
theorem solution_card_parity {S : Finset (Col C)} (hS : IsSolution S) :
    S.card % 2 = (C.n + 2 * C.g) % 2 := by
  have := (partition_card Col.group S (odd_group hS)).2
  rwa [card_groups] at this

/-! ### Labelings -/

/-- A labeling assigns a value to every wire and an input pair to every gate. -/
structure Labeling (C : Circuit) where
  /-- The value of each wire. -/
  wire : Fin (C.n + C.g) → Bool
  /-- The first input recorded for each gate. -/
  inA : Fin C.g → Bool
  /-- The second input recorded for each gate. -/
  inB : Fin C.g → Bool

/-- Column `c` agrees with labeling `L`. -/
def Labeled (L : Labeling C) : Col C → Prop
  | .wire w v => v = L.wire w
  | .gate i a b => a = L.inA i ∧ b = L.inB i

instance (L : Labeling C) : DecidablePred (Labeled L) := fun c => by
  cases c <;> dsimp only [Labeled] <;> infer_instance

/-- The column set of a labeling: one column per group. -/
def labelSet (L : Labeling C) : Finset (Col C) := Finset.univ.filter (Labeled L)

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
contains `wire w v` iff it gives wire `w` the value `v`. -/
@[simp] theorem mem_labelSet_wire (L : Labeling C) (w : Fin (C.n + C.g)) (v : Bool) :
    Col.wire w v ∈ labelSet L ↔ v = L.wire w := by
  simp [labelSet, Labeled]

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
contains `gate i a b` iff it records the inputs `(a, b)` for gate `i`. -/
@[simp] theorem mem_labelSet_gate (L : Labeling C) (i : Fin C.g) (a b : Bool) :
    Col.gate i a b ∈ labelSet L ↔ a = L.inA i ∧ b = L.inB i := by
  simp [labelSet, Labeled]

/-- A labeling is consistent if every gate's recorded inputs agree with the
values of its input wires and its output wire carries `op i` of them. -/
def Labeling.Consistent (L : Labeling C) : Prop :=
  ∀ i p, L.wire (Pos.wire C i p) = Pos.val C i p (L.inA i) (L.inB i)

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
meets the group row of wire `w` in exactly one column. -/
theorem labelSet_inter_wireGroup (L : Labeling C) (w : Fin (C.n + C.g)) :
    labelSet L ∩ cols (.wireGroup w) = {Col.wire w (L.wire w)} := by
  ext c; cases c with
  | wire w' v =>
    simp only [Finset.mem_inter, mem_labelSet_wire, mem_cols, Mem, Finset.mem_singleton,
      Col.wire.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | gate i a b => simp [Mem]

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
meets the group row of gate `i` in exactly one column. -/
theorem labelSet_inter_gateGroup (L : Labeling C) (i : Fin C.g) :
    labelSet L ∩ cols (.gateGroup i) = {Col.gate i (L.inA i) (L.inB i)} := by
  ext c; cases c with
  | wire w v => simp [Mem]
  | gate i' a b =>
    simp only [Finset.mem_inter, mem_labelSet_gate, mem_cols, Mem, Finset.mem_singleton,
      Col.gate.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
meets the consistency row `(i, p, v)` once for the wire if the wire at position
`p` has value `v`, and once more for the gate if the gate's value at position `p`
is `v`. -/
theorem labelSet_inter_cons (L : Labeling C) (i : Fin C.g) (p : Pos) (v : Bool) :
    (labelSet L ∩ cols (.cons i p v)).card =
      (if L.wire (Pos.wire C i p) = v then 1 else 0) +
        (if Pos.val C i p (L.inA i) (L.inB i) = v then 1 else 0) := by
  have hset : labelSet L ∩ cols (.cons i p v) =
      (if L.wire (Pos.wire C i p) = v then {Col.wire (Pos.wire C i p) v} else ∅) ∪
        (if Pos.val C i p (L.inA i) (L.inB i) = v then {Col.gate i (L.inA i) (L.inB i)} else ∅) := by
    ext c; cases c with
    | wire w v' =>
      simp only [Finset.mem_inter, mem_labelSet_wire, mem_cols, Mem, Finset.mem_union]
      split_ifs with h1 h2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
        Col.wire.injEq, reduceCtorEq, or_false] <;>
        constructor <;> (try rintro ⟨rfl, rfl, rfl⟩) <;> simp_all
    | gate i' a b =>
      simp only [Finset.mem_inter, mem_labelSet_gate, mem_cols, Mem, Finset.mem_union]
      split_ifs with h1 h2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
        Col.gate.injEq, reduceCtorEq, or_false, false_or] <;>
        constructor <;> (try rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩) <;> simp_all
  rw [hset, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- Gadget completeness and decoding (Definition 3.15, Lemma 3.16): a labeling
meets the `pin` row iff it puts `1` on the output wire. -/
theorem labelSet_inter_pin (L : Labeling C) :
    (labelSet L ∩ cols .pin).card = if L.wire C.out = true then 1 else 0 := by
  rw [cols_pin]
  split_ifs with h
  · rw [Finset.inter_singleton_of_mem (by simp [h]), Finset.card_singleton]
  · rw [Finset.inter_singleton_of_notMem (by simpa using Ne.symm h), Finset.card_empty]

/-- **Definition 3.15 / Lemma 3.16 for the gadget: the column set of a labeling
is a solution iff the labeling is consistent and puts `1` on the output wire.**
Completeness uses `←`, soundness and decoding use `→`. -/
theorem isSolution_labelSet_iff (L : Labeling C) :
    IsSolution (labelSet L) ↔ L.Consistent ∧ L.wire C.out = true := by
  -- Two indicator bits sum to an even number iff the bits agree.
  have key : ∀ x y : Bool,
      ((if x = true then 1 else 0) + (if y = true then 1 else 0)) % 2 = 0 → x = y := by decide
  have key' : ∀ x v : Bool, ((if x = v then 1 else 0) + (if x = v then 1 else 0)) % 2 = 0 := by
    decide
  constructor
  · intro hS
    refine ⟨fun i p => ?_, ?_⟩
    · have h := hS (.cons i p true)
      rw [labelSet_inter_cons] at h
      exact key _ _ h
    · have h := hS .pin
      rw [labelSet_inter_pin] at h
      by_contra hne
      rw [if_neg hne] at h
      simp [target] at h
  · rintro ⟨hcons, hpin⟩ r
    cases r with
    | wireGroup w => rw [labelSet_inter_wireGroup]; rfl
    | gateGroup i => rw [labelSet_inter_gateGroup]; rfl
    | cons i p v => rw [labelSet_inter_cons, hcons i p]; exact key' _ _
    | pin => rw [labelSet_inter_pin, if_pos hpin]; rfl

/-- Definition 3.15 (completeness threshold) for the gadget: a labeling meets
every group exactly once. -/
theorem labelSet_group (L : Labeling C) (b : Fin (C.n + C.g) ⊕ Fin C.g) :
    ((labelSet L).filter fun c => c.group = b).card = 1 := by
  rcases b with w | i
  · rw [← inter_wireGroup, labelSet_inter_wireGroup, Finset.card_singleton]
  · rw [← inter_gateGroup, labelSet_inter_gateGroup, Finset.card_singleton]

/-- Definition 3.15 (completeness threshold) for the gadget: the column set of
a labeling has exactly `k = n + 2g` columns. -/
theorem labelSet_card (L : Labeling C) : (labelSet L).card = C.n + 2 * C.g := by
  rw [card_eq_sum_fibers Col.group (labelSet L)]
  simp only [labelSet_group, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact card_groups C

/-- Lemma 3.16 (decoding) for the gadget: a set that meets every group exactly
once is the column set of a labeling. -/
theorem eq_labelSet_of_group (S : Finset (Col C))
    (h1 : ∀ b, (S.filter fun c => c.group = b).card = 1) : ∃ L : Labeling C, S = labelSet L := by
  have hw : ∀ w, ∃ v₀ : Bool, ∀ v, Col.wire w v ∈ S ↔ v = v₀ := by
    intro w
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (h1 (.inl w))
    have hcmem : c ∈ S.filter fun c => c.group = .inl w := by rw [hc]; exact Finset.mem_singleton_self c
    rw [Finset.mem_filter] at hcmem
    cases c with
    | gate i a b => simp [Col.group] at hcmem
    | wire w' v₀ =>
      obtain ⟨-, hw'⟩ := hcmem
      simp only [Col.group, Sum.inl.injEq] at hw'
      subst hw'
      refine ⟨v₀, fun v => ?_⟩
      have := congrArg (Col.wire w' v ∈ ·) hc
      simpa [Col.group] using this
  have hg : ∀ i, ∃ ab : Bool × Bool, ∀ a b, Col.gate i a b ∈ S ↔ a = ab.1 ∧ b = ab.2 := by
    intro i
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (h1 (.inr i))
    have hcmem : c ∈ S.filter fun c => c.group = .inr i := by rw [hc]; exact Finset.mem_singleton_self c
    rw [Finset.mem_filter] at hcmem
    cases c with
    | wire w v => simp [Col.group] at hcmem
    | gate i' a₀ b₀ =>
      obtain ⟨-, hi'⟩ := hcmem
      simp only [Col.group, Sum.inr.injEq] at hi'
      subst hi'
      refine ⟨(a₀, b₀), fun a b => ?_⟩
      have := congrArg (Col.gate i' a b ∈ ·) hc
      simpa [Col.group] using this
  choose σ hσ using hw
  choose γ hγ using hg
  refine ⟨⟨σ, fun i => (γ i).1, fun i => (γ i).2⟩, ?_⟩
  ext c; cases c with
  | wire w v => rw [hσ, mem_labelSet_wire]
  | gate i a b => rw [hγ, mem_labelSet_gate]

/-- **One-hot solutions (Lemma 3.16, decoding).** A solution with fewer than `K
= k + 2` columns is the column set of a labeling. -/
theorem solution_eq_labelSet {S : Finset (Col C)} (hS : IsSolution S)
    (hcard : S.card < C.n + 2 * C.g + 2) : ∃ L : Labeling C, S = labelSet L := by
  apply eq_labelSet_of_group
  intro b
  exact partition_exact Col.group S (odd_group hS) (by rwa [card_groups]) b

/-- **A consistent labeling is an honest evaluation (Lemma 3.16, decoding).** If `L` is consistent,
every wire carries the value that the circuit computes on the input wires of
`L`. Proved by strong induction on the wire index. -/
theorem consistent_wireVal (L : Labeling C) (hL : L.Consistent) (w : Fin (C.n + C.g)) :
    L.wire w = C.wireVal (fun j => L.wire (C.inputWire j)) w := by
  set x : Fin C.n → Bool := fun j => L.wire (C.inputWire j)
  suffices h : ∀ m, ∀ w : Fin (C.n + C.g), (w : ℕ) = m → L.wire w = C.wireVal x m from
    h w w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw
    rcases C.wire_cases w with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · -- An input wire.
      simp only [inputWire_val] at hw
      subst hw
      rw [C.wireVal_input]
    · -- The output wire of gate `i`: use consistency at all three positions.
      simp only [wireOut_val] at hw
      subst hw
      have hA := hL i .A
      have hB := hL i .B
      have hO := hL i .Out
      simp only [Pos.wire, Pos.val] at hA hB hO
      have ihA := ih (C.inA i) (by have := C.hA i; omega) (C.wireA i) rfl
      have ihB := ih (C.inB i) (by have := C.hB i; omega) (C.wireB i) rfl
      rw [C.wireVal_gate, ← ihA, ← ihB, hA, hB, hO]

/-! ### Support, decoding, and the main theorems -/

/-- The honest labeling of input `x`: every wire carries its value, and every
gate records the values of its input wires. -/
def honest (C : Circuit) (x : Fin C.n → Bool) : Labeling C where
  wire w := C.wireVal x w
  inA i := C.wireVal x (C.inA i)
  inB i := C.wireVal x (C.inB i)

/-- `Support(C, x)` (Definition 3.15): the honest columns
`{wire w (wireVal x w)} ∪ {gate i (wireVal x (inA i)) (wireVal x (inB i))}`. -/
def support (C : Circuit) (x : Fin C.n → Bool) : Finset (Col C) := labelSet (honest C x)

/-- `Support(C, x)` (Definition 3.15) written out as the union of the honest wire columns and the
honest gate columns. -/
theorem support_eq (C : Circuit) (x : Fin C.n → Bool) :
    support C x = (Finset.univ.image fun w => Col.wire w (C.wireVal x w)) ∪
      (Finset.univ.image fun i => Col.gate i (C.wireVal x (C.inA i)) (C.wireVal x (C.inB i))) := by
  ext c; cases c <;> simp [support, honest, eq_comm]

/-- The decoder (Lemma 3.16, "Decoding"): input bit `j` is `1` iff the column
`wire j 1` is in `S`. -/
def decode (C : Circuit) (S : Finset (Col C)) : Fin C.n → Bool :=
  fun j => decide (Col.wire (C.inputWire j) true ∈ S)

/-- Decoding (Lemma 3.16): on the column set of a labeling, the decoder reads
the labeling's input wires. -/
theorem decode_labelSet (L : Labeling C) : decode C (labelSet L) = fun j => L.wire (C.inputWire j) := by
  funext j
  simp only [decode, mem_labelSet_wire]
  cases L.wire (C.inputWire j) <;> rfl

/-- Completeness (Definition 3.15) for the gadget: the honest labeling of any
input is consistent. -/
theorem honest_consistent (x : Fin C.n → Bool) : (honest C x).Consistent := by
  intro i p
  cases p with
  | A => rfl
  | B => rfl
  | Out => exact C.wireVal_gate x i

/-- **Completeness (Definition 3.15).** If `C(x) = 1`, the honest columns form
a solution. -/
theorem support_isSolution (x : Fin C.n → Bool) (hx : C.eval x = true) :
    IsSolution (support C x) :=
  (isSolution_labelSet_iff _).2 ⟨honest_consistent x, hx⟩

/-- **Completeness threshold (Definition 3.15).** The support has exactly
`k = n + 2g` columns. -/
theorem support_card (C : Circuit) (x : Fin C.n → Bool) : (support C x).card = C.n + 2 * C.g :=
  labelSet_card _

/-- Lemma 3.16 (decoding) for the gadget: decoding the support of `x` recovers
`x`. -/
theorem decode_support (C : Circuit) (x : Fin C.n → Bool) : decode C (support C x) = x := by
  rw [support, decode_labelSet]
  funext j
  exact C.wireVal_input x j

/-- **Soundness with `K = k + 2`, and decoding (Definition 3.15; Lemma 3.16,
"Decoding").** Reading the input wires off a solution with fewer than
`n + 2g + 2` columns gives a satisfying input. -/
theorem decode_sound {S : Finset (Col C)} (hS : IsSolution S)
    (hcard : S.card < C.n + 2 * C.g + 2) : C.eval (decode C S) = true := by
  obtain ⟨L, rfl⟩ := solution_eq_labelSet hS hcard
  obtain ⟨hcons, hpin⟩ := (isSolution_labelSet_iff L).1 hS
  rw [decode_labelSet, Circuit.eval, ← consistent_wireVal L hcons C.out, hpin]

/-- **Soundness (Definition 3.15).** If `C` is unsatisfiable, every solution
has at least `K = n + 2g + 2` columns. -/
theorem unsat_solution_card (hunsat : ∀ x, C.eval x = false) {S : Finset (Col C)}
    (hS : IsSolution S) : C.n + 2 * C.g + 2 ≤ S.card := by
  by_contra h
  have := decode_sound hS (by omega)
  rw [hunsat] at this
  exact Bool.false_ne_true this

/-! ### The gadget as a matrix over `𝔽₂` -/

/-- Column `a_c` of the matrix: the indicator vector of the rows containing `c`. -/
def colVec (c : Col C) : Row C → ZMod 2 := fun r => if Mem r c then 1 else 0

/-- The target vector `s`. -/
def targetVec (C : Circuit) : Row C → ZMod 2 := fun r => (target r : ℕ)

/-- **Definition 3.14 for the gadget.** The row-wise parity condition
`IsSolution S` is exactly `∑_{c∈S} a_c = s` over `𝔽₂`. -/
theorem isSolution_iff_sum (S : Finset (Col C)) :
    IsSolution S ↔ ∑ c ∈ S, colVec c = targetVec C := by
  have hrow : ∀ r : Row C, (∑ c ∈ S, colVec c) r = ((S ∩ cols r).card : ZMod 2) := by
    intro r
    rw [Finset.sum_apply]
    simp only [colVec]
    rw [Finset.sum_boole]
    congr 2
    ext c
    simp
  have htarget : ∀ r : Row C, target r % 2 = target r := by
    intro r; cases r <;> rfl
  rw [funext_iff]
  refine forall_congr' fun r => ?_
  rw [hrow, targetVec, ZMod.natCast_eq_natCast_iff' _ _ 2, htarget]

/-- The target vector is nonzero (Definition 3.15), because of the `pin` row. -/
theorem targetVec_ne_zero (C : Circuit) : targetVec C ≠ 0 := by
  intro h
  have := congrFun h .pin
  simp [targetVec, target] at this

/-- **§4.4 for the gadget.** If `C` is unsatisfiable, no set `U` of fewer than
`K = n + 2g + 2` columns spans the target: `s ∉ span{a_c : c ∈ U}`. By
Lemma 3.13 the shares on `U` then reveal nothing about the message. -/
theorem gadget_not_mem_span (hunsat : ∀ x, C.eval x = false) (U : Finset (Col C))
    (hU : U.card < C.n + 2 * C.g + 2) :
    targetVec C ∉ Submodule.span (ZMod 2) (colVec '' (U : Set (Col C))) :=
  not_mem_span_of_card_lt colVec (targetVec C) U
    (fun S hS => unsat_solution_card hunsat ((isSolution_iff_sum S).2 hS)) hU

/-- **§4.5 for the gadget (extraction).** If the solved columns `U` number fewer
than `K = n + 2g + 2` and span the target, there is a solution `S ⊆ U`, and
decoding it gives a satisfying input. -/
theorem gadget_extract (U : Finset (Col C)) (hU : U.card < C.n + 2 * C.g + 2)
    (hspan : targetVec C ∈ Submodule.span (ZMod 2) (colVec '' (U : Set (Col C)))) :
    ∃ S ⊆ U, IsSolution S ∧ C.eval (decode C S) = true := by
  obtain ⟨S, hSU, hS, hcard⟩ := extract_solution colVec (targetVec C) U hspan
  have hsol := (isSolution_iff_sum S).2 hS
  exact ⟨S, hSU, hsol, decode_sound hsol (by omega)⟩

end MerkleWE
