import MerkleWE.Scheme

/-!
# The Rust layout of the gadget matrix

`MerkleWE.Scheme` proves correctness, soundness, privacy and extraction for
*every* numbering of the gadget's columns and rows. This file fixes the
numbering used by the Rust implementation (`gadget.rs`), proves it is a
bijection, and instantiates the Scheme theorems with it.

With `W = n + g` wires:

* columns (`rustCol C : Col C ≃ Fin (2W + 4g)`):
  * `wire w v ↦ 2w + v`,
  * `gate i a b ↦ 2W + 4i + 2a + b`;
* rows (`rustRow C : Row C ≃ Fin (n + 8g + 1)`):
  * `wireGroup w ↦ w`,
  * `gateGroup i ↦ W + i`,
  * `cons i p v ↦ W + g + 6i + 2p + v` with `A = 0`, `B = 1`, `Out = 2`,
  * `pin ↦ W + 7g`.

Booleans are read as `0`/`1` (`Bool.toNat`).

`rustEntry C r c` and `rustTarget C r` are the decidable predicates on
natural-number indices that the Rust test (and `MerkleWE/Export.lean`, which
prints the golden file) evaluates: decode the indices, then test `Mem` and the
row target. `rust_entry_iff` and `rust_target_iff` show that they are exactly
the entries of the numbered matrix `A` and target `s` used in the Scheme
theorems, and `rustTarget_eq` shows that the target is `1` exactly on the rows
below `W + g` and on the `pin` row.
-/

namespace MerkleWE

variable {C : Circuit}

/-! ### Positions as numbers -/

/-- The number of a position: `A = 0`, `B = 1`, `Out = 2`. -/
def Pos.idx : Pos → ℕ
  | .A => 0
  | .B => 1
  | .Out => 2

/-- The position with number `k` (`Out` for `k ≥ 2`). -/
def Pos.ofIdx : ℕ → Pos
  | 0 => .A
  | 1 => .B
  | _ => .Out

/-- Rust layout (helper): position numbers are below `3`. -/
theorem Pos.idx_le (p : Pos) : p.idx ≤ 2 := by cases p <;> decide

/-- Rust layout (helper): decoding a position number recovers the position. -/
theorem Pos.ofIdx_idx (p : Pos) : Pos.ofIdx p.idx = p := by cases p <;> rfl

/-- Rust layout (helper): encoding a decoded position number below `3` recovers
the number. -/
theorem Pos.idx_ofIdx (k : ℕ) (hk : k ≤ 2) : (Pos.ofIdx k).idx = k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl

/-- Rust layout (helper): a bit read back from its number. -/
theorem decide_toNat_eq_one (v : Bool) : decide (v.toNat = 1) = v := by cases v <;> rfl

/-- Rust layout (helper): the number of the bit `x = 1`, for `x ≤ 1`. -/
theorem toNat_decide_eq_one (x : ℕ) (hx : x ≤ 1) : (decide (x = 1)).toNat = x := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl

/-! ### Columns -/

/-- The Rust number of a column: `wire w v ↦ 2w + v`,
`gate i a b ↦ 2W + 4i + 2a + b`. -/
def colIdx (C : Circuit) : Col C → Fin (2 * (C.n + C.g) + 4 * C.g)
  | .wire w v => ⟨2 * w + v.toNat, by have := w.isLt; have := Bool.toNat_le v; omega⟩
  | .gate i a b => ⟨2 * (C.n + C.g) + (4 * i + 2 * a.toNat + b.toNat), by
      have := i.isLt; have := Bool.toNat_le a; have := Bool.toNat_le b; omega⟩

/-- The column with Rust number `m`. -/
def colOfIdx (C : Circuit) (m : Fin (2 * (C.n + C.g) + 4 * C.g)) : Col C :=
  if h : (m : ℕ) < 2 * (C.n + C.g) then
    .wire ⟨(m : ℕ) / 2, by omega⟩ (decide ((m : ℕ) % 2 = 1))
  else
    .gate ⟨((m : ℕ) - 2 * (C.n + C.g)) / 4, by have := m.isLt; omega⟩
      (decide (((m : ℕ) - 2 * (C.n + C.g)) % 4 / 2 = 1))
      (decide (((m : ℕ) - 2 * (C.n + C.g)) % 2 = 1))

/-- **Rust layout of the columns** (Definition 3.15, `M = 2(n+g) + 4g`): the
numbering `wire w v ↦ 2w + v`, `gate i a b ↦ 2W + 4i + 2a + b` is a bijection
onto `Fin (2W + 4g)`. -/
def rustCol (C : Circuit) : Col C ≃ Fin (2 * (C.n + C.g) + 4 * C.g) where
  toFun := colIdx C
  invFun := colOfIdx C
  left_inv c := by
    cases c with
    | wire w v =>
      have hw := w.isLt
      have hv := Bool.toNat_le v
      simp only [colIdx, colOfIdx]
      rw [dif_pos (by omega)]
      simp only [Col.wire.injEq]
      refine ⟨Fin.ext (by simp only; omega), ?_⟩
      simp only [show (2 * (w : ℕ) + v.toNat) % 2 = v.toNat by omega, decide_toNat_eq_one]
    | gate i a b =>
      have ha := Bool.toNat_le a
      have hb := Bool.toNat_le b
      simp only [colIdx, colOfIdx]
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel_left, Col.gate.injEq]
      refine ⟨Fin.ext (by simp only; omega), ?_, ?_⟩
      · rw [show (4 * (i : ℕ) + 2 * a.toNat + b.toNat) % 4 / 2 = a.toNat by omega,
          decide_toNat_eq_one]
      · rw [show (4 * (i : ℕ) + 2 * a.toNat + b.toNat) % 2 = b.toNat by omega,
          decide_toNat_eq_one]
  right_inv m := by
    have hm := m.isLt
    unfold colOfIdx
    split_ifs with h
    · apply Fin.ext
      simp only [colIdx]
      rw [toNat_decide_eq_one _ (by omega)]
      omega
    · apply Fin.ext
      simp only [colIdx]
      rw [toNat_decide_eq_one _ (by omega), toNat_decide_eq_one _ (by omega)]
      omega

/-- Rust layout: `wire w v` has number `2w + v`. -/
@[simp] theorem rustCol_wire (w : Fin (C.n + C.g)) (v : Bool) :
    (rustCol C (.wire w v) : ℕ) = 2 * w + v.toNat := rfl

/-- Rust layout: `gate i a b` has number `2W + 4i + 2a + b`. -/
@[simp] theorem rustCol_gate (i : Fin C.g) (a b : Bool) :
    (rustCol C (.gate i a b) : ℕ) = 2 * (C.n + C.g) + (4 * i + 2 * a.toNat + b.toNat) := rfl

/-! ### Rows -/

/-- The Rust number of a row: `wireGroup w ↦ w`, `gateGroup i ↦ W + i`,
`cons i p v ↦ W + g + 6i + 2p + v`, `pin ↦ W + 7g`. -/
def rowIdx (C : Circuit) : Row C → Fin (C.n + 8 * C.g + 1)
  | .wireGroup w => ⟨w, by have := w.isLt; omega⟩
  | .gateGroup i => ⟨C.n + C.g + i, by have := i.isLt; omega⟩
  | .cons i p v => ⟨C.n + C.g + C.g + (6 * i + 2 * p.idx + v.toNat), by
      have := i.isLt; have := p.idx_le; have := Bool.toNat_le v; omega⟩
  | .pin => ⟨C.n + C.g + 7 * C.g, by omega⟩

/-- The row with Rust number `r`. -/
def rowOfIdx (C : Circuit) (r : Fin (C.n + 8 * C.g + 1)) : Row C :=
  if h1 : (r : ℕ) < C.n + C.g then .wireGroup ⟨r, h1⟩
  else if h2 : (r : ℕ) < C.n + C.g + C.g then .gateGroup ⟨r - (C.n + C.g), by omega⟩
  else if h3 : (r : ℕ) < C.n + C.g + C.g + 6 * C.g then
    .cons ⟨(r - (C.n + C.g + C.g)) / 6, by omega⟩ (Pos.ofIdx ((r - (C.n + C.g + C.g)) % 6 / 2))
      (decide ((r - (C.n + C.g + C.g)) % 2 = 1))
  else .pin

/-- **Rust layout of the rows** (Definition 3.14, `ℓ = n + 8g + 1`): the
numbering `wireGroup w ↦ w`, `gateGroup i ↦ W + i`,
`cons i p v ↦ W + g + 6i + 2p + v`, `pin ↦ W + 7g` is a bijection onto
`Fin (n + 8g + 1)`. -/
def rustRow (C : Circuit) : Row C ≃ Fin (C.n + 8 * C.g + 1) where
  toFun := rowIdx C
  invFun := rowOfIdx C
  left_inv r := by
    cases r with
    | wireGroup w =>
      have hw := w.isLt
      simp only [rowIdx, rowOfIdx]
      rw [dif_pos hw]
    | gateGroup i =>
      have hi := i.isLt
      simp only [rowIdx, rowOfIdx]
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [Row.gateGroup.injEq]
      exact Fin.ext (by simp only; omega)
    | cons i p v =>
      have hi := i.isLt
      have hp := p.idx_le
      have hv := Bool.toNat_le v
      simp only [rowIdx, rowOfIdx]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      simp only [Nat.add_sub_cancel_left, Row.cons.injEq]
      refine ⟨Fin.ext (by simp only; omega), ?_, ?_⟩
      · rw [show (6 * (i : ℕ) + 2 * p.idx + v.toNat) % 6 / 2 = p.idx by omega, Pos.ofIdx_idx]
      · rw [show (6 * (i : ℕ) + 2 * p.idx + v.toNat) % 2 = v.toNat by omega,
          decide_toNat_eq_one]
    | pin =>
      simp only [rowIdx, rowOfIdx]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  right_inv r := by
    have hr := r.isLt
    unfold rowOfIdx
    split_ifs with h1 h2 h3
    · rfl
    · apply Fin.ext
      simp only [rowIdx]
      omega
    · apply Fin.ext
      simp only [rowIdx]
      rw [Pos.idx_ofIdx _ (by omega), toNat_decide_eq_one _ (by omega)]
      omega
    · apply Fin.ext
      simp only [rowIdx]
      omega

/-- Rust layout: `wireGroup w` has number `w`. -/
@[simp] theorem rustRow_wireGroup (w : Fin (C.n + C.g)) :
    (rustRow C (.wireGroup w) : ℕ) = w := rfl

/-- Rust layout: `gateGroup i` has number `W + i`. -/
@[simp] theorem rustRow_gateGroup (i : Fin C.g) :
    (rustRow C (.gateGroup i) : ℕ) = C.n + C.g + i := rfl

/-- Rust layout: `cons i p v` has number `W + g + 6i + 2p + v`. -/
@[simp] theorem rustRow_cons (i : Fin C.g) (p : Pos) (v : Bool) :
    (rustRow C (.cons i p v) : ℕ) = C.n + C.g + C.g + (6 * i + 2 * p.idx + v.toNat) := rfl

/-- Rust layout: `pin` has number `W + 7g`. -/
@[simp] theorem rustRow_pin : (rustRow C .pin : ℕ) = C.n + C.g + 7 * C.g := rfl

/-! ### Entries and target on natural-number indices -/

/-- Entry `(r, c)` of the Rust matrix, as a decidable predicate on indices:
`r` and `c` are in range and the decoded column lies in the decoded row. -/
def rustEntry (C : Circuit) (r c : ℕ) : Bool :=
  if h : r < C.n + 8 * C.g + 1 ∧ c < 2 * (C.n + C.g) + 4 * C.g then
    decide (Mem (rowOfIdx C ⟨r, h.1⟩) (colOfIdx C ⟨c, h.2⟩))
  else false

/-- Bit `r` of the Rust target vector: `r` is in range and the decoded row has
target `1`. -/
def rustTarget (C : Circuit) (r : ℕ) : Bool :=
  if h : r < C.n + 8 * C.g + 1 then decide (target (rowOfIdx C ⟨r, h⟩) = 1) else false

/-- **Definition 3.14 in the Rust layout.** Entry `(r, c)` of the numbered
matrix `A` is `1` iff `rustEntry C r c` holds, that is, iff column `c` lies in
row `r` after decoding both indices. -/
theorem rust_entry_iff (r c : ℕ) (hr : r < C.n + 8 * C.g + 1)
    (hc : c < 2 * (C.n + C.g) + 4 * C.g) :
    matA (rustCol C) (rustRow C) ⟨c, hc⟩ ⟨r, hr⟩ = 1 ↔ rustEntry C r c = true := by
  have hsymC : (rustCol C).symm ⟨c, hc⟩ = colOfIdx C ⟨c, hc⟩ := rfl
  have hsymR : (rustRow C).symm ⟨r, hr⟩ = rowOfIdx C ⟨r, hr⟩ := rfl
  simp only [matA, colVec, hsymC, hsymR, rustEntry, dif_pos (And.intro hr hc),
    decide_eq_true_eq]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- **Definition 3.15 in the Rust layout (target).** Bit `r` of the numbered
target `s` is `1` iff `rustTarget C r` holds. -/
theorem rust_target_iff (r : ℕ) (hr : r < C.n + 8 * C.g + 1) :
    vecS (rustRow C) ⟨r, hr⟩ = 1 ↔ rustTarget C r = true := by
  have hsymR : (rustRow C).symm ⟨r, hr⟩ = rowOfIdx C ⟨r, hr⟩ := rfl
  simp only [vecS, targetVec, hsymR, rustTarget, dif_pos hr, decide_eq_true_eq]
  have h01 : ∀ t : Row C, target t = 0 ∨ target t = 1 := by
    intro t; cases t <;> simp [target]
  rcases h01 (rowOfIdx C ⟨r, hr⟩) with h | h
  · rw [h]; exact iff_of_false (by decide) (by omega)
  · rw [h]; exact iff_of_true (by simp) rfl

/-- **Definition 3.15 in the Rust layout (target).** The target bit is `1`
exactly on the group rows (below `W + g`) and on the `pin` row (`W + 7g`), and
`0` on the consistency rows. -/
theorem rustTarget_eq (r : ℕ) (hr : r < C.n + 8 * C.g + 1) :
    rustTarget C r = decide (r < C.n + C.g + C.g ∨ r = C.n + C.g + 7 * C.g) := by
  simp only [rustTarget, dif_pos hr]
  have e : ((⟨r, hr⟩ : Fin (C.n + 8 * C.g + 1)) : ℕ) = r := rfl
  unfold rowOfIdx
  split_ifs with h1 h2 h3 <;> (try simp [target]) <;> omega

/-! ### The Scheme theorems in the Rust layout -/

/-- **Definition 3.15 (completeness threshold), Rust layout.** The numbered
support of any input has `k = n + 2g` columns. -/
theorem rust_support_card (x : Fin C.n → Bool) :
    (numberedSupport (rustCol C) x).card = C.n + 2 * C.g := by
  rw [numberedSupport, Finset.card_map, support_card]

/-- **§4.3 (correctness), Rust layout.** On a satisfying input, if every puzzle
of the numbered support solves to its share, `Dec` returns the message bit. -/
theorem rust_scheme_correct (x : Fin C.n → Bool) (hx : C.eval x = true)
    (u : Vec (C.n + 8 * C.g + 1)) (b : ZMod 2) (hb : u ⬝ᵥ vecS (rustRow C) = b)
    (solve : Fin (2 * (C.n + C.g) + 4 * C.g) → Option (ZMod 2))
    (hsolve : ∀ m ∈ numberedSupport (rustCol C) x,
      solve m = some (u ⬝ᵥ matA (rustCol C) (rustRow C) m)) :
    dec (numberedSupport (rustCol C) x) solve = some b :=
  scheme_correct (rustCol C) (rustRow C) x hx u b hb solve hsolve

/-- **Definition 3.15 (soundness), Rust layout.** On an unsatisfiable circuit,
every solution of the Rust matrix has at least `K = n + 2g + 2` columns. -/
theorem rust_scheme_sound (hunsat : ∀ x, C.eval x = false)
    (S : Finset (Fin (2 * (C.n + C.g) + 4 * C.g)))
    (hS : ∑ m ∈ S, matA (rustCol C) (rustRow C) m = vecS (rustRow C)) :
    C.n + 2 * C.g + 2 ≤ S.card :=
  scheme_sound (rustCol C) (rustRow C) hunsat S hS

/-- **§4.4 (privacy), Rust layout.** On an unsatisfiable circuit, the shares on
fewer than `K = n + 2g + 2` puzzles have the same distribution for both bits
(equal counts of sharing vectors for every share pattern). -/
theorem rust_scheme_privacy (hunsat : ∀ x, C.eval x = false)
    (U : Finset (Fin (2 * (C.n + C.g) + 4 * C.g))) (hU : U.card < C.n + 2 * C.g + 2)
    (y : Fin (2 * (C.n + C.g) + 4 * C.g) → ZMod 2) :
    (consistent (matA (rustCol C) (rustRow C)) (vecS (rustRow C)) U y 0).card =
      (consistent (matA (rustCol C) (rustRow C)) (vecS (rustRow C)) U y 1).card :=
  scheme_privacy (rustCol C) (rustRow C) hunsat U hU y

/-- **§4.5 (extraction), Rust layout.** If fewer than `K = n + 2g + 2` solved
columns span the target, some subset of them is a solution, and decoding it
gives a satisfying input. -/
theorem rust_scheme_extract (U : Finset (Fin (2 * (C.n + C.g) + 4 * C.g)))
    (hU : U.card < C.n + 2 * C.g + 2)
    (hspan : vecS (rustRow C) ∈
      Submodule.span (ZMod 2) (matA (rustCol C) (rustRow C) '' (U : Set _))) :
    ∃ S ⊆ U, ∑ m ∈ S, matA (rustCol C) (rustRow C) m = vecS (rustRow C) ∧
      C.eval (decode C (S.map (rustCol C).symm.toEmbedding)) = true :=
  scheme_extract (rustCol C) (rustRow C) U hU hspan

end MerkleWE
