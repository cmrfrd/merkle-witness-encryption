import MerkleWE.Lemma316.FrontEnd.CNF

/-!
# Lemma 3.16, front end II: Song's sparse quadratic encoding (Lemma 3.2)

Song's §3.3 turns a 3-CNF `φ` into homogeneous quadratic forms over `𝔽₂` with at most five
monomials each: "Give every occurrence of a variable its own bit, and tie the occurrences of one
global variable to its lexicographically first occurrence by equalities. … For a clause with
falsity bits `β₀, β₁, β₂`, introduce one auxiliary bit `y` and impose `y + β₀β₁ = 0` and
`yβ₂ = 0`. Adjoin one homogenizing coordinate `z₀` …" His **Lemma 3.2**: `φ` is satisfiable iff
some `z = (1, x)` is a common zero of the forms. The WE paper's App. A.1 applies this to the
preprocessed Tseitin formula `gapCNF C` (`MerkleWE.Lemma316.FrontEnd.CNF`) and pads with unused
variables, set to zero in the honest assignment.

The layout is frozen with the Rust implementation (`conventions.md`):

* **Coordinates** of `z = (z₀, z₁, …)`: `z₀` is homogenizing; clause `c` (0-based) owns the
  occurrence bits `z_{1+4c+t}` (`occCoord c t`, `t = 0, 1, 2`) and the auxiliary bit `z_{1+4c+3}`
  (`auxCoord c`). `gapVars C = 4·#clauses`; coordinates above `gapVars C` are padding.
* **Falsity bit** (`falsity`): `β̃ = z_occ + z₀` for a positive literal, `z_occ` for a negated one.
* **Forms** are sets of monomials `(i, j)`, `i ≤ j`, combined by XOR (symmetric difference), in
  this order (`quadForms`):
  1. for each clause `c`: `A_c = z₀z_aux + β̃₀β̃₁` (`formA`), then `B_c = z_aux·β̃₂` (`formB`);
  2. then for every occurrence coordinate `b`, in increasing order, that is not the first
     occurrence of its wire: the tie `{(0, first), (0, b)}` (`tieForm`), i.e. `z₀(z_first + z_b)`.
* **Honest assignment** (`quadEncode`): `z₀ = 1`, an occurrence bit is its wire's value,
  `aux_c = β̃₀β̃₁` (literals 0 and 1 both false), padding `0`.
* **Readback** (`quadDecode`): wire `w` reads the bit at its first occurrence, or `false` if it
  never occurs; `rawDecode` reads the circuit's inputs from these wire values.

Everything is stated for raw forms `Finset (ℕ × ℕ)` evaluated on `z : ℕ → 𝔽₂` (`evalN`). The
last section transports the results to `z : Fin (v + 1) → 𝔽₂` (`toFinForm`, `extendZero`), in the
shape of `MerkleWE.Lemma316.Form` and `QuadSat`, so that `gapForms C v := (rawForms C).map
(toFinForm v)` satisfies `QuadSat (gapForms C v) ↔ C.Satisfiable` by unfolding
(`finForms_sat_iff`).

## Results

* `lemma_3_2`: Song's Lemma 3.2 for any 3-CNF, with the witness maps `quadEncode_root` and
  `quadDecode_sat` (`z₀ = 1` and all forms vanish ⇒ the readback satisfies `φ`).
* `rawForms_card_le` (at most 5 monomials), `rawForms_bound` (`i ≤ j ≤ gapVars C`).
* `rawEncode_spec`: the honest `z` of a satisfying input is a common zero with `z₀ = 1`;
  `rawEncode_zero`, `rawEncode_of_lt` (padding is zero).
* `rawDecode_spec`: any common zero with `z₀ = 1` decodes to a satisfying input.
* `rawForms_sat_iff`: the raw forms have a common zero with `z₀ = 1` iff `C` is satisfiable.
* `gapVars_le : gapVars C ≤ 16·g + 4`, `four_le_gapVars`.
* `evalN_rawForms_congr`: the forms only read `z₀, …, z_{gapVars C}`.
* `sum_toFinForm`, `toFinForm_root_iff` (a `z : Fin (v+1) → 𝔽₂` is a common zero iff its
  extension by zero is a raw common zero), `encodeWitness_spec`, `decodeWitness_spec`,
  `finForms_sat_iff`.
-/

open scoped symmDiff

namespace MerkleWE.Lemma316

open MerkleWE Finset

/-! ### Coordinates -/

/-- Lemma 3.2 (coordinates). Position `t` of clause `c` owns the occurrence bit `z_{1+4c+t}`. -/
def occCoord (c t : ℕ) : ℕ := 1 + 4 * c + t

/-- Lemma 3.2 (coordinates). Clause `c` owns the auxiliary bit `z_{1+4c+3}`. -/
def auxCoord (c : ℕ) : ℕ := 1 + 4 * c + 3

/-- The coordinate of the `m`-th occurrence in (clause, position) order, `m = 3c + t`. -/
def flatCoord (m : ℕ) : ℕ := occCoord (m / 3) (m % 3)

/-- Occurrence coordinates increase with the flat index: they follow the (clause, position)
order. -/
theorem flatCoord_lt_flatCoord {m m' : ℕ} (h : m < m') : flatCoord m < flatCoord m' := by
  unfold flatCoord occCoord; omega

/-- No occurrence bit is the homogenizing coordinate `z₀`. -/
theorem flatCoord_ne_zero (m : ℕ) : flatCoord m ≠ 0 := by
  unfold flatCoord occCoord; omega

/-- The flat index `3c + t` is position `t` of clause `c`. -/
theorem flatCoord_three_mul_add (c : ℕ) (t : Fin 3) : flatCoord (3 * c + t) = occCoord c t := by
  have := t.isLt
  unfold flatCoord occCoord; omega

/-! ### Raw forms and their values -/

/-- Song §3.3. The value `h(z) = Σ_{(i,j) ∈ h} z_i z_j ∈ 𝔽₂` of a raw form `h`, a finite set of
monomials `(i, j)`, at `z : ℕ → 𝔽₂`. -/
def evalN (h : Finset (ℕ × ℕ)) (z : ℕ → ZMod 2) : ZMod 2 := ∑ ij ∈ h, z ij.1 * z ij.2

/-- Over `𝔽₂`, summing over a symmetric difference is summing over both sets. -/
theorem sum_symmDiff_zmod {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ZMod 2) :
    ∑ x ∈ s ∆ t, f x = ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := s ∪ t) (f := f) Finset.inter_subset_union
  rw [symmDiff_eq_sup_sdiff_inf, Finset.sup_eq_union, Finset.inf_eq_inter, ← h1, ← h2,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The value of an XOR of forms is the sum of the values. -/
theorem evalN_symmDiff (s t : Finset (ℕ × ℕ)) (z : ℕ → ZMod 2) :
    evalN (s ∆ t) z = evalN s z + evalN t z :=
  sum_symmDiff_zmod s t _

/-- The empty form is zero. -/
@[simp] theorem evalN_empty (z : ℕ → ZMod 2) : evalN ∅ z = 0 := Finset.sum_empty

/-- The value of the monomial `z_i z_j`. -/
@[simp] theorem evalN_singleton (i j : ℕ) (z : ℕ → ZMod 2) : evalN {(i, j)} z = z i * z j :=
  Finset.sum_singleton _ _

/-- An optional monomial set (a coefficient `[b]` of the expansion). -/
theorem evalN_ite (b : Bool) (s : Finset (ℕ × ℕ)) (z : ℕ → ZMod 2) :
    evalN (if b then s else ∅) z = if b then evalN s z else 0 := by
  cases b <;> simp

/-- The forms of the front end are only read on their monomials. -/
theorem evalN_congr {h : Finset (ℕ × ℕ)} {z z' : ℕ → ZMod 2}
    (hzz : ∀ ij ∈ h, z ij.1 = z' ij.1 ∧ z ij.2 = z' ij.2) : evalN h z = evalN h z' :=
  Finset.sum_congr rfl fun ij hij => by rw [(hzz ij hij).1, (hzz ij hij).2]

private theorem card_symmDiff_le' {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card ≤ s.card + t.card := by
  have : s ∆ t ⊆ s ∪ t := fun x hx => by
    rcases Finset.mem_symmDiff.1 hx with h | h <;> simp [h.1]
  exact (Finset.card_le_card this).trans (Finset.card_union_le s t)

private theorem card_ite_le {α : Type*} (b : Bool) (s : Finset α) :
    (if b then s else ∅).card ≤ s.card := by
  cases b <;> simp

private theorem mem_symmDiff_imp {α : Type*} [DecidableEq α] {s t : Finset α} {x : α}
    (h : x ∈ s ∆ t) : x ∈ s ∨ x ∈ t := by
  rcases Finset.mem_symmDiff.1 h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem mem_ite_imp {α : Type*} {b : Bool} {s : Finset α} {x : α}
    (h : x ∈ (if b then s else ∅)) : x ∈ s := by
  cases b <;> simp_all

/-! ### The clause forms -/

/-- Song §3.3. The falsity bit `β̃` of a literal whose occurrence bit is `z_o`: `z_o + z₀` if the
literal is positive, `z_o` if it is negated. With `z₀ = 1` it is `1` iff the literal is false. -/
def falsity (l : Lit) (o : ℕ) (z : ℕ → ZMod 2) : ZMod 2 := if l.pos then z o + z 0 else z o

/-- Song §3.3. The first clause form `A_c = z₀·z_aux + β̃₀β̃₁` of clause `cl` at index `c`, expanded
over `𝔽₂`: `{(0,aux)} ∆ {(o₀,o₁)} ∆ [pos₁]{(0,o₀)} ∆ [pos₀]{(0,o₁)} ∆ [pos₀∧pos₁]{(0,0)}`. -/
def formA (cl : Clause3) (c : ℕ) : Finset (ℕ × ℕ) :=
  {(0, auxCoord c)} ∆ {(occCoord c 0, occCoord c 1)} ∆
    (if (cl 1).pos then {(0, occCoord c 0)} else ∅) ∆
    (if (cl 0).pos then {(0, occCoord c 1)} else ∅) ∆
    (if (cl 0).pos && (cl 1).pos then {(0, 0)} else ∅)

/-- Song §3.3. The second clause form `B_c = z_aux·β̃₂`, expanded over `𝔽₂`:
`{(o₂,aux)} ∆ [pos₂]{(0,aux)}`. -/
def formB (cl : Clause3) (c : ℕ) : Finset (ℕ × ℕ) :=
  {(occCoord c 2, auxCoord c)} ∆ (if (cl 2).pos then {(0, auxCoord c)} else ∅)

/-- Song §3.3. The tie `z₀(z_a + z_b)` of two occurrence bits. -/
def tieForm (a b : ℕ) : Finset (ℕ × ℕ) := {(0, a), (0, b)}

/-- Song §3.3. `A_c(z) = z₀·z_aux + β̃₀β̃₁`. -/
theorem evalN_formA (cl : Clause3) (c : ℕ) (z : ℕ → ZMod 2) :
    evalN (formA cl c) z = z 0 * z (auxCoord c) +
      falsity (cl 0) (occCoord c 0) z * falsity (cl 1) (occCoord c 1) z := by
  simp only [formA, evalN_symmDiff, evalN_singleton, evalN_ite, falsity]
  cases (cl 0).pos <;> cases (cl 1).pos <;> simp <;> ring

/-- Song §3.3. `B_c(z) = z_aux·β̃₂`. -/
theorem evalN_formB (cl : Clause3) (c : ℕ) (z : ℕ → ZMod 2) :
    evalN (formB cl c) z = z (auxCoord c) * falsity (cl 2) (occCoord c 2) z := by
  simp only [formB, evalN_symmDiff, evalN_singleton, evalN_ite, falsity]
  cases (cl 2).pos <;> simp <;> ring

/-- Song §3.3. The tie on two distinct coordinates is `z₀z_a + z₀z_b`. -/
theorem evalN_tieForm {a b : ℕ} (hab : a ≠ b) (z : ℕ → ZMod 2) :
    evalN (tieForm a b) z = z 0 * z a + z 0 * z b := by
  rw [evalN, tieForm, Finset.sum_pair (by simpa using hab)]

/-- Song §3.3. `A_c` has at most five monomials. -/
theorem card_formA_le (cl : Clause3) (c : ℕ) : (formA cl c).card ≤ 5 := by
  unfold formA
  refine (card_symmDiff_le' _ _).trans ?_
  have h1 := card_symmDiff_le' ({(0, auxCoord c)} : Finset (ℕ × ℕ)) {(occCoord c 0, occCoord c 1)}
  have h2 := card_symmDiff_le' ({(0, auxCoord c)} ∆ {(occCoord c 0, occCoord c 1)} :
    Finset (ℕ × ℕ)) (if (cl 1).pos then {(0, occCoord c 0)} else ∅)
  have h3 := card_symmDiff_le' ({(0, auxCoord c)} ∆ {(occCoord c 0, occCoord c 1)} ∆
    (if (cl 1).pos then {(0, occCoord c 0)} else ∅) : Finset (ℕ × ℕ))
    (if (cl 0).pos then {(0, occCoord c 1)} else ∅)
  have e1 := card_ite_le (cl 1).pos ({(0, occCoord c 0)} : Finset (ℕ × ℕ))
  have e2 := card_ite_le (cl 0).pos ({(0, occCoord c 1)} : Finset (ℕ × ℕ))
  have e3 := card_ite_le ((cl 0).pos && (cl 1).pos) ({(0, 0)} : Finset (ℕ × ℕ))
  simp only [Finset.card_singleton] at h1 e1 e2 e3
  omega

/-- Song §3.3. `B_c` has at most two monomials. -/
theorem card_formB_le (cl : Clause3) (c : ℕ) : (formB cl c).card ≤ 2 := by
  unfold formB
  refine (card_symmDiff_le' _ _).trans ?_
  have e := card_ite_le (cl 2).pos ({(0, auxCoord c)} : Finset (ℕ × ℕ))
  simp only [Finset.card_singleton] at e ⊢
  omega

/-! ### Occurrences and the list of forms -/

/-- The `c`-th clause of `φ` (a dummy clause past the end). -/
def clauseAt (φ : CNF3) (c : ℕ) : Clause3 := φ.getD c fun _ => ⟨0, true⟩

/-- The literal at flat occurrence index `m = 3c + t`, i.e. position `t` of clause `c`. -/
def litAt (φ : CNF3) (m : ℕ) : Lit := clauseAt φ (m / 3) ⟨m % 3, Nat.mod_lt _ (by decide)⟩

/-- The occurrences of `φ` in (clause, position) order, i.e. in order of their coordinates. -/
def occLits (φ : CNF3) : List Lit := (List.range (3 * φ.length)).map (litAt φ)

/-- Song §3.3. The flat index of the lexicographically first occurrence of wire `w`
(`3 * φ.length` if `w` does not occur). -/
def firstOcc (φ : CNF3) (w : ℕ) : ℕ := (occLits φ).findIdx fun l => l.var == w

/-- Song §3.3. The clause forms `A_0, B_0, A_1, B_1, …`. -/
def quadClauseForms (φ : CNF3) : List (Finset (ℕ × ℕ)) :=
  (List.range φ.length).flatMap fun c => [formA (clauseAt φ c) c, formB (clauseAt φ c) c]

/-- Song §3.3. The ties, one per occurrence that is not the first occurrence of its wire, in
increasing order of its coordinate. -/
def quadTieForms (φ : CNF3) : List (Finset (ℕ × ℕ)) :=
  (List.range (3 * φ.length)).filterMap fun m =>
    if firstOcc φ (litAt φ m).var < m then
      some (tieForm (flatCoord (firstOcc φ (litAt φ m).var)) (flatCoord m))
    else none

/-- **Song §3.3** (the encoding forms `h⁽¹⁾, …, h⁽ᴸ⁾` of Lemma 3.2), in the frozen order: the clause
forms, then the ties. -/
def quadForms (φ : CNF3) : List (Finset (ℕ × ℕ)) := quadClauseForms φ ++ quadTieForms φ

variable {φ : CNF3}

/-- `clauseAt` agrees with indexing inside the formula. -/
theorem clauseAt_eq_getElem {c : ℕ} (hc : c < φ.length) : clauseAt φ c = φ[c] :=
  List.getD_eq_getElem _ _ hc

/-- The literal at flat index `3c + t` is position `t` of clause `c`. -/
theorem litAt_three_mul_add (c : ℕ) (t : Fin 3) : litAt φ (3 * c + t) = clauseAt φ c t := by
  have ht := t.isLt
  have h1 : (3 * c + t) / 3 = c := by omega
  unfold litAt
  simp only [h1]
  congr 1
  ext
  simp only
  omega

/-- Every clause contributes three occurrences. -/
theorem length_occLits : (occLits φ).length = 3 * φ.length := by simp [occLits]

/-- The `m`-th occurrence is `litAt φ m`. -/
theorem getElem_occLits {m : ℕ} (h : m < (occLits φ).length) : (occLits φ)[m] = litAt φ m := by
  simp [occLits]

/-- The first occurrence of the wire at occurrence `m` is not after `m`. -/
theorem firstOcc_le (m : ℕ) : firstOcc φ (litAt φ m).var ≤ m := by
  by_contra hlt
  rw [not_le] at hlt
  have := List.not_of_lt_findIdx (p := fun l => l.var == (litAt φ m).var) (xs := occLits φ) hlt
  simp [getElem_occLits] at this

/-- A wire that occurs has its first occurrence inside the formula. -/
theorem firstOcc_lt {m : ℕ} (hm : m < 3 * φ.length) : firstOcc φ (litAt φ m).var < 3 * φ.length :=
  lt_of_le_of_lt (firstOcc_le m) hm

/-- The first occurrence of `w`, when it exists, is an occurrence of `w`. -/
theorem litAt_firstOcc {w : ℕ} (hw : firstOcc φ w < 3 * φ.length) :
    (litAt φ (firstOcc φ w)).var = w := by
  have := List.findIdx_getElem (xs := occLits φ) (p := fun l => l.var == w)
    (w := by rw [length_occLits]; exact hw)
  simpa [getElem_occLits] using this

/-- The encoding forms are the clause forms `A_c`, `B_c` and the ties of the non-first
occurrences. -/
theorem mem_quadForms {h : Finset (ℕ × ℕ)} :
    h ∈ quadForms φ ↔
      (∃ c < φ.length, h = formA (clauseAt φ c) c ∨ h = formB (clauseAt φ c) c) ∨
      ∃ m < 3 * φ.length, firstOcc φ (litAt φ m).var < m ∧
        h = tieForm (flatCoord (firstOcc φ (litAt φ m).var)) (flatCoord m) := by
  simp only [quadForms, quadClauseForms, quadTieForms, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap]
  refine or_congr Iff.rfl (exists_congr fun m => and_congr_right fun _ => ?_)
  split_ifs with hf
  · simp [hf, eq_comm]
  · simp [hf]

/-- Every `A_c` is an encoding form. -/
theorem formA_mem_quadForms {c : ℕ} (hc : c < φ.length) : formA (clauseAt φ c) c ∈ quadForms φ :=
  mem_quadForms.2 (Or.inl ⟨c, hc, Or.inl rfl⟩)

/-- Every `B_c` is an encoding form. -/
theorem formB_mem_quadForms {c : ℕ} (hc : c < φ.length) : formB (clauseAt φ c) c ∈ quadForms φ :=
  mem_quadForms.2 (Or.inl ⟨c, hc, Or.inr rfl⟩)

/-- Every non-first occurrence is tied to the first occurrence of its wire. -/
theorem tieForm_mem_quadForms {m : ℕ} (hm : m < 3 * φ.length)
    (hf : firstOcc φ (litAt φ m).var < m) :
    tieForm (flatCoord (firstOcc φ (litAt φ m).var)) (flatCoord m) ∈ quadForms φ :=
  mem_quadForms.2 (Or.inr ⟨m, hm, hf, rfl⟩)

/-- A 3-CNF holds iff each of its clauses does, indexed by position. -/
theorem CNF3.eval_eq_true_iff_clauseAt (σ : ℕ → Bool) :
    CNF3.eval σ φ = true ↔ ∀ c < φ.length, Clause3.eval σ (clauseAt φ c) = true := by
  rw [CNF3.eval_eq_true_iff]
  constructor
  · intro h c hc
    rw [clauseAt_eq_getElem hc]
    exact h _ (List.getElem_mem hc)
  · intro h cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcl
    rw [← clauseAt_eq_getElem hc]
    exact h c hc

/-! ### Shape of the forms -/

/-- Song §3.3. Every encoding form has at most five monomials. -/
theorem quadForms_card_le {h : Finset (ℕ × ℕ)} (hh : h ∈ quadForms φ) : h.card ≤ 5 := by
  rcases mem_quadForms.1 hh with ⟨c, -, rfl | rfl⟩ | ⟨m, -, -, rfl⟩
  · exact card_formA_le _ _
  · exact (card_formB_le _ _).trans (by norm_num)
  · exact Finset.card_le_two.trans (by norm_num)

/-- Every monomial `(i, j)` of an encoding form has `i ≤ j ≤ 4·#clauses`. -/
theorem quadForms_bound {h : Finset (ℕ × ℕ)} (hh : h ∈ quadForms φ) {ij : ℕ × ℕ} (hij : ij ∈ h) :
    ij.1 ≤ ij.2 ∧ ij.2 ≤ 4 * φ.length := by
  rcases mem_quadForms.1 hh with ⟨c, hc, rfl | rfl⟩ | ⟨m, hm, -, rfl⟩
  · unfold formA at hij
    rcases mem_symmDiff_imp hij with hij | hij
    · rcases mem_symmDiff_imp hij with hij | hij
      · rcases mem_symmDiff_imp hij with hij | hij
        · rcases mem_symmDiff_imp hij with hij | hij <;>
            · simp only [Finset.mem_singleton] at hij; subst hij
              simp only [occCoord, auxCoord]; omega
        · have := mem_ite_imp hij
          simp only [Finset.mem_singleton] at this; subst this
          simp only [occCoord]; omega
      · have := mem_ite_imp hij
        simp only [Finset.mem_singleton] at this; subst this
        simp only [occCoord]; omega
    · have := mem_ite_imp hij
      simp only [Finset.mem_singleton] at this; subst this
      simp
  · unfold formB at hij
    rcases mem_symmDiff_imp hij with hij | hij
    · simp only [Finset.mem_singleton] at hij; subst hij
      simp only [occCoord, auxCoord]; omega
    · have := mem_ite_imp hij
      simp only [Finset.mem_singleton] at this; subst this
      simp only [auxCoord]; omega
  · have hf := firstOcc_lt hm
    simp only [tieForm, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp only [flatCoord, occCoord] <;> omega

/-! ### The honest assignment (completeness of Lemma 3.2) -/

/-- A Boolean as a bit of `𝔽₂`. -/
def boolBit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Lemma 3.2, honest assignment (`conventions.md`): `z₀ = 1`; the occurrence bit of a literal is
its wire's value under `σ`; `aux_c = β̃₀β̃₁`, i.e. `1` iff literals 0 and 1 of clause `c` are both
false; every coordinate above `4·#clauses` is `0` (padding). -/
def quadEncode (φ : CNF3) (σ : ℕ → Bool) (i : ℕ) : ZMod 2 :=
  if i = 0 then 1
  else if (i - 1) / 4 < φ.length then
    if (i - 1) % 4 < 3 then boolBit (σ (litAt φ (3 * ((i - 1) / 4) + (i - 1) % 4)).var)
    else boolBit (!(clauseAt φ ((i - 1) / 4) 0).eval σ && !(clauseAt φ ((i - 1) / 4) 1).eval σ)
  else 0

/-- The honest assignment has `z₀ = 1`. -/
theorem quadEncode_zero (σ : ℕ → Bool) : quadEncode φ σ 0 = 1 := rfl

/-- An honest occurrence bit is the value of its wire. -/
theorem quadEncode_flat (σ : ℕ → Bool) {m : ℕ} (hm : m < 3 * φ.length) :
    quadEncode φ σ (flatCoord m) = boolBit (σ (litAt φ m).var) := by
  have e1 : (flatCoord m - 1) / 4 = m / 3 := by unfold flatCoord occCoord; omega
  have e2 : (flatCoord m - 1) % 4 = m % 3 := by unfold flatCoord occCoord; omega
  have e3 : 3 * (m / 3) + m % 3 = m := by omega
  rw [quadEncode, if_neg (flatCoord_ne_zero m), e1, e2, e3, if_pos (by omega),
    if_pos (Nat.mod_lt _ (by decide))]

/-- The honest bit of position `t` of clause `c` is the value of its wire. -/
theorem quadEncode_occ (σ : ℕ → Bool) {c : ℕ} (hc : c < φ.length) (t : Fin 3) :
    quadEncode φ σ (occCoord c t) = boolBit (σ (clauseAt φ c t).var) := by
  have ht := t.isLt
  rw [← flatCoord_three_mul_add, quadEncode_flat σ (by omega), litAt_three_mul_add]

/-- The honest auxiliary bit of clause `c` is `β̃₀β̃₁`: literals 0 and 1 are both false. -/
theorem quadEncode_aux (σ : ℕ → Bool) {c : ℕ} (hc : c < φ.length) :
    quadEncode φ σ (auxCoord c) =
      boolBit (!(clauseAt φ c 0).eval σ && !(clauseAt φ c 1).eval σ) := by
  have e1 : (auxCoord c - 1) / 4 = c := by unfold auxCoord; omega
  have e2 : (auxCoord c - 1) % 4 = 3 := by unfold auxCoord; omega
  rw [quadEncode, if_neg (by unfold auxCoord; omega), e1, e2, if_pos hc, if_neg (by decide)]

/-- The honest assignment is zero above `4·#clauses` (padding). -/
theorem quadEncode_of_lt (σ : ℕ → Bool) {i : ℕ} (hi : 4 * φ.length < i) : quadEncode φ σ i = 0 := by
  rw [quadEncode, if_neg (by omega), if_neg (by omega)]

/-- Song §3.3. With `z₀ = 1` and the occurrence bit of `l` equal to its wire's value, the falsity
bit of `l` is `1` iff `l` is false. -/
theorem falsity_eq {z : ℕ → ZMod 2} {σ : ℕ → Bool} {l : Lit} {o : ℕ} (hz0 : z 0 = 1)
    (ho : z o = boolBit (σ l.var)) : falsity l o z = boolBit (!l.eval σ) := by
  obtain ⟨w, p⟩ := l
  simp only [falsity, Lit.eval] at ho ⊢
  rw [ho, hz0]
  cases p <;> cases σ w <;> simp [boolBit, CharTwo.add_self_eq_zero]

private theorem honest_formA (e0 e1 : Bool) :
    1 * boolBit (!e0 && !e1) + boolBit (!e0) * boolBit (!e1) = 0 := by
  cases e0 <;> cases e1 <;> decide

private theorem honest_formB {e0 e1 e2 : Bool} (h : (e0 || e1 || e2) = true) :
    boolBit (!e0 && !e1) * boolBit (!e2) = 0 := by
  revert h; cases e0 <;> cases e1 <;> cases e2 <;> decide

/-- **Lemma 3.2** (⇐, completeness). If `σ` satisfies `φ`, the honest assignment is a common zero
of the encoding forms (with `z₀ = 1`). -/
theorem quadEncode_root {σ : ℕ → Bool} (hσ : CNF3.eval σ φ = true) :
    ∀ h ∈ quadForms φ, evalN h (quadEncode φ σ) = 0 := by
  intro h hh
  have hfal : ∀ c < φ.length, ∀ t : Fin 3, falsity (clauseAt φ c t) (occCoord c t)
      (quadEncode φ σ) = boolBit (!(clauseAt φ c t).eval σ) := fun c hc t =>
    falsity_eq (quadEncode_zero σ) (quadEncode_occ σ hc t)
  rcases mem_quadForms.1 hh with ⟨c, hc, rfl | rfl⟩ | ⟨m, hm, hf, rfl⟩
  · rw [evalN_formA, quadEncode_zero, quadEncode_aux σ hc]
    have h0 := hfal c hc 0
    have h1 := hfal c hc 1
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one] at h0 h1
    rw [h0, h1]
    exact honest_formA _ _
  · rw [evalN_formB, quadEncode_aux σ hc]
    have h2 := hfal c hc 2
    simp only [Fin.isValue, Fin.val_two] at h2
    rw [h2]
    exact honest_formB ((CNF3.eval_eq_true_iff_clauseAt σ).1 hσ c hc)
  · rw [evalN_tieForm (flatCoord_lt_flatCoord hf).ne, quadEncode_flat σ (firstOcc_lt hm),
      quadEncode_flat σ hm, litAt_firstOcc (firstOcc_lt hm)]
    exact CharTwo.add_self_eq_zero _

/-! ### Readback (soundness of Lemma 3.2) -/

/-- Lemma 3.2, readback (`conventions.md`): wire `w` reads the bit at its first occurrence, or
`false` if it never occurs. -/
def quadDecode (φ : CNF3) (z : ℕ → ZMod 2) (w : ℕ) : Bool :=
  if firstOcc φ w < 3 * φ.length then decide (z (flatCoord (firstOcc φ w)) = 1) else false

/-- Every bit of `𝔽₂` is `boolBit` of "it is `1`". -/
theorem boolBit_decide (a : ZMod 2) : boolBit (decide (a = 1)) = a := by
  revert a; decide

/-- Song §3.3 (the ties). At a common zero with `z₀ = 1`, every occurrence bit equals the readback
of its wire. -/
theorem quadDecode_flat {z : ℕ → ZMod 2} (hz0 : z 0 = 1)
    (hz : ∀ h ∈ quadForms φ, evalN h z = 0) {m : ℕ} (hm : m < 3 * φ.length) :
    z (flatCoord m) = boolBit (quadDecode φ z (litAt φ m).var) := by
  rw [quadDecode, if_pos (firstOcc_lt hm), boolBit_decide]
  rcases (firstOcc_le (φ := φ) m).lt_or_eq with hf | hf
  · have := hz _ (tieForm_mem_quadForms hm hf)
    rw [evalN_tieForm (flatCoord_lt_flatCoord hf).ne, hz0, one_mul, one_mul] at this
    exact (CharTwo.add_eq_zero.1 this).symm
  · rw [hf]

private theorem decode_clause (a : ZMod 2) (e0 e1 e2 : Bool)
    (hA : 1 * a + boolBit (!e0) * boolBit (!e1) = 0) (hB : a * boolBit (!e2) = 0) :
    (e0 || e1 || e2) = true := by
  revert a e0 e1 e2; decide

/-- **Lemma 3.2** (⇒, soundness). At a common zero of the encoding forms with `z₀ = 1`, the
readback satisfies `φ`. -/
theorem quadDecode_sat {z : ℕ → ZMod 2} (hz0 : z 0 = 1) (hz : ∀ h ∈ quadForms φ, evalN h z = 0) :
    CNF3.eval (quadDecode φ z) φ = true := by
  rw [CNF3.eval_eq_true_iff_clauseAt]
  intro c hc
  have hfal : ∀ t : Fin 3, falsity (clauseAt φ c t) (occCoord c t) z =
      boolBit (!(clauseAt φ c t).eval (quadDecode φ z)) := by
    intro t
    have ht := t.isLt
    refine falsity_eq hz0 ?_
    rw [← flatCoord_three_mul_add, quadDecode_flat hz0 hz (by omega), litAt_three_mul_add]
  have h0 := hfal 0
  have h1 := hfal 1
  have h2 := hfal 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have hA := hz _ (formA_mem_quadForms hc)
  have hB := hz _ (formB_mem_quadForms hc)
  rw [evalN_formA, hz0, h0, h1] at hA
  rw [evalN_formB, h2] at hB
  exact decode_clause _ _ _ _ hA hB

/-- **Song, Lemma 3.2** (sparse quadratic encoding), for any 3-CNF `φ`: `φ` is satisfiable iff the
encoding forms have a common zero `z` with `z₀ = 1`. -/
theorem lemma_3_2 :
    (∃ z : ℕ → ZMod 2, z 0 = 1 ∧ ∀ h ∈ quadForms φ, evalN h z = 0) ↔
      ∃ σ, CNF3.eval σ φ = true :=
  ⟨fun ⟨_, hz0, hz⟩ => ⟨_, quadDecode_sat hz0 hz⟩,
    fun ⟨_, hσ⟩ => ⟨_, quadEncode_zero _, quadEncode_root hσ⟩⟩

/-- Reading back the honest assignment recovers every wire that occurs. -/
theorem quadDecode_quadEncode (σ : ℕ → Bool) {w : ℕ} (hw : firstOcc φ w < 3 * φ.length) :
    quadDecode φ (quadEncode φ σ) w = σ w := by
  rw [quadDecode, if_pos hw, quadEncode_flat σ hw, litAt_firstOcc hw]
  cases σ w <;> decide

/-! ### The circuit's forms (WE paper App. A.1) -/

variable (C : Circuit)

/-- WE paper App. A.1. The number of variables `z₁, …, z_{gapVars C}` of the sparse quadratic
encoding of `gapCNF C`: four per clause. -/
def gapVars : ℕ := 4 * (gapCNF C).length

/-- WE paper App. A.1 + Song, Lemma 3.2. The raw encoding forms of `C`, in the frozen order. -/
def rawForms : List (Finset (ℕ × ℕ)) := quadForms (gapCNF C)

/-- Lemma 3.2 / App. A.1. The honest assignment of an input `x`: the wire values of `C` on `x`,
encoded as in `quadEncode` (`z₀ = 1`, padding zero). -/
def rawEncode (x : Fin C.n → Bool) : ℕ → ZMod 2 := quadEncode (gapCNF C) (C.wireVal x)

/-- Lemma 3.2 / App. A.1. The input read back from `z`: input `j` reads wire `j`'s first
occurrence bit, or `false` if wire `j` never occurs. -/
def rawDecode (z : ℕ → ZMod 2) : Fin C.n → Bool := fun j => quadDecode (gapCNF C) z j

/-- Song §3.3. Every raw form of `C` has at most five monomials. -/
theorem rawForms_card_le {h : Finset (ℕ × ℕ)} (hh : h ∈ rawForms C) : h.card ≤ 5 :=
  quadForms_card_le hh

/-- Every monomial `(i, j)` of a raw form of `C` has `i ≤ j ≤ gapVars C`. -/
theorem rawForms_bound {h : Finset (ℕ × ℕ)} (hh : h ∈ rawForms C) {ij : ℕ × ℕ} (hij : ij ∈ h) :
    ij.1 ≤ ij.2 ∧ ij.2 ≤ gapVars C :=
  quadForms_bound hh hij

/-- The forms only read the coordinates `z₀, …, z_{gapVars C}`. -/
theorem evalN_rawForms_congr {z z' : ℕ → ZMod 2} (hzz : ∀ i ≤ gapVars C, z i = z' i)
    {h : Finset (ℕ × ℕ)} (hh : h ∈ rawForms C) : evalN h z = evalN h z' :=
  evalN_congr fun _ hij =>
    have hb := rawForms_bound C hh hij
    ⟨hzz _ (hb.1.trans hb.2), hzz _ hb.2⟩

/-- The honest assignment has `z₀ = 1`. -/
theorem rawEncode_zero (x : Fin C.n → Bool) : rawEncode C x 0 = 1 := rfl

/-- The honest assignment is zero above `gapVars C` (padding). -/
theorem rawEncode_of_lt (x : Fin C.n → Bool) {i : ℕ} (hi : gapVars C < i) : rawEncode C x i = 0 :=
  quadEncode_of_lt _ hi

/-- Lemma 3.16 completeness, front end (Lemma 3.2 ⇐ with App. A.1). If `C(x) = 1`, the honest
assignment of `x` is a common zero of the raw forms (and `z₀ = 1`, `rawEncode_zero`). -/
theorem rawEncode_spec {x : Fin C.n → Bool} (hx : C.eval x = true) :
    ∀ h ∈ rawForms C, evalN h (rawEncode C x) = 0 :=
  quadEncode_root (by rw [gapCNF_eval_iff, tseitin_wireVal, hx])

/-- Lemma 3.16 decoding, front end (Lemma 3.2 ⇒ with App. A.1). Any common zero of the raw forms
with `z₀ = 1` reads back to a satisfying input of `C`. -/
theorem rawDecode_spec {z : ℕ → ZMod 2} (hz0 : z 0 = 1) (hz : ∀ h ∈ rawForms C, evalN h z = 0) :
    C.eval (rawDecode C z) = true := by
  have h := quadDecode_sat hz0 hz
  rw [gapCNF_eval_iff] at h
  exact eval_of_tseitin C h

/-- WE paper App. A.1 + Song, Lemma 3.2. The raw forms of `C` have a common zero with `z₀ = 1`
iff `C` is satisfiable. -/
theorem rawForms_sat_iff :
    (∃ z : ℕ → ZMod 2, z 0 = 1 ∧ ∀ h ∈ rawForms C, evalN h z = 0) ↔ C.Satisfiable :=
  ⟨fun ⟨_, hz0, hz⟩ => ⟨_, rawDecode_spec C hz0 hz⟩,
    fun ⟨x, hx⟩ => ⟨rawEncode C x, rawEncode_zero C x, rawEncode_spec C hx⟩⟩

/-- Reading back the honest assignment of `x` recovers every input that occurs in the formula. -/
theorem rawDecode_rawEncode (x : Fin C.n → Bool) (j : Fin C.n)
    (hj : firstOcc (gapCNF C) j < 3 * (gapCNF C).length) :
    rawDecode C (rawEncode C x) j = x j := by
  rw [rawDecode, rawEncode, quadDecode_quadEncode _ hj, C.wireVal_input]

/-- WE paper App. A.1 (size). `gapVars C ≤ 16·g + 4`: at most `4g + 1` clauses survive. -/
theorem gapVars_le : gapVars C ≤ 16 * C.g + 4 := by
  have := length_gapCNF_le C
  unfold gapVars; omega

/-- At least one clause survives preprocessing, so `gapVars C ≥ 4`. -/
theorem four_le_gapVars : 4 ≤ gapVars C := by
  have := one_le_length_gapCNF C
  unfold gapVars; omega

/-! ### Transport to `Fin (v + 1)` (the shape of `Form v` and `QuadSat`) -/

/-- The extension by zero of `z : Fin (v + 1) → 𝔽₂` to all of `ℕ`. -/
def extendZero {v : ℕ} (z : Fin (v + 1) → ZMod 2) (i : ℕ) : ZMod 2 :=
  if h : i < v + 1 then z ⟨i, h⟩ else 0

/-- A raw form as a set of monomials on `Fin (v + 1)` (monomials with an index above `v` are
dropped; the raw forms of `C` have none when `gapVars C ≤ v`, `rawForms_bound`). -/
def toFinForm (v : ℕ) (h : Finset (ℕ × ℕ)) : Finset (Fin (v + 1) × Fin (v + 1)) :=
  h.filterMap
    (fun ij => if hij : ij.1 < v + 1 ∧ ij.2 < v + 1 then some (⟨ij.1, hij.1⟩, ⟨ij.2, hij.2⟩)
      else none)
    (by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha hb
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at ha hb
      simp only [Prod.mk.injEq]
      omega)

variable {v : ℕ}

/-- The monomials of `toFinForm v h` are those of `h` with both indices at most `v`. -/
theorem mem_toFinForm {h : Finset (ℕ × ℕ)} {ij : Fin (v + 1) × Fin (v + 1)} :
    ij ∈ toFinForm v h ↔ ((ij.1 : ℕ), (ij.2 : ℕ)) ∈ h := by
  rw [toFinForm, Finset.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hf⟩
    split_ifs at hf with hb
    cases hf
    exact ha
  · intro hij
    exact ⟨_, hij, by simp; omega⟩

/-- The transported forms of `C` keep the monomial order `i ≤ j`, and their indices stay at most
`gapVars C`. -/
theorem toFinForm_bound {h : Finset (ℕ × ℕ)} (hh : h ∈ rawForms C) {ij : Fin (v + 1) × Fin (v + 1)}
    (hij : ij ∈ toFinForm v h) : ij.1 ≤ ij.2 ∧ (ij.2 : ℕ) ≤ gapVars C :=
  rawForms_bound C hh (mem_toFinForm.1 hij)

/-- `toFinForm` does not add monomials (so `rawForms_card_le` transports). -/
theorem card_toFinForm_le (h : Finset (ℕ × ℕ)) : (toFinForm v h).card ≤ h.card := by
  refine Finset.card_le_card_of_injOn (fun ij => ((ij.1 : ℕ), (ij.2 : ℕ)))
    (fun ij hij => mem_toFinForm.1 hij) ?_
  rintro ⟨a1, a2⟩ - ⟨b1, b2⟩ - hab
  simp only [Prod.mk.injEq] at hab
  ext <;> simp [hab.1, hab.2]

/-- The extension by zero agrees with `z` on `Fin (v + 1)`. -/
@[simp] theorem extendZero_val (z : Fin (v + 1) → ZMod 2) (i : Fin (v + 1)) :
    extendZero z i = z i := by
  rw [extendZero, dif_pos i.isLt]

/-- The value of `toFinForm v h` at `z : Fin (v + 1) → 𝔽₂` (the sum `Form.eval`) is the value of
the raw form at the extension of `z` by zero. -/
theorem sum_toFinForm (h : Finset (ℕ × ℕ)) (z : Fin (v + 1) → ZMod 2) :
    ∑ ij ∈ toFinForm v h, z ij.1 * z ij.2 = evalN h (extendZero z) := by
  let f : Fin (v + 1) × Fin (v + 1) → ℕ × ℕ := fun ij => ((ij.1 : ℕ), (ij.2 : ℕ))
  have hf : Set.InjOn f (f ⁻¹' ↑h) := by
    rintro ⟨a1, a2⟩ - ⟨b1, b2⟩ - hab
    simp only [f, Prod.mk.injEq] at hab
    ext <;> simp [hab.1, hab.2]
  have he : toFinForm v h = h.preimage f hf := by
    ext ij
    rw [mem_toFinForm, Finset.mem_preimage]
  rw [he, evalN]
  refine Eq.trans ?_ (Finset.sum_preimage f h hf (fun p => extendZero z p.1 * extendZero z p.2) ?_)
  · simp [f]
  · rintro ⟨i, j⟩ - hr
    simp only [extendZero]
    split_ifs with hi hj
    · exact absurd ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩ hr
    · simp
    · simp
    · simp

/-- For `z : Fin (v + 1) → 𝔽₂`: `z` is a common zero of the forms `toFinForm v h`, `h ∈ rawForms C`,
iff its extension by zero is a common zero of the raw forms. -/
theorem toFinForm_root_iff (z : Fin (v + 1) → ZMod 2) :
    (∀ h ∈ rawForms C, ∑ ij ∈ toFinForm v h, z ij.1 * z ij.2 = 0) ↔
      ∀ h ∈ rawForms C, evalN h (extendZero z) = 0 := by
  simp only [sum_toFinForm]

/-- The extension of `(1, x)` has `z₀ = 1`. -/
@[simp] theorem extendZero_cons_zero (x : Fin v → ZMod 2) :
    extendZero (Fin.cons 1 x : Fin (v + 1) → ZMod 2) 0 = 1 := by
  simp [extendZero]

/-- Lemma 3.16 completeness, front end: the honest assignment `x ↦ (z₁, …, z_v)` of `x`, with
`z₀ = 1` omitted and padding zero. -/
def encodeWitness (v : ℕ) (x : Fin C.n → Bool) : Fin v → ZMod 2 := fun i => rawEncode C x (i + 1)

/-- Lemma 3.16 decoding, front end: the input read back from `(1, z)`. -/
def decodeWitness (v : ℕ) (z : Fin v → ZMod 2) : Fin C.n → Bool :=
  rawDecode C (extendZero (Fin.cons 1 z : Fin (v + 1) → ZMod 2))

/-- For `gapVars C ≤ v`, `(1, encodeWitness C v x)` extended by zero is the raw honest
assignment. -/
theorem extendZero_encodeWitness (hv : gapVars C ≤ v) (x : Fin C.n → Bool) :
    extendZero (Fin.cons 1 (encodeWitness C v x) : Fin (v + 1) → ZMod 2) = rawEncode C x := by
  funext i
  rcases i with _ | k
  · simp [rawEncode_zero]
  · by_cases hk : k + 1 < v + 1
    · have : (⟨k + 1, hk⟩ : Fin (v + 1)) = Fin.succ ⟨k, by omega⟩ := rfl
      simp only [extendZero, dif_pos hk, this, Fin.cons_succ, encodeWitness]
    · simp only [extendZero, dif_neg hk]
      exact (rawEncode_of_lt C x (by omega)).symm

/-- Lemma 3.16 completeness, front end, on `Fin (v + 1)`: for `gapVars C ≤ v` and `C(x) = 1`,
`(1, encodeWitness C v x)` is a common zero of the forms `toFinForm v h`, `h ∈ rawForms C`. -/
theorem encodeWitness_spec (hv : gapVars C ≤ v) {x : Fin C.n → Bool} (hx : C.eval x = true) :
    ∀ h ∈ rawForms C, ∑ ij ∈ toFinForm v h,
      (Fin.cons 1 (encodeWitness C v x) : Fin (v + 1) → ZMod 2) ij.1 *
        (Fin.cons 1 (encodeWitness C v x) : Fin (v + 1) → ZMod 2) ij.2 = 0 := by
  intro h hh
  rw [sum_toFinForm, extendZero_encodeWitness C hv]
  exact rawEncode_spec C hx h hh

/-- Lemma 3.16 decoding, front end, on `Fin (v + 1)` (any `v`): if `(1, z)` is a common zero of
the forms `toFinForm v h`, `h ∈ rawForms C`, then `decodeWitness C v z` satisfies `C`. -/
theorem decodeWitness_spec (z : Fin v → ZMod 2)
    (hz : ∀ h ∈ rawForms C, ∑ ij ∈ toFinForm v h,
      (Fin.cons 1 z : Fin (v + 1) → ZMod 2) ij.1 * (Fin.cons 1 z : Fin (v + 1) → ZMod 2) ij.2 = 0) :
    C.eval (decodeWitness C v z) = true :=
  rawDecode_spec C (extendZero_cons_zero z) ((toFinForm_root_iff C _).1 hz)

/-- WE paper App. A.1 + Song, Lemma 3.2, on `Fin (v + 1)`: for `gapVars C ≤ v`, the forms
`toFinForm v h`, `h ∈ rawForms C`, have a common zero of the form `(1, z)` iff `C` is
satisfiable. With `gapForms C v := (rawForms C).map (toFinForm v)` this is
`QuadSat (gapForms C v) ↔ C.Satisfiable` after unfolding `QuadSat` and `Form.eval`. -/
theorem finForms_sat_iff (hv : gapVars C ≤ v) :
    (∃ z : Fin v → ZMod 2, ∀ h ∈ rawForms C, ∑ ij ∈ toFinForm v h,
      (Fin.cons 1 z : Fin (v + 1) → ZMod 2) ij.1 * (Fin.cons 1 z : Fin (v + 1) → ZMod 2) ij.2 = 0)
      ↔ C.Satisfiable :=
  ⟨fun ⟨z, hz⟩ => ⟨_, decodeWitness_spec C z hz⟩,
    fun ⟨_, hx⟩ => ⟨_, encodeWitness_spec C hv hx⟩⟩

end MerkleWE.Lemma316
