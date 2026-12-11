import MerkleWE.Lemma316.Basic
import MerkleWE.Lemma316.FrontEnd.Encoding

/-!
# Lemma 3.16, front end III: the encoding as forms in `v` variables

WE paper App. A.1: "Apply the sparse quadratic encoding of [Son26, Lemma 3.2], pad with unused
variables, set to zero in the honest assignment, to `v = Θ(n)` variables". This file packages the
raw forms of `MerkleWE.Lemma316.FrontEnd.Encoding` as forms `Form v` in `z = (z₀, z₁, …, z_v)`
(`MerkleWE.Lemma316.Basic`), for any `v ≥ gapVars C`; the coordinates `gapVars C + 1, …, v` are
the padding.

## Results

* `gapForms_sat_iff`: **Song's Lemma 3.2 for the circuit**: `QuadSat (gapForms C v)` iff `C` is
  satisfiable.
* `encodeWitness_root`: the honest assignment of a satisfying input is a root `(1, x)` (the input of
  Song's Lemma 3.13, completeness).
* `decodeWitness_root`: every root `(1, z)` reads back to a satisfying input (decoding).
* `gapForms_card_le`: every form has at most `v + 2` monomials, the hypothesis
  `∀ h ∈ Q, h.card ≤ P.n + 2` under which Song's Lemma 6.2 is formalized (with `P.n = v`).
-/

namespace MerkleWE.Lemma316

open MerkleWE

variable (C : Circuit) {v : ℕ}

/-- WE paper App. A.1 + Song, Lemma 3.2. The sparse quadratic encoding of `C`, padded to `v`
variables: the raw forms `rawForms C` as forms in `z = (z₀, …, z_v)`. For `gapVars C ≤ v` no
monomial is dropped (`rawForms_bound`). -/
def gapForms (C : Circuit) (v : ℕ) : List (Form v) := (rawForms C).map (toFinForm v)

/-- The forms of `gapForms C v` are the transported raw forms. -/
theorem mem_gapForms {h : Form v} : h ∈ gapForms C v ↔ ∃ h' ∈ rawForms C, toFinForm v h' = h :=
  List.mem_map

/-- One form per raw form, in the same order. -/
theorem length_gapForms : (gapForms C v).length = (rawForms C).length :=
  List.length_map _

/-- The value of a transported form is the value of the raw form at the extension by zero. -/
theorem eval_toFinForm (h : Finset (ℕ × ℕ)) (z : Fin (v + 1) → ZMod 2) :
    Form.eval (toFinForm v h) z = evalN h (extendZero z) := by
  rw [Form.eval_def, sum_toFinForm]

/-- **Lemma 3.16 completeness, front end.** For `gapVars C ≤ v` and `C(x) = 1`, the honest
assignment `(1, encodeWitness C v x)` is a common zero of `gapForms C v`. -/
theorem encodeWitness_root (hv : gapVars C ≤ v) {x : Fin C.n → Bool} (hx : C.eval x = true) :
    ∀ h ∈ gapForms C v, h.eval (Fin.cons 1 (encodeWitness C v x)) = 0 := by
  simp only [gapForms, List.forall_mem_map, Form.eval_def]
  exact encodeWitness_spec C hv hx

/-- **Lemma 3.16 decoding, front end.** If `(1, z)` is a common zero of `gapForms C v`, then
`decodeWitness C v z` satisfies `C` (for every `v`). -/
theorem decodeWitness_root {z : Fin v → ZMod 2}
    (hz : ∀ h ∈ gapForms C v, h.eval (Fin.cons 1 z) = 0) :
    C.eval (decodeWitness C v z) = true := by
  simp only [gapForms, List.forall_mem_map, Form.eval_def] at hz
  exact decodeWitness_spec C z hz

/-- **WE paper App. A.1 + Song, Lemma 3.2.** For `gapVars C ≤ v`, the padded sparse quadratic
encoding of `C` is satisfiable (`QuadSat`) iff `C` is. -/
theorem gapForms_sat_iff (hv : gapVars C ≤ v) : QuadSat (gapForms C v) ↔ C.Satisfiable :=
  ⟨fun ⟨_, hz⟩ => ⟨_, decodeWitness_root C hz⟩,
    fun ⟨_, hx⟩ => ⟨_, encodeWitness_root C hv hx⟩⟩

/-- Song §3.3 ("at most five nonzero coefficients"), in the form used by Lemma 6.2: for
`gapVars C ≤ v` every form of `gapForms C v` has at most `v + 2` monomials, since it has at
most five and `v ≥ gapVars C ≥ 4`. -/
theorem gapForms_card_le (hv : gapVars C ≤ v) : ∀ h ∈ gapForms C v, h.card ≤ v + 2 := by
  simp only [gapForms, List.forall_mem_map]
  intro h hh
  have h1 := card_toFinForm_le (v := v) h
  have h2 := rawForms_card_le C hh
  have h3 := four_le_gapVars C
  omega

/-- Song §3.3. Every form of `gapForms C v` has at most five monomials. -/
theorem gapForms_card_le_five : ∀ h ∈ gapForms C v, h.card ≤ 5 := by
  simp only [gapForms, List.forall_mem_map]
  exact fun h hh => (card_toFinForm_le h).trans (rawForms_card_le C hh)

/-- Every monomial `(i, j)` of a form of `gapForms C v` has `i ≤ j ≤ gapVars C`. -/
theorem gapForms_bound {h : Form v} (hh : h ∈ gapForms C v) {ij : Fin (v + 1) × Fin (v + 1)}
    (hij : ij ∈ h) : ij.1 ≤ ij.2 ∧ (ij.2 : ℕ) ≤ gapVars C := by
  obtain ⟨h', hh', rfl⟩ := (mem_gapForms C).1 hh
  exact toFinForm_bound C hh' hij

end MerkleWE.Lemma316
