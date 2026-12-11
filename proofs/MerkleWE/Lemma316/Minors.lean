import Mathlib

/-!
# Nonzero minors and short column recurrences (Song, §4.2 and Lemma 5.2)

The linear algebra behind the rank dichotomy in Song's soundness proof for the gap
reduction (the WE paper's Lemma 3.16, App. A). Both statements are generic,
for a matrix `H` over a field with `κ` columns.

* `exists_det_submatrix_ne_zero`: if the columns of `H` are linearly
  independent, some choice of `κ` rows gives a nonzero `κ × κ` minor. This is
  the step "since the rank is at least `κ`, there is a `κ × κ` submatrix with
  nonzero determinant" of Song's proof of Lemma 4.3, used contrapositively in
  the light branch: if every such minor vanishes, the columns are dependent.
* `exists_col_recurrence`: **Song's Lemma 5.2 (short recurrence), linear
  algebra part.** If the columns are linearly dependent, some column `m < κ`
  is a linear combination of the columns before it, with the same
  coefficients in every row. For the Hankel matrix `H a b = u (a + b)` this is
  a monic linear recurrence of order `m < κ` for the moment sequence `u`,
  holding at every row index. Song takes the least dependent prefix; we take
  the largest index carrying a nonzero coefficient of a dependency, which gives
  the same conclusion.
-/

namespace MerkleWE.Lemma316

open Matrix

variable {F : Type*} [Field F]

/-- **Nonzero maximal minor (Song, proof of Lemma 4.3).** If the columns of
`H` are linearly independent, some row selection `rsel` makes the square
submatrix `H.submatrix rsel id` invertible, i.e. gives a nonzero maximal minor.
(Stated for any finite row type and any finite column type; Song's use has
rows `Fin W_iso` and columns `Fin κ`.) -/
theorem exists_det_submatrix_ne_zero {ι n : Type*} [Finite ι] [Fintype n] [DecidableEq n]
    (H : Matrix ι n F) (h : LinearIndependent F H.col) :
    ∃ rsel : n → ι, (H.submatrix rsel id).det ≠ 0 := by
  classical
  -- `rank H = |n|`, computed from the columns and then from the rows.
  have hrank : H.rank = Fintype.card n := by
    rw [rank_eq_finrank_span_cols, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp h]
  -- A linearly independent family of rows spanning the row space.
  obtain ⟨ι', a, ha, hspan, hli⟩ := exists_linearIndependent' F H.row
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = Fintype.card n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_row, hrank]
  let e : n ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent F (H.submatrix (a ∘ e) id).row := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

/-- **Song's Lemma 5.2 (short recurrence), linear algebra part.** If the `κ`
columns of `H` are linearly dependent, there is an index `m < κ` and
coefficients `coef` such that, in every row `a`, column `m` is the combination
`∑_{b < m} coef b · H a b` of the earlier columns. For a Hankel matrix
`H a b = u (a + b)` this is the monic recurrence
`u (a + m) = ∑_{b < m} coef b · u (a + b)` of order `m < κ` at every row `a`.
(Rows may be indexed by any type.) -/
theorem exists_col_recurrence {ι : Type*} {κ : ℕ} (H : Matrix ι (Fin κ) F)
    (h : ¬ LinearIndependent F H.col) :
    ∃ (m : ℕ) (hm : m < κ) (coef : Fin m → F),
      ∀ a, H a ⟨m, hm⟩ = ∑ b : Fin m, coef b * H a ⟨b, b.isLt.trans hm⟩ := by
  classical
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  -- `m` is the largest index with a nonzero coefficient.
  set S := Finset.univ.filter (fun j => g j ≠ 0)
  have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
  set m := S.max' hS
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hgt : ∀ j, m < j → g j = 0 := by
    intro j hj
    by_contra hne
    exact absurd (S.le_max' j (by simp [S, hne])) (not_le.mpr hj)
  refine ⟨m, m.isLt, fun b => -(g m)⁻¹ * g ⟨b, b.isLt.trans m.isLt⟩, fun a => ?_⟩
  -- Row `a` of the dependency, written as a sum over `ℕ`.
  let f : ℕ → F := fun j => if hj : j < κ then g ⟨j, hj⟩ * H a ⟨j, hj⟩ else 0
  have hrow : ∑ j ∈ Finset.range κ, f j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have := congr_fun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa [f] using this
  have hsplit : ∑ j ∈ Finset.range κ, f j = ∑ j ∈ Finset.range (m + 1), f j := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt m.isLt)) ?_
    intro j hj hj'
    simp only [Finset.mem_range, not_lt] at hj hj'
    simp only [f, dif_pos hj]
    rw [hgt ⟨j, hj⟩ (Fin.lt_def.mpr (by simpa using hj')), zero_mul]
  rw [hsplit, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hrow
  simp only [f, dif_pos m.isLt, dif_pos (Fin.isLt _ |>.trans m.isLt)] at hrow
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, inv_mul_eq_iff_eq_mul₀ hgm]
  linear_combination hrow

end MerkleWE.Lemma316
