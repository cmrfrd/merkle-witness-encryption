import Mathlib

/-!
# Rank charging (Song, Lemmas 4.2 and 4.3)

The heavy branch of Song's soundness proof for the gap reduction (the WE paper's
Lemma 3.16, App. A). A nonzero polynomial minor `Δ = det C(X)` of the moment
matrix charges every rank deficit of `C(s)` at a sample point `s` to a zero of
`Δ` at `s`, so the total deficit is at most `deg Δ`.

This file is generic: `C` is any square matrix over `K[X]` for a field `K`.

* `pow_dvd_det`: **Song's Lemma 4.2** (determinantal divisor). With
  `δₛ := κ − rank C(s)`, `(X − s)^δₛ ∣ det C`. Song localizes at `X − s` and
  uses a Smith normal form; we use Gaussian elimination of `C(s)` over `K`
  instead (transvections `P`, `Q` with `P · C(s) · Q` diagonal), lift `P` and
  `Q` to constant matrices over `K[X]`, and pull `X − s` out of every row whose
  diagonal entry vanishes. Unlike Song's statement it needs no `det C ≠ 0`.
* `natDegree_det_le`: entries of degree at most `D` give `deg det C ≤ κD`.
* `sum_deficit_le`: the displayed bound of Song's proof of Lemma 4.3,
  `∑ₛ δₛ ≤ deg Δ ≤ κD`, via root multiplicities.
* `rank_charging`: the generic part of **Song's Lemma 4.3** (rank charging):
  if `rank C(s) ≤ wₛ` for every `s ∈ K`, then `κ(q − D) ≤ ∑ₛ wₛ` with
  `q = |K|`. Song applies it with `D = W_deg` and `wₛ = ∑_ℓ wt(T_{ℓ,s})`
  (Lemma 4.1), which gives `wt(T) ≥ R₀ = κ(q − W_deg)`.
-/

namespace MerkleWE.Lemma316

open Polynomial Matrix

variable {K : Type*} [Field K] {κ : ℕ}

/-- If `p` divides every entry of the rows in `S`, then `p ^ |S|` divides the
determinant. -/
theorem pow_card_dvd_det_of_dvd_rows {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) (p : R) (S : Finset n) (h : ∀ i ∈ S, ∀ j, p ∣ B i j) :
    p ^ S.card ∣ B.det := by
  have hfac : ∀ i j, ∃ c, B i j = (if i ∈ S then p else 1) * c := by
    intro i j
    by_cases hi : i ∈ S
    · obtain ⟨c, hc⟩ := h i hi j
      exact ⟨c, by rw [if_pos hi, hc]⟩
    · exact ⟨B i j, by rw [if_neg hi, one_mul]⟩
  choose B' hB' using hfac
  have hB : B = Matrix.of fun i j => (if i ∈ S then p else 1) * B' i j := by
    ext i j
    exact hB' i j
  rw [hB, det_mul_column, Fintype.prod_ite_mem, Finset.prod_const]
  exact dvd_mul_right _ _

/-- **Song's Lemma 4.2 (determinantal divisor).** For a square matrix `A` over
`K[X]` and a point `s ∈ K`, `(X − s)^δₛ` divides `det A`, where
`δₛ = κ − rank A(s)` is the rank deficit of `A` specialized at `s`. (Song
assumes `det A ≠ 0`; the divisibility holds without it.) -/
theorem pow_dvd_det (A : Matrix (Fin κ) (Fin κ) K[X]) (s : K) :
    (X - C s) ^ (κ - (A.map (eval s)).rank) ∣ A.det := by
  classical
  obtain ⟨L, L', D, hD⟩ :=
    Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal (A.map (eval s))
  set P := (L.map TransvectionStruct.toMatrix).prod
  set Q := (L'.map TransvectionStruct.toMatrix).prod
  have hP : P.det = 1 := TransvectionStruct.det_toMatrix_prod L
  have hQ : Q.det = 1 := TransvectionStruct.det_toMatrix_prod L'
  -- The rank of `A(s)` is the number of nonzero diagonal entries.
  have hrank : (A.map (eval s)).rank = Fintype.card {i // D i ≠ 0} := by
    rw [← rank_diagonal, ← hD, rank_mul_eq_left_of_isUnit_det _ _ (by rw [hQ]; exact isUnit_one),
      rank_mul_eq_right_of_isUnit_det _ _ (by rw [hP]; exact isUnit_one)]
  -- Lift the elimination to constant matrices over `K[X]`.
  set B := P.map C * A * Q.map C with hBdef
  have hdetC : ∀ M : Matrix (Fin κ) (Fin κ) K, M.det = 1 → (M.map C).det = 1 := by
    intro M hM
    rw [show M.map C = C.mapMatrix M from rfl, ← RingHom.map_det, hM, map_one]
  have hB : B.det = A.det := by
    rw [hBdef, det_mul, det_mul, hdetC P hP, hdetC Q hQ, one_mul, mul_one]
  have hevalC : ∀ M : Matrix (Fin κ) (Fin κ) K, (M.map C).map (eval s) = M := by
    intro M
    ext i j
    simp
  have hBs : B.map (eval s) = diagonal D := by
    rw [hBdef, ← coe_evalRingHom, Matrix.map_mul, Matrix.map_mul, coe_evalRingHom, hevalC,
      hevalC, hD]
  -- Every row of `B` with a zero diagonal entry vanishes at `s`.
  have hrows : ∀ i ∈ Finset.univ.filter (fun i => D i = 0), ∀ j, X - C s ∣ B i j := by
    intro i hi j
    rw [Finset.mem_filter] at hi
    rw [dvd_iff_isRoot, IsRoot.def]
    have := congr_fun (congr_fun hBs i) j
    rw [Matrix.map_apply] at this
    rw [this, diagonal_apply]
    split_ifs with hij
    · subst hij; exact hi.2
    · rfl
  have hdvd := pow_card_dvd_det_of_dvd_rows B (X - C s) _ hrows
  rw [hB] at hdvd
  have hcard : κ - (A.map (eval s)).rank = (Finset.univ.filter (fun i => D i = 0)).card := by
    rw [hrank, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin κ)))
      (fun i => D i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [ne_eq] at this ⊢
    omega
  rwa [hcard]

/-- The degree bound on a polynomial determinant: if every entry of `A` has
degree at most `D`, then `deg det A ≤ κD` (Song's proof of Lemma 4.3,
`deg Δ ≤ κ W_deg`). -/
theorem natDegree_det_le {R : Type*} [CommRing R] (A : Matrix (Fin κ) (Fin κ) R[X]) {D : ℕ}
    (h : ∀ a b, (A a b).natDegree ≤ D) : A.det.natDegree ≤ κ * D := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc natDegree (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ natDegree (∏ i, A (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg | sg
        · rw [sg, one_smul]
        · rw [sg, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i, natDegree (A (σ i) i) := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin κ, D := Finset.sum_le_sum fun i _ => h _ _
    _ = κ * D := by simp

/-- **Total rank deficit (Song's proof of Lemma 4.3).** If `det A ≠ 0` and every
entry of `A` has degree at most `D`, the rank deficits `δₛ = κ − rank A(s)` over
all points `s` of a finite field sum to at most `deg det A ≤ κD`: distinct
points give coprime factors `(X − s)^δₛ` of `det A` (Lemma 4.2). -/
theorem sum_deficit_le [Fintype K] (A : Matrix (Fin κ) (Fin κ) K[X]) (hA : A.det ≠ 0) {D : ℕ}
    (h : ∀ a b, (A a b).natDegree ≤ D) :
    ∑ s : K, (κ - (A.map (eval s)).rank) ≤ κ * D := by
  classical
  calc ∑ s : K, (κ - (A.map (eval s)).rank)
      ≤ ∑ s : K, A.det.rootMultiplicity s :=
        Finset.sum_le_sum fun s _ => (le_rootMultiplicity_iff hA).2 (pow_dvd_det A s)
    _ = ∑ s : K, A.det.roots.count s := by simp only [count_roots]
    _ = Multiset.card A.det.roots := Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a
    _ ≤ A.det.natDegree := card_roots' _
    _ ≤ κ * D := natDegree_det_le A h

/-- **Song's Lemma 4.3 (rank charging), generic part.** Let `A` be a square
matrix over `K[X]` with `det A ≠ 0` and entries of degree at most `D`, over a
finite field `K` with `q` elements. If `rank A(s) ≤ wₛ` for every `s ∈ K`, then
`κ(q − D) ≤ ∑ₛ wₛ`. With `D = W_deg` and `wₛ` the table weight at `s`
(Lemma 4.1), this is `wt(T) ≥ R₀ = κ(q − W_deg)`. -/
theorem rank_charging [Fintype K] (A : Matrix (Fin κ) (Fin κ) K[X]) (hA : A.det ≠ 0) {D : ℕ}
    (h : ∀ a b, (A a b).natDegree ≤ D) (w : K → ℕ) (hw : ∀ s, (A.map (eval s)).rank ≤ w s) :
    κ * (Fintype.card K - D) ≤ ∑ s, w s := by
  have h1 := sum_deficit_le A hA h
  have h2 : ∑ s : K, (A.map (eval s)).rank + ∑ s : K, (κ - (A.map (eval s)).rank)
      = Fintype.card K * κ := by
    rw [← Finset.sum_add_distrib]
    simp only [Nat.add_sub_cancel' (rank_le_width _), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have h3 : ∑ s : K, (A.map (eval s)).rank ≤ ∑ s, w s := Finset.sum_le_sum fun s _ => hw s
  rw [Nat.mul_sub, mul_comm κ]
  omega

end MerkleWE.Lemma316
