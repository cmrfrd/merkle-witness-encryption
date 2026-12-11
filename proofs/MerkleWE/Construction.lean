import MerkleWE.Sharing

/-!
# Construction 4.2: the linear-algebra steps

Construction 4.2 encrypts a bit `b` under a syndrome-decoding instance `(A, s)`
by secret-sharing `b` with the linear scheme of Definition 3.12 (shares
`yᵢ = ⟨u, aᵢ⟩` with `⟨u, s⟩ = b`) and hiding each share in a Merkle puzzle.
This file formalizes the parts of the correctness, security and
extractability proofs that are pure linear algebra over `𝔽₂`.

* `mem_span_iff_subset_sum`: over `𝔽₂`, `s` lies in the span of the columns
  `{aᵢ : i ∈ U}` iff some subset `S ⊆ U` of them sums to `s`. This is the
  equivalence used in §4.4 ("no subset of the columns in `U` sums to `s`.
  Equivalently, `s ∉ span{aᵢ : i ∈ U}`") and in step 3 of the extractor in
  §4.5 (Gaussian elimination finds `S ⊆ U` with `∑_{i∈S} aᵢ = s`).
* `not_mem_span_of_card_lt`: §4.4, first step. If every solution has at least
  `K` columns and `|U| < K`, then `s ∉ span{aᵢ : i ∈ U}`.
* `extract_solution`: §4.5, step 3. If `s` is in the span of the solved
  columns, there is a solution inside `U`, of size at most `|U|`.
* `dec`, `dec_eq_none_iff` and `dec_correct`: a model of `Dec`
  (Construction 4.2), which outputs `⊥` iff some puzzle of the support fails,
  and its correctness (§4.3), conditioned on every puzzle in `S` solving to its
  share. The probability that a puzzle fails to solve is bounded separately
  (Lemma 3.10, `MerkleWE.Puzzle`).
* `privacy_of_unsat`, `privacy_of_unsat_prob`: §4.4, "fewer than `K` shares are
  independent of the message": Lemma 3.13 (`card_shares_eq`) applied through
  `not_mem_span_of_card_lt`, as counts and as probabilities.

The three span lemmas are stated for columns indexed by any type `ι` with
values in any `𝔽₂`-module `V`. With `ι = Fin M` and `V = Vec ℓ` they are the
statements about a matrix `A ∈ 𝔽₂^{ℓ×M}`; the gadget (`MerkleWE.Gadget`) uses
them with columns and rows indexed by its own types.
-/

namespace MerkleWE

open Matrix

variable {ℓ M : ℕ}

/-- **§4.4 / §4.5 (span over `𝔽₂` = subset sums).** Over `𝔽₂`, a vector lies in
the span of the columns `{aᵢ : i ∈ U}` iff it is the sum of some subset of
them. This is the equivalence between "`s ∉ span{aᵢ : i ∈ U}`" and "no subset
of the columns in `U` sums to `s`" used in §4.4, and it is what Gaussian
elimination computes in step 3 of the extractor (§4.5). -/
theorem mem_span_iff_subset_sum {ι V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    (A : ι → V) (U : Finset ι) (s : V) :
    s ∈ Submodule.span (ZMod 2) (A '' U) ↔ ∃ S ⊆ U, ∑ i ∈ S, A i = s := by
  constructor
  · intro hs
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 2)).1 hs
    -- Take the support of the coefficient vector: every nonzero coefficient is `1`.
    refine ⟨l.support, fun i hi => ?_, ?_⟩
    · exact Finset.mem_coe.1 (hl (Finset.mem_coe.2 hi))
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.1 hi), one_smul]
  · rintro ⟨S, hSU, rfl⟩
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, hSU hi, rfl⟩

/-- **§4.4, first step.** If every solution of `(A, s)` has at least `K`
columns and `|U| < K`, then `s ∉ span{aᵢ : i ∈ U}`: no subset of the columns in
`U` can sum to `s`, because such a subset would be a solution with fewer than
`K` columns. -/
theorem not_mem_span_of_card_lt {ι V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    (A : ι → V) (s : V) (U : Finset ι) {K : ℕ}
    (hsound : ∀ S : Finset ι, ∑ i ∈ S, A i = s → K ≤ S.card) (hU : U.card < K) :
    s ∉ Submodule.span (ZMod 2) (A '' U) := by
  intro hs
  obtain ⟨S, hSU, hS⟩ := (mem_span_iff_subset_sum A U s).1 hs
  have := hsound S hS
  have := Finset.card_le_card hSU
  omega

/-- **§4.5, extractor step 3.** If `s` lies in the span of the solved columns
`U`, there is a solution `S ⊆ U` of `(A, s)`; in particular it has at most `|U|`
columns, so it has fewer than `K` columns whenever `|U| < K`. -/
theorem extract_solution {ι V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    (A : ι → V) (s : V) (U : Finset ι)
    (hs : s ∈ Submodule.span (ZMod 2) (A '' U)) :
    ∃ S ⊆ U, ∑ i ∈ S, A i = s ∧ S.card ≤ U.card := by
  obtain ⟨S, hSU, hS⟩ := (mem_span_iff_subset_sum A U s).1 hs
  exact ⟨S, hSU, hS, Finset.card_le_card hSU⟩

/-! ### Decryption -/

/-- A model of `Dec` in Construction 4.2, after `Support` has produced `S`.
`solve i` is the result of `Puz.Solve` on the `i`-th puzzle (`none` is `⊥`).
If some puzzle in `S` fails, the output is `⊥`; otherwise it is the XOR (sum
in `𝔽₂`) of the recovered shares. -/
def dec (S : Finset (Fin M)) (solve : Fin M → Option (ZMod 2)) : Option (ZMod 2) :=
  if ∀ i ∈ S, (solve i).isSome then some (∑ i ∈ S, (solve i).getD 0) else none

/-- `Dec` outputs `⊥` exactly when some puzzle of the support fails to solve
(Construction 4.2, `Dec` step 3). -/
theorem dec_eq_none_iff (S : Finset (Fin M)) (solve : Fin M → Option (ZMod 2)) :
    dec S solve = none ↔ ∃ i ∈ S, solve i = none := by
  unfold dec
  split_ifs with h
  · simp only [false_iff, not_exists, not_and]
    intro i hi hnone
    have := h i hi
    rw [hnone] at this
    exact Bool.false_ne_true this
  · simp only [true_iff]
    simp only [not_forall] at h
    obtain ⟨i, hi, hnone⟩ := h
    exact ⟨i, hi, Option.not_isSome_iff_eq_none.1 (by simpa using hnone)⟩

/-- **§4.3 (correctness of Construction 4.2), conditioned on the puzzles.** Let
`u` be the sharing vector with `⟨u, s⟩ = b`, and let `S` be a solution
(`∑_{i∈S} aᵢ = s`, as `Support` produces from a witness). If every puzzle in `S`
solves to its share `yᵢ = ⟨u, aᵢ⟩`, then `Dec` outputs `b`. -/
theorem dec_correct (A : Fin M → Vec ℓ) (s u : Vec ℓ) (b : ZMod 2) (S : Finset (Fin M))
    (solve : Fin M → Option (ZMod 2)) (hb : u ⬝ᵥ s = b) (hS : ∑ i ∈ S, A i = s)
    (hsolve : ∀ i ∈ S, solve i = some (u ⬝ᵥ A i)) :
    dec S solve = some b := by
  have hall : ∀ i ∈ S, (solve i).isSome := fun i hi => by rw [hsolve i hi]; rfl
  unfold dec
  rw [if_pos hall, ← hb, ← share_sum_of_solution A s u S hS]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hsolve i hi]; rfl

/-! ### Security -/

/-- **§4.4, "fewer than `K` shares are independent of the message".** If every
solution of `(A, s)` has at least `K` columns (soundness of the reduction on an
unsatisfiable circuit) and `|U| < K`, then each pattern `y` of shares on `U`
arises from exactly as many sharing vectors `u` for `b = 0` as for `b = 1`
(Lemma 3.13 via `not_mem_span_of_card_lt`). -/
theorem privacy_of_unsat (A : Fin M → Vec ℓ) (s : Vec ℓ) (U : Finset (Fin M)) {K : ℕ}
    (hsound : ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s → K ≤ S.card) (hU : U.card < K)
    (y : Fin M → ZMod 2) :
    (consistent A s U y 0).card = (consistent A s U y 1).card :=
  card_shares_eq A s U (not_mem_span_of_card_lt A s U hsound hU) y

/-- **§4.4, distributional form.** Under the hypotheses of `privacy_of_unsat`,
and `s ≠ 0` (Definition 3.15 requires a nonzero target), the probability that a
uniform sharing vector on the hyperplane `⟨u, s⟩ = b` yields the share pattern
`y` on `U` is the same for `b = 0` and `b = 1`. -/
theorem privacy_of_unsat_prob (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0)
    (U : Finset (Fin M)) {K : ℕ}
    (hsound : ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s → K ≤ S.card) (hU : U.card < K)
    (y : Fin M → ZMod 2) :
    ((consistent A s U y 0).card : ℚ) / (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 0).card =
      ((consistent A s U y 1).card : ℚ) / (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 1).card :=
  share_distribution_indep A s hs0 U (not_mem_span_of_card_lt A s U hsound hU) y

end MerkleWE
