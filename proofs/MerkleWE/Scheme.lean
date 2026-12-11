import MerkleWE.Gadget

/-!
# Construction 4.2 instantiated with the one-hot gadget

`MerkleWE.Gadget` indexes the gadget's columns and rows by the types `Col C`
and `Row C`. An implementation numbers them: it fixes bijections
`eC : Col C ≃ Fin M` and `eR : Row C ≃ Fin ℓ` and stores the matrix
`A ∈ 𝔽₂^{ℓ×M}` (`matA`) and the target `s ∈ 𝔽₂^ℓ` (`vecS`). Every result here
holds for *every* such numbering, so it applies whatever order the Rust code
uses.

This file connects the gadget to the linear-algebra steps of the scheme
(`MerkleWE.Construction`, `MerkleWE.Sharing`):

* `sum_matA_iff`: the matrix solutions `∑_{m∈S} a_m = s` are exactly the
  numbered gadget solutions (Definition 3.14).
* `scheme_correct`: **§4.3.** On a satisfying input `x`, decrypting with the
  support of `x` returns the message bit, provided every puzzle in the support
  solves to its share.
* `scheme_sound`, `scheme_privacy`: **§4.4.** On an unsatisfiable circuit every
  matrix solution has at least `K = n + 2g + 2` columns, so the shares on any
  set of fewer than `K` puzzles have the same distribution for both bits
  (Lemma 3.13).
* `scheme_extract`: **§4.5, steps 3 and 4.** If the solved puzzles `U` number
  fewer than `K` and their columns span `s`, the extractor finds `S ⊆ U` with
  `∑_{m∈S} a_m = s` and decodes a satisfying input from it.

The probabilistic parts (puzzle errors, Lemma 3.10; the query bound, Lemma 3.11)
are in `MerkleWE.Puzzle`, `MerkleWE.Guessing` and `MerkleWE.Bounds`.
-/

namespace MerkleWE

open Matrix

variable {C : Circuit} {M ℓ : ℕ}

/-- The gadget matrix `A ∈ 𝔽₂^{ℓ×M}` under the numbering `eC`, `eR`. -/
def matA (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) : Fin M → Vec ℓ :=
  fun m r => colVec (eC.symm m) (eR.symm r)

/-- The gadget target `s ∈ 𝔽₂^ℓ` under the row numbering `eR`. -/
def vecS (eR : Row C ≃ Fin ℓ) : Vec ℓ := fun r => targetVec C (eR.symm r)

/-- The target is nonzero (Definition 3.15). -/
theorem vecS_ne_zero (eR : Row C ≃ Fin ℓ) : vecS eR ≠ 0 := by
  intro h
  apply targetVec_ne_zero C
  funext r
  have := congrFun h (eR r)
  simpa [vecS] using this

/-- **Definition 3.14 under a numbering.** A set `S` of column numbers is a
solution of `(A, s)` iff the columns it numbers form a gadget solution. -/
theorem sum_matA_iff (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) (S : Finset (Fin M)) :
    ∑ m ∈ S, matA eC eR m = vecS eR ↔ IsSolution (S.map eC.symm.toEmbedding) := by
  rw [isSolution_iff_sum, funext_iff, funext_iff]
  -- Both sides are row-wise equalities; match rows through `eR`.
  have hrow : ∀ r : Fin ℓ, (∑ m ∈ S, matA eC eR m) r =
      (∑ c ∈ S.map eC.symm.toEmbedding, colVec c) (eR.symm r) := by
    intro r
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_map]
    rfl
  constructor
  · intro h r
    have := h (eR r)
    rwa [hrow, Equiv.symm_apply_apply, vecS, Equiv.symm_apply_apply] at this
  · intro h r
    rw [hrow]
    exact h (eR.symm r)

/-- The support of `x`, numbered by `eC`. -/
def numberedSupport (eC : Col C ≃ Fin M) (x : Fin C.n → Bool) : Finset (Fin M) :=
  (support C x).map eC.toEmbedding

/-- **Completeness under a numbering (Definition 3.15).** The numbered support of a satisfying
input is a solution of `(A, s)` with `k = n + 2g` columns. -/
theorem numberedSupport_spec (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) (x : Fin C.n → Bool)
    (hx : C.eval x = true) :
    ∑ m ∈ numberedSupport eC x, matA eC eR m = vecS eR ∧
      (numberedSupport eC x).card = C.n + 2 * C.g := by
  refine ⟨(sum_matA_iff eC eR _).2 ?_, ?_⟩
  · rw [numberedSupport, Finset.map_map]
    have : eC.toEmbedding.trans eC.symm.toEmbedding = Function.Embedding.refl _ := by
      ext c; simp
    rw [this, Finset.map_refl]
    exact support_isSolution x hx
  · rw [numberedSupport, Finset.card_map, support_card]

/-- **§4.3 (correctness), for the gadget.** Let `C(x) = 1` and let `u` be a
sharing vector with `⟨u, s⟩ = b`. If every puzzle in the numbered support of `x`
solves to its share `⟨u, a_m⟩`, then `Dec` returns `b`. -/
theorem scheme_correct (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) (x : Fin C.n → Bool)
    (hx : C.eval x = true) (u : Vec ℓ) (b : ZMod 2) (hb : u ⬝ᵥ vecS eR = b)
    (solve : Fin M → Option (ZMod 2))
    (hsolve : ∀ m ∈ numberedSupport eC x, solve m = some (u ⬝ᵥ matA eC eR m)) :
    dec (numberedSupport eC x) solve = some b :=
  dec_correct (matA eC eR) (vecS eR) u b _ solve hb (numberedSupport_spec eC eR x hx).1 hsolve

/-- **Soundness under a numbering (Definition 3.15).** If `C` is
unsatisfiable, every solution of `(A, s)` has at least `K = n + 2g + 2`
columns. -/
theorem scheme_sound (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) (hunsat : ∀ x, C.eval x = false)
    (S : Finset (Fin M)) (hS : ∑ m ∈ S, matA eC eR m = vecS eR) :
    C.n + 2 * C.g + 2 ≤ S.card := by
  have := unsat_solution_card hunsat ((sum_matA_iff eC eR S).1 hS)
  rwa [Finset.card_map] at this

/-- **§4.4 (fewer than `K` shares are independent of the message), for the
gadget.** If `C` is unsatisfiable and `|U| < n + 2g + 2`, every pattern of
shares on `U` arises from equally many sharing vectors for `b = 0` and `b = 1`
(Lemma 3.13). -/
theorem scheme_privacy (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ)
    (hunsat : ∀ x, C.eval x = false) (U : Finset (Fin M)) (hU : U.card < C.n + 2 * C.g + 2)
    (y : Fin M → ZMod 2) :
    (consistent (matA eC eR) (vecS eR) U y 0).card =
      (consistent (matA eC eR) (vecS eR) U y 1).card :=
  privacy_of_unsat (matA eC eR) (vecS eR) U (scheme_sound eC eR hunsat) hU y

/-- **§4.4, distributional form, for the gadget.** Under the hypotheses of
`scheme_privacy`, a uniform sharing vector on the hyperplane `⟨u, s⟩ = b` gives
each share pattern on `U` with the same probability for `b = 0` and `b = 1`. -/
theorem scheme_privacy_prob (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ)
    (hunsat : ∀ x, C.eval x = false) (U : Finset (Fin M)) (hU : U.card < C.n + 2 * C.g + 2)
    (y : Fin M → ZMod 2) :
    ((consistent (matA eC eR) (vecS eR) U y 0).card : ℚ) /
        (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ vecS eR = 0).card =
      ((consistent (matA eC eR) (vecS eR) U y 1).card : ℚ) /
        (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ vecS eR = 1).card :=
  privacy_of_unsat_prob (matA eC eR) (vecS eR) (vecS_ne_zero eR) U (scheme_sound eC eR hunsat) hU y

/-- **§4.5 (extractor steps 3 and 4), for the gadget.** If the solved puzzles
`U` number fewer than `K = n + 2g + 2` and `s ∈ span{a_m : m ∈ U}`, there is a
solution `S ⊆ U` of `(A, s)`, and decoding it gives a satisfying input. -/
theorem scheme_extract (eC : Col C ≃ Fin M) (eR : Row C ≃ Fin ℓ) (U : Finset (Fin M))
    (hU : U.card < C.n + 2 * C.g + 2)
    (hspan : vecS eR ∈ Submodule.span (ZMod 2) (matA eC eR '' (U : Set (Fin M)))) :
    ∃ S ⊆ U, ∑ m ∈ S, matA eC eR m = vecS eR ∧
      C.eval (decode C (S.map eC.symm.toEmbedding)) = true := by
  obtain ⟨S, hSU, hS, hcard⟩ := extract_solution (matA eC eR) (vecS eR) U hspan
  have hsol := (sum_matA_iff eC eR S).1 hS
  refine ⟨S, hSU, hS, decode_sound hsol ?_⟩
  rw [Finset.card_map]
  omega

end MerkleWE
