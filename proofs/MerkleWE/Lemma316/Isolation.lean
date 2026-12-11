import Mathlib

/-!
# Vandermonde isolation (Song, Lemma 6.1)

Song's soundness criterion (Lemma 6.2, behind Lemma 3.16 of the WE paper,
App. A) represents every moment sequence `u_{i,j,k}` as a power sum over its own
set of atoms `Ξ_{i,j}` (Lemma 5.3). To compare the atoms of the entries used by
one constraint, it applies Vandermonde isolation to the union of their atom
sets only ("constraint-local synchronization", Figure 5).

* `isolation`: **Song, Lemma 6.1.** If `∑_{ξ ∈ S} c_ξ ξ^k = 0` for every
  `k < N`, where `S` is a finite set of distinct elements and `|S| ≤ N`, then
  every `c_ξ` vanishes. Song states it with `N = |S|`; any longer window is
  allowed here.
* `isolation_local`: the constraint-local form used in the proof of Lemma 6.2.
  A sum over a family `Fs` of entries, each with its own atom set `Ξ t` and
  weights `a t ξ`, vanishes on a window at least as long as the union of the
  atom sets. Then for every atom `ξ` the weights of the entries that contain
  `ξ` add up to zero.

Both hold over any integral domain (Song states Lemma 6.1 over a field).
-/

namespace MerkleWE.Lemma316

open Finset

variable {L : Type*} [CommRing L] [IsDomain L]

/-- **Song, Lemma 6.1 (Isolation).** Let `S` be a finite set of (distinct)
elements and `c : L → L` coefficients. If `∑_{ξ ∈ S} c ξ · ξ^k = 0` for every
`k < N` and `|S| ≤ N`, then `c ξ = 0` for every `ξ ∈ S`. The proof is the
invertibility of the Vandermonde matrix `(ξ^k)_{ξ ∈ S, k < |S|}`. -/
theorem isolation (S : Finset L) (c : L → L) {N : ℕ} (hS : S.card ≤ N)
    (h : ∀ k < N, ∑ ξ ∈ S, c ξ * ξ ^ k = 0) : ∀ ξ ∈ S, c ξ = 0 := by
  -- Enumerate `S` as `f : Fin |S| → L`.
  set f : Fin S.card → L := fun i => (S.equivFin.symm i : L) with hf
  have hinj : Function.Injective f := fun i j hij =>
    S.equivFin.symm.injective (Subtype.ext hij)
  have key : (fun i => c (f i)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i => ?_
    rw [← h i (lt_of_lt_of_le i.isLt hS), ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp S.equivFin.symm (fun ξ : S => c ξ * (ξ : L) ^ (i : ℕ))
  intro ξ hξ
  have := congrFun key (S.equivFin ⟨ξ, hξ⟩)
  simpa [hf] using this

/-- **Constraint-local isolation** (Song, proof of Lemma 6.2, Figure 5). Let
`Fs` be the entries used by one constraint, entry `t` with atom set `Ξ t` and
weights `a t ξ`. If the moment identity
`∑_{t ∈ Fs} ∑_{ξ ∈ Ξ t} a t ξ · ξ^k = 0` holds for every `k < N`, and the union
of the atom sets of these entries has at most `N` elements, then the identity
holds atom by atom: for every `ξ`, the weights `a t ξ` of the entries `t ∈ Fs`
with `ξ ∈ Ξ t` sum to zero. No bound on atoms outside `Fs` is needed. -/
theorem isolation_local [DecidableEq L] {ι : Type*} (Fs : Finset ι) (Ξ : ι → Finset L)
    (a : ι → L → L) {N : ℕ} (hcard : (Fs.biUnion Ξ).card ≤ N)
    (h : ∀ k < N, ∑ t ∈ Fs, ∑ ξ ∈ Ξ t, a t ξ * ξ ^ k = 0) :
    ∀ ξ, ∑ t ∈ Fs with ξ ∈ Ξ t, a t ξ = 0 := by
  -- Regroup the double sum by atoms of the union.
  have hswap : ∀ k, ∑ t ∈ Fs, ∑ ξ ∈ Ξ t, a t ξ * ξ ^ k =
      ∑ ξ ∈ Fs.biUnion Ξ, (∑ t ∈ Fs with ξ ∈ Ξ t, a t ξ) * ξ ^ k := by
    intro k
    simp_rw [Finset.sum_mul]
    refine Finset.sum_comm' fun t ξ => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hξ⟩
      exact ⟨⟨ht, hξ⟩, t, ht, hξ⟩
    · rintro ⟨⟨ht, hξ⟩, -⟩
      exact ⟨ht, hξ⟩
  have hzero := isolation (Fs.biUnion Ξ) (fun ξ => ∑ t ∈ Fs with ξ ∈ Ξ t, a t ξ) hcard
    fun k hk => (hswap k).symm.trans (h k hk)
  intro ξ
  by_cases hξ : ξ ∈ Fs.biUnion Ξ
  · exact hzero ξ hξ
  · -- No entry of `Fs` contains `ξ`, so the sum is empty.
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_filter] at ht
    exact absurd (Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩) hξ

end MerkleWE.Lemma316
