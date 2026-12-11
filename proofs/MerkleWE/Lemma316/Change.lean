import MerkleWE.Lemma316.System
import MerkleWE.Lemma316.Lift

/-!
# The change of App. A.1 preserves the solutions (WE paper Lemma 3.16, App. A.1)

The WE paper (Guan–Yogev, ePrint 2026/3124, **App. A.1**, "We make one change to the
system") replaces Song's index-fiber consistency conditions (**Definition 3.8(b)** of
ePrint 2026/1655: `F_{i,j,p}(ζ) = F_{i,j,p'}(ζ)` for every two admissible `p, p'` with
`ind p = ind p'`) by the conditions `F_{i,j,p}(ζ) = F_{i,j,p^{(ind p)}}(ζ)`, which compare
each admissible `p` only with the representative `p^{(ind p)}` of **Definition 3.9**. The
paper's argument: "Two multi-indices that agree with a common representative agree with
each other, and so the set of solutions of the system does not change."

* `isSolution_iff_isSolutionOriginal`: the two systems (`IsSolution`, the WE paper's, and
  `IsSolutionOriginal`, Song's) have exactly the same solutions, for `d ≥ 1`.

The forward direction needs no hypothesis: `p` and `p'` both agree with the representative
of their common index. The backward direction takes `p' := p^{(ind p)}`, which is admissible
and has index `ind p` because `ind p ≤ W_ind` (`ind_le_Wind`, `rep_mem_Padm`, `ind_rep`).
-/

namespace MerkleWE.Lemma316

open Polynomial

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]

/-- **WE paper, App. A.1** ("the set of solutions of the system does not change"). For
`d ≥ 1`, imposing the index-fiber consistency of Song's **Definition 3.8(b)** only against
the representative `p^{(ind p)}` of **Definition 3.9** gives the same solution set as
Song's original system, which compares every two admissible multi-indices with the same
index. -/
theorem isSolution_iff_isSolutionOriginal {P : Params} {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hd : 1 ≤ P.d) :
    IsSolution P ζ y Q T ↔ IsSolutionOriginal P ζ y Q T := by
  constructor
  · intro h
    refine
      { degree := h.degree
        consistency := fun i j p hp p' hp' hpp' => ?_
        frobenius := h.frobenius
        linear := h.linear
        forms := h.forms
        symmetry := h.symmetry
        normalization := h.normalization }
    -- Both sides agree with the representative of the common index.
    rw [h.consistency i j p hp, h.consistency i j p' hp', hpp']
  · intro h
    refine
      { degree := h.degree
        consistency := fun i j p hp => ?_
        frobenius := h.frobenius
        linear := h.linear
        forms := h.forms
        symmetry := h.symmetry
        normalization := h.normalization }
    -- Take `p' := p^{(ind p)}`, admissible with index `ind p` since `ind p ≤ W_ind`.
    have hk := P.ind_le_Wind hp
    exact h.consistency i j p hp _ (P.rep_mem_Padm hd hk) (P.ind_rep hd hk).symm

end MerkleWE.Lemma316
