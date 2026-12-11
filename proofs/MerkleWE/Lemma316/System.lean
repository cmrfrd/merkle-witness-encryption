import MerkleWE.Lemma316.Basic

/-!
# The gap system: Song's binary affine system (Definitions 3.7–3.11, App. A.1)

The table, the derived interpolants and moments, and the seven constraint
families of the gap system: Song's system in the form used by the WE paper's
App. A.1 (Guan–Yogev, Lemma 3.16).

* `Cell n r K`: a coordinate `(i, j, ℓ, s)` of the table (§3.5), with
  `0 ≤ i, j ≤ n`, label `ℓ ∈ L = K^r` and sample `s ∈ S = K`. A table is a map
  `Cell n r K → ZMod 2`; there are `M = (n+1)²q^{r+1}` cells (Eq. (2)).
* `weight`, `cellInd`, `tableOf`: the Hamming weight of a table, the unit table
  of one cell, and the table of a set of columns along a numbering
  `e : Fin M ≃ Cell n r K` (`weight_tableOf`, `tableOf_eq_sum`).
* `fval`, `F`, `u`: **Definition 3.7** (the read-out `f_{i,j,p}(s)` and its
  Lagrange interpolant `F_{i,j,p}` over all of `S = K`, of degree `< q`) and
  **Definition 3.9** (the moments `u_{i,j,k} = F_{i,j,p^{(k)}}(ζ)`). All three are
  additive in the table (`AddMonoidHom`s), which is the linear half of
  **Lemma 3.12**.
* `IsSolution`: the seven families of **Definitions 3.8, 3.10, 3.11**, with the
  index-fiber consistency of 3.8(b) imposed only against the representative
  `p^{(ind p)}` (**App. A.1**, "We make one change to the system").
* `IsSolutionOriginal`: the same system with Song's original 3.8(b) (all pairs
  `p, p' ∈ 𝒫` with `ind p = ind p'`). `Change.lean` proves both have the same
  solutions.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

/-! ## Tables -/

/-- §3.5. A coordinate `(i, j, ℓ, s)` of Song's table: matrix indices
`0 ≤ i, j ≤ n`, a label `ℓ ∈ L = K^r` and a sample point `s ∈ S = K`. -/
abbrev Cell (n r : ℕ) (K : Type*) := Fin (n + 1) × Fin (n + 1) × (Fin r → K) × K

/-- The Hamming weight of a table: the number of cells holding a `1`. -/
def weight {α : Type*} [Fintype α] (T : α → ZMod 2) : ℕ := #{c | T c ≠ 0}

theorem weight_def {α : Type*} [Fintype α] (T : α → ZMod 2) : weight T = #{c | T c ≠ 0} := rfl

/-- The unit table with a single `1` at cell `c`. -/
def cellInd {α : Type*} [DecidableEq α] (c : α) : α → ZMod 2 := Pi.single c 1

@[simp]
theorem cellInd_apply {α : Type*} [DecidableEq α] (c c' : α) :
    cellInd c c' = if c' = c then 1 else 0 := by
  simp [cellInd, Pi.single_apply]

/-- The table of a set `S` of columns: the columns are numbered by `e`, and the
table has a `1` exactly at the cells `e i` with `i ∈ S`. -/
def tableOf {α : Type*} {M : ℕ} (e : Fin M ≃ α) (S : Finset (Fin M)) : α → ZMod 2 :=
  fun c => if e.symm c ∈ S then 1 else 0

@[simp]
theorem tableOf_apply {α : Type*} {M : ℕ} (e : Fin M ≃ α) (S : Finset (Fin M)) (c : α) :
    tableOf e S c = if e.symm c ∈ S then 1 else 0 := rfl

/-- The table of `S` has weight `|S|`. -/
theorem weight_tableOf {α : Type*} [Fintype α] {M : ℕ} (e : Fin M ≃ α) (S : Finset (Fin M)) :
    weight (tableOf e S) = S.card := by
  have hS : (univ.filter fun c => tableOf e S c ≠ 0) = S.map e.toEmbedding := by
    ext c
    simp [Finset.mem_map_equiv]
  rw [weight, hS, card_map]

/-- The table of `S` is the sum of the unit tables of its columns. -/
theorem tableOf_eq_sum {α : Type*} [DecidableEq α] {M : ℕ} (e : Fin M ≃ α)
    (S : Finset (Fin M)) : tableOf e S = ∑ x ∈ S, cellInd (e x) := by
  funext c
  rw [Finset.sum_apply]
  simp_rw [tableOf_apply, cellInd_apply, ← Equiv.symm_apply_eq]
  rw [Finset.sum_ite_eq]

/-! ## Interpolants and moments (Definitions 3.7, 3.9) -/

variable {K E : Type*} [Field K] [Fintype K] [CharP K 2] [Field E] [Algebra K E]

variable {n r : ℕ}

/-- **Definition 3.7.** The read-out `f_{i,j,p}(s) = Σ_{ℓ ∈ K^r} T_{i,j,ℓ,s} ∏_h ℓ_h^{p_h} ∈ K`
(with `0⁰ = 1`), additive in the table `T`. -/
def fval (i j : Fin (n + 1)) (p : Fin r → ℕ) (s : K) : (Cell n r K → ZMod 2) →+ K where
  toFun T := ∑ ℓ : Fin r → K, bit K (T (i, j, ℓ, s)) * ∏ h, ℓ h ^ p h
  map_zero' := by simp
  map_add' T T' := by simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem fval_apply (i j : Fin (n + 1)) (p : Fin r → ℕ) (s : K) (T : Cell n r K → ZMod 2) :
    fval i j p s T = ∑ ℓ : Fin r → K, bit K (T (i, j, ℓ, s)) * ∏ h, ℓ h ^ p h := rfl

variable [DecidableEq K]

/-- **Definition 3.7.** The interpolant `F_{i,j,p} ∈ K[X]`: the Lagrange interpolant of
`s ↦ f_{i,j,p}(s)` on all of `S = K`, hence the unique polynomial of degree `< q`
agreeing with `f_{i,j,p}` on `K`. Additive in the table. -/
noncomputable def F (i j : Fin (n + 1)) (p : Fin r → ℕ) : (Cell n r K → ZMod 2) →+ K[X] where
  toFun T := Lagrange.interpolate (univ : Finset K) id (fun s => fval i j p s T)
  map_zero' := by
    simp only [map_zero]
    exact map_zero _
  map_add' T T' := by
    rw [show (fun s => fval i j p s (T + T')) =
        (fun s => fval i j p s T) + fun s => fval i j p s T' from funext fun s => map_add _ _ _,
      map_add]

theorem F_apply (i j : Fin (n + 1)) (p : Fin r → ℕ) (T : Cell n r K → ZMod 2) :
    F i j p T = Lagrange.interpolate (univ : Finset K) id (fun s => fval i j p s T) := rfl

/-- `F_{i,j,p}` agrees with `f_{i,j,p}` at every sample point `s ∈ K`. -/
@[simp]
theorem eval_F (i j : Fin (n + 1)) (p : Fin r → ℕ) (T : Cell n r K → ZMod 2) (s : K) :
    (F i j p T).eval s = fval i j p s T := by
  rw [F_apply]
  exact Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (mem_univ s)

/-- `deg F_{i,j,p} < q`. -/
theorem degree_F_lt (i j : Fin (n + 1)) (p : Fin r → ℕ) (T : Cell n r K → ZMod 2) :
    (F i j p T).degree < Fintype.card K := by
  rw [F_apply, ← card_univ]
  exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)

/-- **Definition 3.9.** The moment `u_{i,j,k} = F_{i,j,p^{(k)}}(ζ) ∈ E`, where
`p^{(k)} = P.rep k` is the fixed representative of the exponent `k`. Additive in the
table. -/
noncomputable def u (P : Params) (ζ : E) (i j : Fin (P.n + 1)) (k : ℕ) :
    (Cell P.n P.r K → ZMod 2) →+ E :=
  (aeval ζ : K[X] →ₐ[K] E).toRingHom.toAddMonoidHom.comp (F i j (P.rep k))

theorem u_apply (P : Params) (ζ : E) (i j : Fin (P.n + 1)) (k : ℕ)
    (T : Cell P.n P.r K → ZMod 2) : u P ζ i j k T = aeval ζ (F i j (P.rep k) T) := rfl

/-! ## The system (Definitions 3.8, 3.10, 3.11; App. A.1) -/

/-- **The gap system**: Song's binary affine system (Definitions 3.8, 3.10, 3.11) in the
form of the WE paper's **App. A.1**, for parameters `P`, generator `ζ ∈ E`, encoding vectors
`y₁, …, y_n ∈ E` (`y i` is Song's `y_{i+1}`) and forms `Q` (Song's `h^{(1)}, …, h^{(L)}`).
The index-fiber consistency 3.8(b) compares each admissible `p` only with the
representative `p^{(ind p)}` of Definition 3.9 (App. A.1); `IsSolutionOriginal` is Song's
original. -/
structure IsSolution (P : Params) (ζ : E) (y : Fin P.n → E) (Q : List (Form P.n))
    (T : Cell P.n P.r K → ZMod 2) : Prop where
  /-- **3.8(a)** Bounded degree: `deg F_{i,j,p} ≤ W_deg` for every admissible `p`. -/
  degree : ∀ i j, ∀ p ∈ P.Padm, ∀ a, P.Wdeg < a → (F i j p T).coeff a = 0
  /-- **3.8(b), App. A.1** Consistency with the representative:
  `F_{i,j,p}(ζ) = F_{i,j,p^{(ind p)}}(ζ)` for every admissible `p`. -/
  consistency : ∀ i j, ∀ p ∈ P.Padm,
    aeval ζ (F i j p T) = aeval ζ (F i j (P.rep (ind P.d p)) T)
  /-- **3.10(a)** Doubling is squaring: `u_{i,j,2k} = u_{i,j,k}²` for `2k ≤ W_ind`. -/
  frobenius : ∀ i j k, 2 * k ≤ P.Wind → u P ζ i j (2 * k) T = u P ζ i j k T ^ 2
  /-- **3.10(b)** Linear combination: `u_{0,j,k+1} = Σ_i y_i u_{i,j,k}` for `k + 1 ≤ W_ind`. -/
  linear : ∀ j k, k + 1 ≤ P.Wind →
    u P ζ 0 j (k + 1) T = ∑ i : Fin P.n, y i * u P ζ i.succ j k T
  /-- **3.10(c)** Matrix inner product is zero: `Σ_{(i,j) ∈ h} u_{i,j,k} = 0` for every
  form `h ∈ Q` and `k ≤ W_ind`. -/
  forms : ∀ h ∈ Q, ∀ k ≤ P.Wind, ∑ ij ∈ h, u P ζ ij.1 ij.2 k T = 0
  /-- **3.11(a)** Symmetry: `T_{i,j,ℓ,s} = T_{j,i,ℓ,s}`. -/
  symmetry : ∀ i j ℓ s, T (i, j, ℓ, s) = T (j, i, ℓ, s)
  /-- **3.11(b)** Normalization: `Σ_ℓ T_{0,0,ℓ,s} = 1` for every `s ∈ K`. -/
  normalization : ∀ s, ∑ ℓ, T (0, 0, ℓ, s) = 1

/-- **Song's original system**: Definitions 3.8, 3.10, 3.11 exactly as Song states them, with
Song's original Definition 3.8(b). It is the same as `IsSolution` except that the
index-fiber consistency 3.8(b) compares every two admissible `p, p'` with
`ind p = ind p'`. -/
structure IsSolutionOriginal (P : Params) (ζ : E) (y : Fin P.n → E) (Q : List (Form P.n))
    (T : Cell P.n P.r K → ZMod 2) : Prop where
  /-- **3.8(a)** Bounded degree: `deg F_{i,j,p} ≤ W_deg` for every admissible `p`. -/
  degree : ∀ i j, ∀ p ∈ P.Padm, ∀ a, P.Wdeg < a → (F i j p T).coeff a = 0
  /-- **3.8(b)** Index-fiber consistency: `F_{i,j,p}(ζ) = F_{i,j,p'}(ζ)` for all admissible
  `p, p'` with `ind p = ind p'`. -/
  consistency : ∀ i j, ∀ p ∈ P.Padm, ∀ p' ∈ P.Padm, ind P.d p = ind P.d p' →
    aeval ζ (F i j p T) = aeval ζ (F i j p' T)
  /-- **3.10(a)** Doubling is squaring: `u_{i,j,2k} = u_{i,j,k}²` for `2k ≤ W_ind`. -/
  frobenius : ∀ i j k, 2 * k ≤ P.Wind → u P ζ i j (2 * k) T = u P ζ i j k T ^ 2
  /-- **3.10(b)** Linear combination: `u_{0,j,k+1} = Σ_i y_i u_{i,j,k}` for `k + 1 ≤ W_ind`. -/
  linear : ∀ j k, k + 1 ≤ P.Wind →
    u P ζ 0 j (k + 1) T = ∑ i : Fin P.n, y i * u P ζ i.succ j k T
  /-- **3.10(c)** Matrix inner product is zero: `Σ_{(i,j) ∈ h} u_{i,j,k} = 0` for every
  form `h ∈ Q` and `k ≤ W_ind`. -/
  forms : ∀ h ∈ Q, ∀ k ≤ P.Wind, ∑ ij ∈ h, u P ζ ij.1 ij.2 k T = 0
  /-- **3.11(a)** Symmetry: `T_{i,j,ℓ,s} = T_{j,i,ℓ,s}`. -/
  symmetry : ∀ i j ℓ s, T (i, j, ℓ, s) = T (j, i, ℓ, s)
  /-- **3.11(b)** Normalization: `Σ_ℓ T_{0,0,ℓ,s} = 1` for every `s ∈ K`. -/
  normalization : ∀ s, ∑ ℓ, T (0, 0, ℓ, s) = 1

end MerkleWE.Lemma316
