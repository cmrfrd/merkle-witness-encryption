import MerkleWE.Lemma316.System
import MerkleWE.Lemma316.Lift
import MerkleWE.Lemma316.Charging
import MerkleWE.Lemma316.Minors
import MerkleWE.Lemma316.Atomization

/-!
# The rank dichotomy: heavy tables or atomic moments (Song, §4 and §5)

The first half of the soundness proof of the gap reduction (Song, ePrint 2026/1655), which
the WE paper (Guan–Yogev, ePrint 2026/3124) uses as **Lemma 3.16** (App. A). We work one Hankel
block `(i, j)` of Song's polynomial block matrix `U(X)` at a time:
`U(X)_{(i,a),(j,b)} = F_{i,j,lift(a)+lift(b)}(X)` with `a < W_iso`, `b < κ`. Either one
`κ × κ` row selection of the block has a nonzero determinant, and then the table is heavy
(`wt(T) ≥ R₀`), or all of them vanish, and then the moments `u_{i,j,·}` are a power sum
over fewer than `κ` atoms on the window `[0, W_iso)`.

* `hankel`: the `κ × κ` row selection `rsel` of the `(i, j)` block of `U(X)`.
* `rank_hankel_eval_le`: **Song's Lemma 4.1** for one block: at a sample point `s`,
  `U(s) = W · diag(T_{i,j,·,s}) · W'`, so `rank ≤ #{ℓ | T_{i,j,ℓ,s} ≠ 0}`.
* `R0_le_weight`: **Song's Lemma 4.3** applied (with the generic `rank_charging` of
  `Charging.lean`): a nonzero block minor forces `wt(T) ≥ R₀ = κ(q − W_deg)`.
* `exists_recurrence_of_det_eq_zero`, `exists_recurrence`: **Song's Lemma 5.2**: when every
  block minor vanishes, the Hankel matrix `(u_{i,j,a+b})` of moments has dependent columns
  (via the consistency family 3.8(b)), hence a monic recurrence of order `m < κ` holding at
  every row `a < W_iso`.
* `exists_atoms_of_recurrence`, `exists_atoms`: **Song's Lemma 5.3**: with the Frobenius
  family 3.10(a), Lemma 5.1 (`atomization`) gives at most `κ − 1` atoms in the algebraic
  closure of `E` with `u_{i,j,k} = Σ_ξ ξ^k` for `k < W_iso`.
* `R0_le_weight_or_exists_atoms`: the per-entry dichotomy, from the degree, consistency and
  Frobenius families of entry `(i, j)` only; `exists_atoms_all` chooses the atom sets for all
  entries at once.

Song phrases the dichotomy through the `K(X)`-rank of the whole matrix `U(X)`; working with
one block and its row selections only gives the same two conclusions (a nonzero block minor
is a nonzero minor of `U(X)`, and the weight of one block is at most `wt(T)`), and avoids the
Kronecker decomposition. The windows are those of Song's proof of Lemma 5.3: the recurrence
order is `m ≤ κ − 1 ≤ W_iso`; the Hankel matrix uses moments `u_{a+b}` with
`a + b ≤ W_iso + κ − 2 = (n+3)(κ − 1) ≤ W_ind` (`Params.add_le_Wind`), each obtained from the
consistency family at the admissible multi-index `lift(a) + lift(b)` (`liftW_add_mem`); and
Frobenius is used at `2k ≤ 2κ − 4 ≤ W_ind`.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial Matrix

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]

/-! ## One Hankel block of `U(X)` (Song §4) -/

/-- **Song §4**, the block matrix `U(X)` restricted to the entry `(i, j)` and to the rows
`rsel : Fin κ → Fin W_iso`: the `κ × κ` polynomial matrix
`(F_{i,j,lift(rsel a)+lift(b)}(X))_{a,b < κ}`, a square submatrix of `U(X)`. -/
noncomputable def hankel (P : Params) (i j : Fin (P.n + 1)) (rsel : Fin P.kappa → Fin P.Wiso)
    (T : Cell P.n P.r K → ZMod 2) : Matrix (Fin P.kappa) (Fin P.kappa) K[X] :=
  Matrix.of fun a b => F i j (P.liftW (rsel a) + P.liftW b) T

/-- Unfolding an entry of `hankel`. -/
theorem hankel_apply (P : Params) (i j : Fin (P.n + 1)) (rsel : Fin P.kappa → Fin P.Wiso)
    (T : Cell P.n P.r K → ZMod 2) (a b : Fin P.kappa) :
    hankel P i j rsel T a b = F i j (P.liftW (rsel a) + P.liftW b) T := rfl

/-- **Song's Lemma 4.1 (specialization)**, for one block. At a sample point `s ∈ K`,
`U(s) = W · diag(T_{i,j,ℓ,s})_ℓ · W'` with `W_{a,ℓ} = ∏_h ℓ_h^{lift(rsel a)_h}` and
`W'_{ℓ,b} = ∏_h ℓ_h^{lift(b)_h}`, so the rank of the specialized block is at most the number
of labels `ℓ` with `T_{i,j,ℓ,s} = 1`. -/
theorem rank_hankel_eval_le (P : Params) (i j : Fin (P.n + 1))
    (rsel : Fin P.kappa → Fin P.Wiso) (T : Cell P.n P.r K → ZMod 2) (s : K) :
    ((hankel P i j rsel T).map (eval s)).rank ≤ #{ℓ | T (i, j, ℓ, s) ≠ 0} := by
  classical
  let W : Matrix (Fin P.kappa) (Fin P.r → K) K :=
    Matrix.of fun a ℓ => ∏ h, ℓ h ^ P.liftW (rsel a) h
  let W' : Matrix (Fin P.r → K) (Fin P.kappa) K :=
    Matrix.of fun ℓ b => ∏ h, ℓ h ^ P.liftW b h
  let t : (Fin P.r → K) → K := fun ℓ => bit K (T (i, j, ℓ, s))
  have hfac : (hankel P i j rsel T).map (eval s) = W * diagonal t * W' := by
    ext a b
    rw [mul_apply]
    simp only [mul_diagonal, map_apply, hankel_apply, eval_F, fval_apply, Pi.add_apply, pow_add,
      prod_mul_distrib, W, W', t, of_apply]
    exact sum_congr rfl fun ℓ _ => by ring
  calc ((hankel P i j rsel T).map (eval s)).rank
      = (W * diagonal t * W').rank := by rw [hfac]
    _ ≤ (W * diagonal t).rank := rank_mul_le_left _ _
    _ ≤ (diagonal t).rank := rank_mul_le_right _ _
    _ = #{ℓ | T (i, j, ℓ, s) ≠ 0} := by
      rw [rank_diagonal, Fintype.card_subtype]
      simp [t]

omit [Field K] [DecidableEq K] [CharP K 2] in
/-- The weight of the `(i, j)` block, summed over the sample points, is at most the total
weight: `Σ_s #{ℓ | T_{i,j,ℓ,s} = 1} ≤ wt(T)`. -/
theorem sum_block_weight_le {n r : ℕ} (T : Cell n r K → ZMod 2) (i j : Fin (n + 1)) :
    ∑ s : K, #{ℓ | T (i, j, ℓ, s) ≠ 0} ≤ weight T := by
  classical
  let emb : (Fin r → K) × K ↪ Cell n r K :=
    ⟨fun x => (i, j, x.1, x.2), fun x y h => by
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2⟩
  calc ∑ s : K, #{ℓ | T (i, j, ℓ, s) ≠ 0}
      = ∑ x : (Fin r → K) × K, if T (i, j, x.1, x.2) ≠ 0 then 1 else 0 := by
        rw [Fintype.sum_prod_type_right]
        simp only [card_filter]
    _ = ∑ c ∈ univ.map emb, if T c ≠ 0 then 1 else 0 := by
        rw [sum_map]
        rfl
    _ ≤ ∑ c, if T c ≠ 0 then 1 else 0 := sum_le_sum_of_subset (subset_univ _)
    _ = weight T := by rw [weight, card_filter]

/-- **Song's Lemma 4.3 (rank charging)**, applied to one block. If the entry `(i, j)`
satisfies the degree family 3.8(a) and some `κ × κ` row selection of its block has a nonzero
determinant, then `wt(T) ≥ R₀ = κ(q − W_deg)`. -/
theorem R0_le_weight (P : Params) (hd : 1 ≤ P.d) {i j : Fin (P.n + 1)}
    {rsel : Fin P.kappa → Fin P.Wiso} {T : Cell P.n P.r K → ZMod 2}
    (hdeg : ∀ p ∈ P.Padm, ∀ a, P.Wdeg < a → (F i j p T).coeff a = 0)
    (hdet : (hankel P i j rsel T).det ≠ 0) : P.R0 (Fintype.card K) ≤ weight T := by
  have hdeg' : ∀ a b, (hankel P i j rsel T a b).natDegree ≤ P.Wdeg := fun a b =>
    natDegree_le_iff_coeff_eq_zero.mpr
      (hdeg _ (P.liftW_add_mem hd (rsel a).isLt b.isLt).1)
  calc P.R0 (Fintype.card K)
      ≤ ∑ s : K, #{ℓ | T (i, j, ℓ, s) ≠ 0} :=
        rank_charging _ hdet hdeg' _ (rank_hankel_eval_le P i j rsel T)
    _ ≤ weight T := sum_block_weight_le T i j

/-! ## The light branch (Song §5) -/

/-- **Song, proof of Lemma 5.3** (the moment window). The Hankel matrix
`(u_{i,j,a+b})_{a < W_iso, b < κ}` only involves moments with
`a + b ≤ W_iso + κ − 2 = (n+3)(κ − 1) ≤ W_ind`, i.e. exposed moments (Definition 3.9). -/
theorem Params.add_le_Wind (P : Params) {a b : ℕ} (ha : a < P.Wiso) (hb : b < P.kappa) :
    a + b ≤ P.Wind := by
  have h1 := P.kappa_sub_one_le
  have h2 : P.Wind = P.Wsyn * (P.kappa - 1) + P.Wsyn * (P.kappa - 1) := by
    rw [Params.Wind]; ring
  rw [Params.Wiso] at ha
  omega

/-- The entries of the moment Hankel matrix are genuine moments (Definition 3.9): for
`a < W_iso` and `b < κ` the representative `p^{(a+b)}` is admissible and has index `a + b`. -/
theorem Params.rep_add_spec (P : Params) (hd : 1 ≤ P.d) {a b : ℕ} (ha : a < P.Wiso)
    (hb : b < P.kappa) : P.rep (a + b) ∈ P.Padm ∧ ind P.d (P.rep (a + b)) = a + b :=
  ⟨P.rep_mem_Padm hd (P.add_le_Wind ha hb), P.ind_rep hd (P.add_le_Wind ha hb)⟩

/-- The Hankel matrix of moments `(u_{i,j,a+b})_{a < W_iso, b < κ}` (Song's `U(ζ)` block). -/
noncomputable def momentHankel (P : Params) (ζ : E) (i j : Fin (P.n + 1))
    (T : Cell P.n P.r K → ZMod 2) : Matrix (Fin P.Wiso) (Fin P.kappa) E :=
  Matrix.of fun a b => u P ζ i j (a + b) T

/-- **Song §4.** Under the consistency family 3.8(b) of entry `(i, j)`, evaluating a block of
`U(X)` at `ζ` gives the corresponding rows of the moment Hankel matrix:
`F_{i,j,lift(a)+lift(b)}(ζ) = u_{i,j,a+b}`. -/
theorem hankel_map_aeval (P : Params) (hd : 1 ≤ P.d) {ζ : E} {i j : Fin (P.n + 1)}
    {T : Cell P.n P.r K → ZMod 2}
    (hcons : ∀ p ∈ P.Padm, aeval ζ (F i j p T) = aeval ζ (F i j (P.rep (ind P.d p)) T))
    (rsel : Fin P.kappa → Fin P.Wiso) :
    (hankel P i j rsel T).map (aeval ζ) = (momentHankel P ζ i j T).submatrix rsel id := by
  ext a b
  obtain ⟨hmem, hind⟩ := P.liftW_add_mem hd (rsel a).isLt b.isLt
  simp only [map_apply, hankel_apply, submatrix_apply, id, momentHankel, of_apply, u_apply,
    hcons _ hmem, hind]

/-- **Song's Lemma 5.2 (short recurrence)**, for one entry. Under the consistency family
3.8(b) of entry `(i, j)`, if every `κ × κ` row selection of its block of `U(X)` has zero
determinant, the moments `u_{i,j,·}` satisfy a monic linear recurrence of order `m < κ` at
every row `a < W_iso`. -/
theorem exists_recurrence_of_det_eq_zero (P : Params) (hd : 1 ≤ P.d) {ζ : E}
    {i j : Fin (P.n + 1)} {T : Cell P.n P.r K → ZMod 2}
    (hcons : ∀ p ∈ P.Padm, aeval ζ (F i j p T) = aeval ζ (F i j (P.rep (ind P.d p)) T))
    (hdet : ∀ rsel, (hankel P i j rsel T).det = 0) :
    ∃ m < P.kappa, ∃ coef : Fin m → E,
      ∀ a < P.Wiso, u P ζ i j (a + m) T = ∑ b : Fin m, coef b * u P ζ i j (a + b) T := by
  have hdep : ¬ LinearIndependent E (momentHankel P ζ i j T).col := by
    intro hli
    obtain ⟨rsel, hne⟩ := exists_det_submatrix_ne_zero _ hli
    apply hne
    rw [← hankel_map_aeval P hd hcons rsel, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
      hdet rsel, map_zero]
  obtain ⟨m, hm, coef, hrec⟩ := exists_col_recurrence _ hdep
  exact ⟨m, hm, coef, fun a ha => hrec ⟨a, ha⟩⟩

/-- **Song's Lemma 5.2 + Lemma 4.3 (rank dichotomy)**, for one entry: under the degree and
consistency families 3.8(a), 3.8(b) of entry `(i, j)`, either `wt(T) ≥ R₀`, or the moments
`u_{i,j,·}` satisfy a monic linear recurrence of order `m < κ` at every row `a < W_iso`. -/
theorem R0_le_weight_or_exists_recurrence (P : Params) (hd : 1 ≤ P.d) {ζ : E}
    {i j : Fin (P.n + 1)} {T : Cell P.n P.r K → ZMod 2}
    (hdeg : ∀ p ∈ P.Padm, ∀ a, P.Wdeg < a → (F i j p T).coeff a = 0)
    (hcons : ∀ p ∈ P.Padm, aeval ζ (F i j p T) = aeval ζ (F i j (P.rep (ind P.d p)) T)) :
    P.R0 (Fintype.card K) ≤ weight T ∨ ∃ m < P.kappa, ∃ coef : Fin m → E,
      ∀ a < P.Wiso, u P ζ i j (a + m) T = ∑ b : Fin m, coef b * u P ζ i j (a + b) T := by
  by_cases h : ∃ rsel, (hankel P i j rsel T).det ≠ 0
  · obtain ⟨rsel, hne⟩ := h
    exact Or.inl (R0_le_weight P hd hdeg hne)
  · simp only [not_exists, ne_eq, not_not] at h
    exact Or.inr (exists_recurrence_of_det_eq_zero P hd hcons h)

/-- **Song's Lemma 5.2 (short recurrence).** If `T` solves the system and has weight below
`R₀`, every moment sequence `u_{i,j,·}` satisfies a monic linear recurrence of order `m < κ`
at every row `a < W_iso`. -/
theorem exists_recurrence (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) (i j : Fin (P.n + 1)) :
    ∃ m < P.kappa, ∃ coef : Fin m → E,
      ∀ a < P.Wiso, u P ζ i j (a + m) T = ∑ b : Fin m, coef b * u P ζ i j (a + b) T :=
  (R0_le_weight_or_exists_recurrence P hd (hT.degree i j) (hT.consistency i j)).resolve_left
    (not_le.mpr hw)

/-! ## Atomic moments (Song, Lemma 5.3) -/

variable [CharP E 2]

/-- **Song's Lemma 5.3 (atomic moments)**, from a recurrence. If the moments `u_{i,j,·}`
satisfy a monic linear recurrence of order `m < κ` at every row `a < W_iso`, and the Frobenius
family 3.10(a) holds for entry `(i, j)`, then there is a set `Ξ` of at most `κ − 1` atoms in
the algebraic closure of `E` with `u_{i,j,k} = Σ_{ξ ∈ Ξ} ξ^k` for every `k < W_iso`.
(Lemma 5.1 is applied with `N = W_iso` and `m ≤ κ − 1 ≤ W_iso`; the Frobenius identity is
used at `2k ≤ 2κ − 4 ≤ W_ind`.) -/
theorem exists_atoms_of_recurrence (P : Params) {ζ : E} {i j : Fin (P.n + 1)}
    {T : Cell P.n P.r K → ZMod 2}
    (hfrob : ∀ k, 2 * k ≤ P.Wind → u P ζ i j (2 * k) T = u P ζ i j k T ^ 2)
    (hrec : ∃ m < P.kappa, ∃ coef : Fin m → E,
      ∀ a < P.Wiso, u P ζ i j (a + m) T = ∑ b : Fin m, coef b * u P ζ i j (a + b) T) :
    ∃ Ξ : Finset (AlgebraicClosure E), Ξ.card + 1 ≤ P.kappa ∧
      ∀ k < P.Wiso, algebraMap E (AlgebraicClosure E) (u P ζ i j k T) = ∑ ξ ∈ Ξ, ξ ^ k := by
  obtain ⟨m, hm, coef, hrec⟩ := hrec
  set ι := algebraMap E (AlgebraicClosure E)
  let v : ℕ → AlgebraicClosure E := fun k => ι (u P ζ i j k T)
  have hmN : m ≤ P.Wiso := hm.le.trans P.kappa_le_Wiso
  have hrec' : ∀ a < P.Wiso, v (a + m) = ∑ b : Fin m, ι (coef b) * v (a + b) := by
    intro a ha
    simp only [v, hrec a ha, map_sum, map_mul]
  have hfrob' : ∀ k < m, v (2 * k) = v k ^ 2 := by
    intro k hk
    -- `k < m ≤ κ − 1`, so `2k ≤ 2κ − 4 ≤ W_ind`.
    have h1 : 2 * k ≤ 2 * P.kappa - 4 := by omega
    have h2 : 2 * (P.kappa - 1) ≤ P.Wind := by
      rw [Params.Wind]
      exact Nat.mul_le_mul_right _ (by have := P.one_le_Wsyn; omega)
    simp only [v, hfrob k (by omega), map_pow]
  obtain ⟨Ξ, hcard, hΞ⟩ := atomization v (fun b => ι (coef b)) hmN hrec' hfrob'
  exact ⟨Ξ, by omega, fun k hk => hΞ k (by omega)⟩

/-- **Per-entry rank dichotomy (Song's Lemmas 4.3 and 5.3).** Under the degree, consistency
and Frobenius families 3.8(a), 3.8(b), 3.10(a) of entry `(i, j)`, either `wt(T) ≥ R₀`, or
there is a set `Ξ` of at most `κ − 1` atoms in the algebraic closure of `E` with
`u_{i,j,k} = Σ_{ξ ∈ Ξ} ξ^k` for every `k < W_iso`. -/
theorem R0_le_weight_or_exists_atoms (P : Params) (hd : 1 ≤ P.d) {ζ : E}
    {i j : Fin (P.n + 1)} {T : Cell P.n P.r K → ZMod 2}
    (hdeg : ∀ p ∈ P.Padm, ∀ a, P.Wdeg < a → (F i j p T).coeff a = 0)
    (hcons : ∀ p ∈ P.Padm, aeval ζ (F i j p T) = aeval ζ (F i j (P.rep (ind P.d p)) T))
    (hfrob : ∀ k, 2 * k ≤ P.Wind → u P ζ i j (2 * k) T = u P ζ i j k T ^ 2) :
    P.R0 (Fintype.card K) ≤ weight T ∨ ∃ Ξ : Finset (AlgebraicClosure E), Ξ.card + 1 ≤ P.kappa ∧
      ∀ k < P.Wiso, algebraMap E (AlgebraicClosure E) (u P ζ i j k T) = ∑ ξ ∈ Ξ, ξ ^ k :=
  (R0_le_weight_or_exists_recurrence P hd hdeg hcons).imp_right
    (exists_atoms_of_recurrence P hfrob)

/-- **Song's Lemma 5.3 (atomic moments).** If `T` solves the system and has weight below
`R₀`, then for every entry `(i, j)` there is a set `Ξ` of at most `κ − 1` atoms in the
algebraic closure of `E` with `u_{i,j,k} = Σ_{ξ ∈ Ξ} ξ^k` for every `k < W_iso`. -/
theorem exists_atoms (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) (i j : Fin (P.n + 1)) :
    ∃ Ξ : Finset (AlgebraicClosure E), Ξ.card + 1 ≤ P.kappa ∧
      ∀ k < P.Wiso, algebraMap E (AlgebraicClosure E) (u P ζ i j k T) = ∑ ξ ∈ Ξ, ξ ^ k :=
  (R0_le_weight_or_exists_atoms P hd (hT.degree i j) (hT.consistency i j)
    (fun k hk => hT.frobenius i j k hk)).resolve_left (not_le.mpr hw)

/-- **Song's Lemma 5.3 (atomic moments)**, for all entries at once: if `T` solves the system
and has weight below `R₀`, there are atom sets `Ξ i j` of at most `κ − 1` elements of the
algebraic closure of `E` with `u_{i,j,k} = Σ_{ξ ∈ Ξ i j} ξ^k` for every `k < W_iso`. -/
theorem exists_atoms_all (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) :
    ∃ Ξ : Fin (P.n + 1) → Fin (P.n + 1) → Finset (AlgebraicClosure E), ∀ i j,
      (Ξ i j).card + 1 ≤ P.kappa ∧
        ∀ k < P.Wiso, algebraMap E (AlgebraicClosure E) (u P ζ i j k T) = ∑ ξ ∈ Ξ i j, ξ ^ k := by
  choose Ξ hΞ using exists_atoms P hd hT hw
  exact ⟨Ξ, hΞ⟩

end MerkleWE.Lemma316
