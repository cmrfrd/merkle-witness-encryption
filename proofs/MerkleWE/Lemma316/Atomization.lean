import Mathlib

/-!
# Atomization (Song, Lemma 5.1)

In the light case of Song's soundness criterion (Lemma 6.2, behind Lemma 3.16
of the WE paper, App. A), every moment sequence `u_{i,j,·}` satisfies a short
monic linear recurrence (Lemma 5.2) and the doubling-is-squaring condition
`u_{2k} = u_k²` (Definition 3.10-(a)). Lemma 5.1 turns this into a plain power
sum over fewer atoms than the order of the recurrence.

Song's proof works in the algebra `B = E[T]/(χ)`: the functional
`g(T^k mod χ) := u_k` satisfies `g(ψ²) = g(ψ)²`, hence vanishes on the
nilradical, hence factors through `B_red ≅ E^t`, where it takes the values
`0, 1` on the primitive idempotents. We follow the same route with
polynomials only, avoiding quotient rings and the Chinese remainder theorem:

1. `momentFunctional u coef`: `g(ψ) := ∑_{i<m} (ψ mod χ)_i · u_i`, where
   `χ = recurrencePoly coef = X^m − ∑_{b<m} coef_b X^b`. It vanishes on multiples
   of `χ` (`momentFunctional_mul`) and `g(X^k) = u_k` on the window `k < N + m`
   where the recurrence is known (`momentFunctional_X_pow`).
2. `momentFunctional_sq`: `g(ψ²) = g(ψ)²`. As in Song's proof, this uses
   the Frobenius hypothesis only on the reduced representative `ψ mod χ`, of
   degree `< m`, so only `u_{2k} = u_k²` for `k < m` is needed.
3. `exists_eval_sum_of_sq` (the core, valid in any characteristic): a linear
   functional on `L[X]` that vanishes on multiples of `χ ≠ 0` and commutes with
   squaring is a sum of evaluations at a set of at most `deg χ` roots of `χ`.
   Iterated squaring kills the radical `χ_red = ∏_{ξ root}(X − ξ)` (since
   `χ ∣ χ_red^{2^{deg χ}}`); Lagrange interpolation on the roots writes
   `g(ψ) = ∑_ν ψ(ν) c_ν` with `c_ν = g(L_ν)`; and `L_ν² ≡ L_ν` forces
   `c_ν ∈ {0, 1}`.

* `atomization`: **Song, Lemma 5.1**, in the windowed form used by Lemma 5.3:
  the recurrence is only known for `a < N`, the Frobenius identity only for
  `k < m`, and the conclusion holds on the window `k < N + m`.
* `atomization_of_forall`: Lemma 5.1 as Song states it (the recurrence at every
  shift, the conclusion for every `k`, atoms among the roots of `χ`).
-/

namespace MerkleWE.Lemma316

open Polynomial Finset

section Functional

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- **Core of Song's Lemma 5.1** (the nilradical and idempotent steps).
Let `g : L[X] → L` be linear, vanish on the multiples of `χ ≠ 0`, and satisfy
`g(ψ²) = g(ψ)²`. Then `g` is the sum of the evaluations at a set `Ξ` of at
most `deg χ` distinct roots of `χ`. -/
theorem exists_eval_sum_of_sq (g : L[X] →ₗ[L] L) (χ : L[X]) (hχ0 : χ ≠ 0)
    (hχ : ∀ φ, g (χ * φ) = 0) (hsq : ∀ ψ, g (ψ ^ 2) = g ψ ^ 2) :
    ∃ Ξ : Finset L, Ξ.card ≤ χ.natDegree ∧ (∀ ξ ∈ Ξ, χ.IsRoot ξ) ∧
      ∀ ψ, g ψ = ∑ ξ ∈ Ξ, ψ.eval ξ := by
  classical
  -- Iterated squaring.
  have hpow : ∀ a ψ, g (ψ ^ 2 ^ a) = g ψ ^ 2 ^ a := by
    intro a
    induction a with
    | zero => intro ψ; simp
    | succ a ih => intro ψ; rw [pow_succ, pow_mul, hsq, ih, ← pow_mul]
  -- The distinct roots of `χ` and the radical `χ_red = ∏ (X − ν)`.
  set R : Finset L := χ.roots.toFinset with hR
  set χr : L[X] := Lagrange.nodal R id with hχr_def
  have hχr_monic : χr.Monic := Lagrange.nodal_monic
  -- `χ ∣ χ_red ^ 2^m`: every root of `χ` has multiplicity at most `m < 2^m`.
  have hχr : χ ∣ χr ^ 2 ^ χ.natDegree := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hχ0 (pow_ne_zero _ hχr_monic.ne_zero), roots_pow,
      hχr_def, Lagrange.nodal_eq]
    simp only [id]
    rw [roots_prod_X_sub_C, Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, hR, Multiset.toFinset_val, Multiset.count_dedup]
    split_ifs with ha
    · calc χ.roots.count a ≤ Multiset.card χ.roots := Multiset.count_le_card _ _
        _ ≤ χ.natDegree := card_roots' χ
        _ ≤ 2 ^ χ.natDegree := Nat.lt_two_pow_self.le
        _ = 2 ^ χ.natDegree * 1 := (mul_one _).symm
    · rw [Multiset.count_eq_zero.mpr ha]
      exact Nat.zero_le _
  -- `g` vanishes on the multiples of the radical (the nilradical step).
  have hχr0 : ∀ φ, g (χr * φ) = 0 := by
    intro φ
    obtain ⟨ψ, hψ⟩ := hχr
    have h0 : g ((χr * φ) ^ 2 ^ χ.natDegree) = 0 := by
      rw [mul_pow, hψ, mul_assoc]
      exact hχ _
    rw [hpow] at h0
    exact pow_eq_zero_iff (pow_ne_zero _ two_ne_zero) |>.mp h0
  -- Lagrange interpolation on the roots: `g ψ = ∑ ν, ψ(ν) · c ν`.
  set c : L → L := fun ν => g (Lagrange.basis R id ν) with hc
  have hinj : Set.InjOn (id : L → L) R := Set.injOn_id _
  have hsum : ∀ ψ, g ψ = ∑ ν ∈ R, ψ.eval ν * c ν := by
    intro ψ
    have h1 : ψ %ₘ χr + χr * (ψ /ₘ χr) = ψ := modByMonic_add_div ψ χr
    have hdeg : (ψ %ₘ χr).degree < R.card := by
      rw [← Lagrange.degree_nodal (s := R) (v := id)]
      exact degree_modByMonic_lt _ hχr_monic
    have h3 : g ψ = g (ψ %ₘ χr) := by
      conv_lhs => rw [← h1]
      rw [map_add, hχr0, add_zero]
    rw [h3, Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [C_mul', map_smul, smul_eq_mul]
    congr 1
    -- `ψ mod χ_red` agrees with `ψ` on the roots.
    conv_rhs => rw [← h1]
    have hν0 : eval ν χr = 0 := Lagrange.eval_nodal_at_node (v := id) hν
    simp [eval_add, eval_mul, hν0]
  -- The weights `c ν` are idempotent, hence `0` or `1`.
  have hidem : ∀ ν ∈ R, c ν = 0 ∨ c ν = 1 := by
    intro ν hν
    have hsq' : c ν ^ 2 = c ν := by
      rw [hc]
      dsimp only
      rw [← hsq, hsum, Finset.sum_eq_single ν]
      · rw [eval_pow]
        have := Lagrange.eval_basis_self hinj hν
        simp only [id] at this
        rw [this, one_pow, one_mul]
      · intro μ hμ hne
        rw [eval_pow]
        have := Lagrange.eval_basis_of_ne (v := id) hne.symm hμ
        simp only [id] at this
        rw [this]
        simp
      · intro h
        exact absurd hν h
    have hmul : c ν * (c ν - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hsq', sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨R.filter fun ν => c ν = 1, ?_, ?_, ?_⟩
  · calc (R.filter fun ν => c ν = 1).card ≤ R.card := Finset.card_filter_le _ _
      _ ≤ Multiset.card χ.roots := Multiset.toFinset_card_le _
      _ ≤ χ.natDegree := card_roots' χ
  · intro ξ hξ
    rw [Finset.mem_filter, hR, Multiset.mem_toFinset, mem_roots hχ0] at hξ
    exact hξ.1
  · intro ψ
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rcases hidem ν hν with h | h <;> simp [h]

end Functional

section Sequence

variable {L : Type*} [Field L]

/-- The characteristic polynomial `χ = X^m − ∑_{b<m} coef_b X^b` of the monic
linear recurrence `u_{a+m} = ∑_{b<m} coef_b u_{a+b}` (Song, Lemma 5.1). -/
noncomputable def recurrencePoly {m : ℕ} (coef : Fin m → L) : L[X] :=
  X ^ m - ∑ b : Fin m, C (coef b) * X ^ (b : ℕ)

/-- `χ` is monic. -/
theorem recurrencePoly_monic {m : ℕ} (coef : Fin m → L) : (recurrencePoly coef).Monic :=
  monic_X_pow_sub (degree_sum_fin_lt coef)

/-- `χ` has degree `m`. -/
theorem degree_recurrencePoly {m : ℕ} (coef : Fin m → L) :
    (recurrencePoly coef).degree = m := by
  rw [recurrencePoly, degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt coef

/-- `χ` has degree `m`. -/
theorem natDegree_recurrencePoly {m : ℕ} (coef : Fin m → L) :
    (recurrencePoly coef).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePoly coef)

/-- The functional `g` of Song's proof of Lemma 5.1,
`g(ψ) := ∑_{i<m} (ψ mod χ)_i · u_i`, so that `g(T^k mod χ) = u_k`. -/
noncomputable def momentFunctional (u : ℕ → L) {m : ℕ} (coef : Fin m → L) : L[X] →ₗ[L] L :=
  (∑ i ∈ range m, (lcoeff L i).smulRight (u i)) ∘ₗ modByMonicHom (recurrencePoly coef)

variable (u : ℕ → L) {m : ℕ} (coef : Fin m → L)

/-- Unfolding `g`. -/
theorem momentFunctional_apply (ψ : L[X]) :
    momentFunctional u coef ψ = ∑ i ∈ range m, (ψ %ₘ recurrencePoly coef).coeff i * u i := by
  simp [momentFunctional]

/-- `g` vanishes on the multiples of `χ`. -/
theorem momentFunctional_mul (φ : L[X]) :
    momentFunctional u coef (recurrencePoly coef * φ) = 0 := by
  rw [momentFunctional_apply,
    (modByMonic_eq_zero_iff_dvd (recurrencePoly_monic coef)).mpr (dvd_mul_right _ _)]
  simp

/-- `g(X^k) = u_k` for `k < m`, where `X^k` is already reduced modulo `χ`. -/
theorem momentFunctional_X_pow_of_lt {k : ℕ} (hk : k < m) :
    momentFunctional u coef (X ^ k) = u k := by
  rw [momentFunctional_apply, (modByMonic_eq_self_iff (recurrencePoly_monic coef)).mpr]
  · simp [coeff_X_pow, hk]
  · rw [degree_X_pow, degree_recurrencePoly]
    exact_mod_cast hk

/-- `g(X^k) = u_k` on the window `k < N + m` where the recurrence is known. -/
theorem momentFunctional_X_pow {N : ℕ}
    (hrec : ∀ a < N, u (a + m) = ∑ b : Fin m, coef b * u (a + b)) :
    ∀ k < N + m, momentFunctional u coef (X ^ k) = u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkm : k < m
    · exact momentFunctional_X_pow_of_lt u coef hkm
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + m := ⟨k - m, by omega⟩
      have ha : a < N := by omega
      -- `X^{a+m} = X^a χ + ∑_b coef_b X^{a+b}`.
      have hX : (X : L[X]) ^ (a + m) =
          recurrencePoly coef * X ^ a + ∑ b : Fin m, C (coef b) * X ^ (a + (b : ℕ)) := by
        have hs : ∑ b : Fin m, C (coef b) * X ^ (a + (b : ℕ)) =
            X ^ a * ∑ b : Fin m, C (coef b) * X ^ (b : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hs, recurrencePoly, pow_add]
        ring
      rw [hX, map_add, momentFunctional_mul, zero_add, map_sum, hrec a ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [C_mul', map_smul, smul_eq_mul, ih (a + b) (by omega) (by omega)]

/-- **Song, Lemma 5.1, first step**: `g(ψ²) = g(ψ)²` for every `ψ`. The
Frobenius identity `u_{2k} = u_k²` is used only for `k < m`, after reducing
`ψ` modulo `χ`; the moments `u_{2k}` with `2k ≤ 2m − 2 < N + m` lie in the
window. -/
theorem momentFunctional_sq [CharP L 2] {N : ℕ} (hmN : m ≤ N)
    (hrec : ∀ a < N, u (a + m) = ∑ b : Fin m, coef b * u (a + b))
    (hfrob : ∀ k < m, u (2 * k) = u k ^ 2) (ψ : L[X]) :
    momentFunctional u coef (ψ ^ 2) = momentFunctional u coef ψ ^ 2 := by
  set g := momentFunctional u coef with hg
  set χ := recurrencePoly coef with hχ
  set r := ψ %ₘ χ with hr
  have hψ : ψ = r + χ * (ψ /ₘ χ) := (modByMonic_add_div ψ χ).symm
  have hX := momentFunctional_X_pow u coef hrec
  -- Reduce modulo `χ`.
  have hg1 : g ψ = g r := by
    conv_lhs => rw [hψ]
    rw [map_add, hg, momentFunctional_mul, add_zero]
  have hg2 : g (ψ ^ 2) = g (r ^ 2) := by
    rw [hψ, CharTwo.add_sq, map_add,
      show (χ * (ψ /ₘ χ)) ^ 2 = χ * (χ * (ψ /ₘ χ) ^ 2) by ring, hg, momentFunctional_mul,
      add_zero]
  -- The reduced representative has degree `< m`.
  have hsupp : ∀ i ∈ r.support, i < m := by
    intro i hi
    have h1 := le_degree_of_mem_supp i hi
    have h2 : r.degree < m := by
      rw [← degree_recurrencePoly coef]
      exact degree_modByMonic_lt _ (recurrencePoly_monic coef)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hgr : g r = ∑ i ∈ r.support, r.coeff i * u i := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow r]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [C_mul', map_smul, smul_eq_mul, hX i (by have := hsupp i hi; omega)]
  have hr2 : r ^ 2 = ∑ i ∈ r.support, C (r.coeff i ^ 2) * X ^ (2 * i) := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow r]
    rw [CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm i 2]
  rw [hg2, hg1, hr2, hgr, map_sum, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him := hsupp i hi
  rw [C_mul', map_smul, smul_eq_mul, hX (2 * i) (by omega), hfrob i him, mul_pow]

end Sequence

variable {L : Type*} [Field L] [IsAlgClosed L] [CharP L 2]

/-- **Song, Lemma 5.1 (Atomization)**, windowed form (as used by Lemma 5.3).
Let `L` be algebraically closed of characteristic two, and let `u` satisfy the
monic linear recurrence `u_{a+m} = ∑_{b<m} coef_b u_{a+b}` for every `a < N`,
with `m ≤ N`, and the doubling-is-squaring identity `u_{2k} = u_k²` for every
`k < m`. Then there is a set `Ξ` of at most `m` atoms with `u_k = ∑_{ξ ∈ Ξ} ξ^k`
for every `k < N + m`. -/
theorem atomization (u : ℕ → L) {m N : ℕ} (coef : Fin m → L) (hmN : m ≤ N)
    (hrec : ∀ a < N, u (a + m) = ∑ b : Fin m, coef b * u (a + b))
    (hfrob : ∀ k < m, u (2 * k) = u k ^ 2) :
    ∃ Ξ : Finset L, Ξ.card ≤ m ∧ ∀ k < N + m, u k = ∑ ξ ∈ Ξ, ξ ^ k := by
  obtain ⟨Ξ, hcard, -, hΞ⟩ := exists_eval_sum_of_sq (momentFunctional u coef)
    (recurrencePoly coef) (recurrencePoly_monic coef).ne_zero (momentFunctional_mul u coef)
    (momentFunctional_sq u coef hmN hrec hfrob)
  refine ⟨Ξ, natDegree_recurrencePoly coef ▸ hcard, fun k hk => ?_⟩
  rw [← momentFunctional_X_pow u coef hrec k hk, hΞ]
  simp

/-- **Song, Lemma 5.1 (Atomization)**, as stated by Song: if `u` satisfies the
monic linear recurrence with characteristic polynomial
`χ = X^m − ∑_{b<m} coef_b X^b` at every shift and `u_{2k} = u_k²` for every
`k < m`, then `u_k = ∑_{ξ ∈ Ξ} ξ^k` for every `k`, for a set `Ξ` of at most `m`
distinct roots of `χ`. -/
theorem atomization_of_forall (u : ℕ → L) {m : ℕ} (coef : Fin m → L)
    (hrec : ∀ a, u (a + m) = ∑ b : Fin m, coef b * u (a + b))
    (hfrob : ∀ k < m, u (2 * k) = u k ^ 2) :
    ∃ Ξ : Finset L, Ξ.card ≤ m ∧ (∀ ξ ∈ Ξ, (recurrencePoly coef).IsRoot ξ) ∧
      ∀ k, u k = ∑ ξ ∈ Ξ, ξ ^ k := by
  obtain ⟨Ξ, hcard, hroot, hΞ⟩ := exists_eval_sum_of_sq (momentFunctional u coef)
    (recurrencePoly coef) (recurrencePoly_monic coef).ne_zero (momentFunctional_mul u coef)
    (momentFunctional_sq u coef le_rfl (fun a _ => hrec a) hfrob)
  refine ⟨Ξ, natDegree_recurrencePoly coef ▸ hcard, hroot, fun k => ?_⟩
  rw [← momentFunctional_X_pow u coef (N := k + 1) (fun a _ => hrec a) k (by omega), hΞ]
  simp

end MerkleWE.Lemma316
