import MerkleWE.Lemma316.LowRank
import MerkleWE.Lemma316.Isolation

/-!
# Soundness criterion (Song, Lemma 6.2)

The soundness half of the gap reduction (Song, ePrint 2026/1655), which the WE paper
(Guan–Yogev, ePrint 2026/3124) uses as **Lemma 3.16** (App. A.1) and, through the atoms of
the `(0, 0)` entry, as the decoder of **App. A.2**.

If a solution `T` of the gap system has weight below `R₀ = κ(q − W_deg)`, Lemma 5.3
(`exists_atoms_all`) writes every moment sequence as a power sum
`u_{i,j,k} = Σ_{ξ ∈ Ξ_{i,j}} ξ^k` (`k < W_iso`) over at most `κ − 1` atoms in the algebraic
closure of `E`. Constraint-local Vandermonde isolation (Lemma 6.1, `isolation_local`) turns
each family of the system into an identity between the atom indicators
`1_ξ(i, j) = [ξ ∈ Ξ_{i,j}] ∈ 𝔽₂`:

* symmetry 3.11(a): `1_ξ(i, j) = 1_ξ(j, i)` (two entries, `2(κ − 1) ≤ W_iso` atoms);
* linear combination 3.10(b): `1_ξ(0, j)·ξ = Σ_i y_i·1_ξ(i, j)` (Song's Eq. (7); `n + 1`
  entries, `(n+1)(κ − 1) ≤ W_iso − 1` atoms, on the window `k < W_iso − 1`, where
  `k + 1 ≤ W_ind`);
* forms 3.10(c): `Σ_{(i,j) ∈ h} 1_ξ(i, j) = 0` (`|h| ≤ n + 2` entries,
  `(n+2)(κ − 1) ≤ W_iso` atoms);
* normalization 3.11(b): `u_{0,0,0} = 1`, so `|Ξ_{0,0}|` is odd, in particular nonzero.

For `ξ ∈ Ξ_{0,0}` the injectivity of `enc` then gives Song's Eq. (8):
`1_ξ = z_ξ z_ξᵀ` with `z_ξ = (1, x_ξ)` and `ξ = enc(x_ξ)`, and the forms give
`h(z_ξ) = 0`.

* `isolation_atomwise`: Lemma 6.1 in the counted form used for each constraint.
* `u_symm`, `u_zero_zero_zero`: symmetry and normalization at the level of moments.
* `indicator_structure`: Song's Eq. (8), the structure of the indicator matrix of an atom.
* `atoms_00`: the atoms of the `(0, 0)` entry lie in `E`, are nonempty and fewer than `κ`,
  represent `u_{0,0,k}` for `k < W_iso`, and each is `enc(x)` of a common zero `x` of the forms.
* `soundness`: **Song's Lemma 6.2** (soundness criterion): a solution of weight below `R₀`
  forces the forms to be satisfiable.

Song assumes `n ≥ 4` so that each encoding form, with at most five monomials, involves at most
`n + 1` entries; we assume instead that every form has at most `n + 2` monomials (`hQ`), which
is what the window `W_iso = (n+2)(κ − 1) + 1` accommodates.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

/-! ## Constraint-local isolation, counted (Lemma 6.1) -/

/-- **Song, Lemma 6.1**, in the counted form used for each constraint of Lemma 6.2: if each of
the entries `t ∈ Fs` has at most `m` atoms and `|Fs|·m ≤ N`, a moment identity
`Σ_{t ∈ Fs} Σ_{ξ ∈ Ξ t} c t ξ · ξ^k = 0` for `k < N` holds atom by atom:
`Σ_{t ∈ Fs} [ξ ∈ Ξ t]·c t ξ = 0` for every `ξ`. -/
theorem isolation_atomwise {L : Type*} [Field L] [DecidableEq L] {ι : Type*} (Fs : Finset ι)
    (Ξ : ι → Finset L) (c : ι → L → L) {m N : ℕ} (hcard : ∀ t ∈ Fs, (Ξ t).card ≤ m)
    (hN : Fs.card * m ≤ N) (h : ∀ k < N, ∑ t ∈ Fs, ∑ ξ ∈ Ξ t, c t ξ * ξ ^ k = 0) (ξ : L) :
    ∑ t ∈ Fs, (if ξ ∈ Ξ t then c t ξ else 0) = 0 := by
  rw [← sum_filter]
  refine isolation_local Fs Ξ c ?_ h ξ
  calc (Fs.biUnion Ξ).card ≤ ∑ t ∈ Fs, (Ξ t).card := card_biUnion_le
    _ ≤ Fs.card • m := sum_le_card_nsmul _ _ _ hcard
    _ = Fs.card * m := smul_eq_mul _ _
    _ ≤ N := hN

/-! ## The indicator matrix of an atom (Song, Eq. (8)) -/

/-- **Song, proof of Lemma 6.2** ("structure of the coefficient matrices", Eq. (8)). Let
`A = 1_ξ ∈ 𝔽₂^{(n+1)×(n+1)}` be the indicator matrix of an atom `ξ` with `A₀₀ = 1`, symmetric,
and satisfying Eq. (7), `A_{0,j}·ξ = enc(A_{·+1,j})` for every column `j` (`enc` injective).
Then `ξ = enc(x)` and `A = z zᵀ` for `x = A_{·+1,0}` and `z = (1, x)`. -/
theorem indicator_structure {n : ℕ} {E L : Type*} [Field E] [CharP E 2] [Field L] [CharP L 2]
    [Algebra E L] {y : Fin n → E} (hy : Function.Injective (enc y))
    (A : Fin (n + 1) → Fin (n + 1) → ZMod 2) (ξ : L) (h00 : A 0 0 = 1)
    (hsym : ∀ i j, A i j = A j i)
    (hlin : ∀ j, bit L (A 0 j) * ξ = algebraMap E L (enc y fun i : Fin n => A i.succ j)) :
    algebraMap E L (enc y fun i : Fin n => A i.succ 0) = ξ ∧
      ∀ i j, A i j = (Fin.cons 1 (fun i => A i.succ 0) : Fin (n + 1) → ZMod 2) i *
        (Fin.cons 1 (fun i => A i.succ 0) : Fin (n + 1) → ZMod 2) j := by
  set x : Fin n → ZMod 2 := fun i => A i.succ 0 with hx
  have hι : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have henc : Function.Injective fun x => algebraMap E L (enc y x) := hι.comp hy
  have hξ : algebraMap E L (enc y x) = ξ := by
    have := hlin 0
    rw [h00, map_one, one_mul] at this
    exact this.symm
  have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  -- Every column `j` is `A_{0,j}·x`.
  have hcol : ∀ i j, A i.succ j = A 0 j * x i := by
    intro i j
    rcases hbit (A 0 j) with h0 | h1
    · have h := hlin j
      rw [h0, map_zero, zero_mul] at h
      have hz : (fun i : Fin n => A i.succ j) = 0 := by
        apply henc
        simp only
        rw [← h]
        simp [enc]
      rw [h0, zero_mul]
      exact congrFun hz i
    · have h := hlin j
      rw [h1, map_one, one_mul, ← hξ] at h
      have := henc h
      rw [h1, one_mul]
      exact (congrFun this i).symm
  set z : Fin (n + 1) → ZMod 2 := Fin.cons 1 x with hz
  -- The first row is `z`.
  have hrow : ∀ j, A 0 j = z j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hz, h00]
    · simp [hz, hx, hsym 0 j.succ]
  refine ⟨hξ, fun i j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [hrow j, hz]
  · rw [hcol i j, hrow j, mul_comm]
    simp [hz]

/-! ## Symmetry and normalization of the moments -/

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]

/-- **Song, proof of Lemma 6.2** (symmetry). Under the symmetry family 3.11(a),
`F_{i,j,p} = F_{j,i,p}` by uniqueness of interpolation, hence `u_{i,j,k} = u_{j,i,k}`. -/
theorem u_symm (P : Params) (ζ : E) {T : Cell P.n P.r K → ZMod 2}
    (hsym : ∀ i j ℓ s, T (i, j, ℓ, s) = T (j, i, ℓ, s)) (i j : Fin (P.n + 1)) (k : ℕ) :
    u P ζ i j k T = u P ζ j i k T := by
  have hf : (fun s => fval i j (P.rep k) s T) = fun s => fval j i (P.rep k) s T := by
    funext s
    simp only [fval_apply, hsym i j]
  rw [u_apply, u_apply, F_apply, F_apply, hf]

/-- **Song, proof of Lemma 6.2** (nonemptiness). Under the normalization family 3.11(b),
`f_{0,0,0} ≡ 1`, so `F_{0,0,0} = 1` and `u_{0,0,0} = 1`. -/
theorem u_zero_zero_zero (P : Params) (ζ : E) {T : Cell P.n P.r K → ZMod 2}
    (hnorm : ∀ s, ∑ ℓ, T (0, 0, ℓ, s) = 1) : u P ζ 0 0 0 T = 1 := by
  have hf : (fun s => fval (0 : Fin (P.n + 1)) 0 (P.rep 0) s T) = 1 := by
    funext s
    simp only [fval_apply, Params.rep_zero, Pi.zero_apply, pow_zero, prod_const_one, mul_one,
      Pi.one_apply]
    rw [← map_sum, hnorm s, map_one]
  rw [u_apply, F_apply, hf, Lagrange.interpolate_one (Set.injOn_id _) univ_nonempty, map_one]

/-! ## Soundness (Song, Lemma 6.2) -/

variable [CharP E 2]

/-- **Song, Lemma 6.2**, the atoms of the `(0, 0)` entry (the WE paper's App. A.2 uses
exactly this). If `T` solves the system (with `enc` injective and every form of at most
`n + 2` monomials) and has weight below `R₀`, there is a nonempty set `Ξ ⊆ E` of fewer than
`κ` atoms with `u_{0,0,k} = Σ_{ξ ∈ Ξ} ξ^k` for every `k < W_iso`, and every `ξ ∈ Ξ` is
`enc(x)` for a common zero `z = (1, x)` of the forms. -/
theorem atoms_00 (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E} {Q : List (Form P.n)}
    {T : Cell P.n P.r K → ZMod 2} (hy : Function.Injective (enc y))
    (hQ : ∀ h ∈ Q, h.card ≤ P.n + 2) (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) :
    ∃ Ξ : Finset E, Ξ.Nonempty ∧ Ξ.card + 1 ≤ P.kappa ∧
      (∀ k < P.Wiso, u P ζ 0 0 k T = ∑ ξ ∈ Ξ, ξ ^ k) ∧
      ∀ ξ ∈ Ξ, ∃ x, enc y x = ξ ∧ ∀ h ∈ Q, h.eval (Fin.cons 1 x) = 0 := by
  classical
  set ι := algebraMap E (AlgebraicClosure E) with hιdef
  have hι : Function.Injective ι := ι.injective
  obtain ⟨Ξ, hΞ⟩ := exists_atoms_all P hd hT hw
  have hcard : ∀ i j, (Ξ i j).card ≤ P.kappa - 1 := fun i j => by
    have := (hΞ i j).1
    omega
  have hu : ∀ i j, ∀ k < P.Wiso, ι (u P ζ i j k T) = ∑ ξ ∈ Ξ i j, ξ ^ k :=
    fun i j => (hΞ i j).2
  -- The budgets: `W_iso = (n+2)(κ−1) + 1` and `W_ind = 2(n+2)(κ−1)`.
  have hWiso : P.Wiso = (P.n + 2) * (P.kappa - 1) + 1 := rfl
  have hWind : P.Wind = (P.n + 2) * (P.kappa - 1) + (P.n + 2) * (P.kappa - 1) := by
    rw [Params.Wind, Params.Wsyn]
    ring
  have hb2 : 2 * (P.kappa - 1) ≤ (P.n + 2) * (P.kappa - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hb1 : (P.n + 1) * (P.kappa - 1) ≤ (P.n + 2) * (P.kappa - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  -- Symmetry (3.11(a)): `ξ ∈ Ξ i j ↔ ξ ∈ Ξ j i`.
  have hsym : ∀ i j ξ, ξ ∈ Ξ i j ↔ ξ ∈ Ξ j i := by
    intro i j ξ
    have key := isolation_atomwise (univ : Finset (Fin 2)) ![Ξ i j, Ξ j i]
      ![fun _ => 1, fun _ => -1] (m := P.kappa - 1) (N := P.Wiso)
      (fun t _ => by fin_cases t <;> simp [hcard]) (by simp; omega)
      (fun k hk => by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
          neg_one_mul, sum_neg_distrib]
        rw [← hu i j k hk, ← hu j i k hk, u_symm P ζ hT.symmetry i j k, add_neg_cancel]) ξ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
    by_cases h1 : ξ ∈ Ξ i j <;> by_cases h2 : ξ ∈ Ξ j i <;> simp_all
  -- Linear combination (3.10(b)), Song's Eq. (7), on the window `k < W_iso − 1`.
  have hlin : ∀ j ξ, (if ξ ∈ Ξ 0 j then ξ else 0) =
      ∑ i : Fin P.n, if ξ ∈ Ξ i.succ j then ι (y i) else 0 := by
    intro j ξ
    have key := isolation_atomwise (univ : Finset (Fin (P.n + 1))) (fun t => Ξ t j)
      (fun t ξ => (Fin.cons ξ (fun i => -ι (y i)) : Fin (P.n + 1) → _) t)
      (m := P.kappa - 1) (N := P.Wiso - 1) (fun t _ => hcard t j) (by simp; omega)
      (fun k hk => by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, neg_mul, sum_neg_distrib, ← pow_succ',
          ← mul_sum]
        rw [← hu 0 j (k + 1) (by omega)]
        simp_rw [← hu _ j k (by omega)]
        rw [hT.linear j k (by omega), map_sum]
        simp only [map_mul, add_neg_cancel]) ξ
    rw [Fin.sum_univ_succ] at key
    simp only [Fin.cons_zero, Fin.cons_succ] at key
    have hneg : (∑ i : Fin P.n, if ξ ∈ Ξ i.succ j then -ι (y i) else 0) =
        -∑ i : Fin P.n, if ξ ∈ Ξ i.succ j then ι (y i) else 0 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rwa [hneg, add_neg_eq_zero] at key
  -- Forms (3.10(c)): `Σ_{(i,j) ∈ h} [ξ ∈ Ξ i j] = 0`.
  have hform : ∀ h ∈ Q, ∀ ξ, ∑ t ∈ h, (if ξ ∈ Ξ t.1 t.2 then (1 : AlgebraicClosure E) else 0) = 0 := by
    intro h hh ξ
    refine isolation_atomwise h (fun t => Ξ t.1 t.2) (fun _ _ => 1) (m := P.kappa - 1)
      (N := P.Wiso) (fun t _ => hcard _ _)
      ((Nat.mul_le_mul_right _ (hQ h hh)).trans (by omega)) (fun k hk => ?_) ξ
    simp only [one_mul]
    rw [sum_congr rfl fun t _ => (hu t.1 t.2 k hk).symm, ← map_sum,
      hT.forms h hh k (by omega), map_zero]
  -- Normalization (3.11(b)): `u_{0,0,0} = 1`, so `Ξ 0 0` is nonempty.
  have hne : (Ξ 0 0).Nonempty := by
    have h1 := hu 0 0 0 (by omega)
    rw [u_zero_zero_zero P ζ hT.normalization, map_one] at h1
    rw [nonempty_iff_ne_empty]
    rintro h0
    rw [h0, sum_empty] at h1
    exact one_ne_zero h1
  -- Every atom of `Ξ 0 0` is `enc(x)` of a common zero `(1, x)` of the forms.
  let xof : AlgebraicClosure E → Fin P.n → ZMod 2 := fun ξ i => if ξ ∈ Ξ i.succ 0 then 1 else 0
  have hatom : ∀ ξ ∈ Ξ 0 0, ι (enc y (xof ξ)) = ξ ∧
      ∀ h ∈ Q, h.eval (Fin.cons 1 (xof ξ)) = 0 := by
    intro ξ hξ
    let A : Fin (P.n + 1) → Fin (P.n + 1) → ZMod 2 := fun i j => if ξ ∈ Ξ i j then 1 else 0
    have hbitA : ∀ i j, bit (AlgebraicClosure E) (A i j) = if ξ ∈ Ξ i j then 1 else 0 :=
      fun i j => by simp only [A]; split_ifs <;> simp
    obtain ⟨henc, hAzz⟩ := indicator_structure hy A ξ (by simp [A, hξ])
      (fun i j => by simp only [A, hsym i j ξ])
      (fun j => by
        rw [hbitA, ite_mul, one_mul, zero_mul, hlin j ξ, enc, map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul, algebraMap_bit, hbitA, ite_mul, one_mul, zero_mul])
    refine ⟨henc, fun h hh => ?_⟩
    have hsum : ∑ t ∈ h, A t.1 t.2 = 0 := by
      rw [← bit_eq_zero (R := AlgebraicClosure E), map_sum]
      simp_rw [hbitA]
      exact hform h hh ξ
    rw [sum_congr rfl fun t _ => hAzz t.1 t.2] at hsum
    exact hsum
  -- Pull `Ξ 0 0` back to `E`.
  have hinj : Set.InjOn (fun ξ => enc y (xof ξ)) (Ξ 0 0 : Set (AlgebraicClosure E)) := by
    intro ξ₁ h₁ ξ₂ h₂ h
    rw [← (hatom ξ₁ h₁).1, ← (hatom ξ₂ h₂).1]
    exact congrArg ι h
  refine ⟨(Ξ 0 0).image fun ξ => enc y (xof ξ), hne.image _, ?_, fun k hk => ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact (hΞ 0 0).1
  · apply hι
    rw [hu 0 0 k hk, map_sum, sum_image hinj]
    exact sum_congr rfl fun ξ hξ => by rw [map_pow, (hatom ξ hξ).1]
  · intro e he
    obtain ⟨ξ, hξ, rfl⟩ := mem_image.mp he
    exact ⟨xof ξ, rfl, (hatom ξ hξ).2⟩

/-- **Song, Lemma 6.2 (soundness criterion).** If `T` solves the gap system (with `enc`
injective and every form of at most `n + 2` monomials) and has weight below
`R₀ = κ(q − W_deg)`, then the forms have a common zero `z = (1, x)`. -/
theorem soundness (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E} {Q : List (Form P.n)}
    {T : Cell P.n P.r K → ZMod 2} (hy : Function.Injective (enc y))
    (hQ : ∀ h ∈ Q, h.card ≤ P.n + 2) (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) : QuadSat Q := by
  obtain ⟨Ξ, ⟨ξ, hξ⟩, -, -, hsat⟩ := atoms_00 P hd hy hQ hT hw
  obtain ⟨x, -, hx⟩ := hsat ξ hξ
  exact ⟨x, hx⟩

end MerkleWE.Lemma316
