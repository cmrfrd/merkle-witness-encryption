import MerkleWE.Lemma316.Soundness

/-!
# Decoding a light solution (WE paper, App. A.2)

The decoder of the WE paper (Guan–Yogev, ePrint 2026/3124), **Lemma 3.16** "Decode", App. A.2,
built on Song's soundness criterion (Lemma 6.2, ePrint 2026/1655) through `atoms_00`.

Let `T` be a solution of the gap system of weight below `R₀`, and `m_j = u_{0,0,j}` the moments
of its `(0, 0)` entry. By `atoms_00` there is a nonempty set `Ξ ⊆ E` of fewer than `κ` atoms
with `m_j = Σ_{ξ ∈ Ξ} ξ^j` on the window `0 ≤ j ≤ 2κ − 3` (which lies below `W_iso`), each of
them `enc(x)` of a common zero `(1, x)` of the forms. The decoder finds the monic polynomial
`g = Σ_i c_i X^i` of least degree `< κ` with `Σ_i c_i m_{j+i} = 0` for every `0 ≤ j < κ − 1`
(`Annihilates`; e.g. by Berlekamp–Massey), and decodes any root of it.

* `Annihilates`: the annihilation condition of App. A.2, step 2.
* `annihilates_iff`: for a power sum over at most `κ − 1` atoms, a polynomial of degree `< κ`
  annihilates the window exactly when every atom is a root of it (Vandermonde isolation,
  Song's Lemma 6.1, with `N = κ − 1`).
* `decode_atoms`: the atoms `Ξ` of a light solution and the characterization of all
  annihilators of degree `< κ`; the minimal monic one is `∏_{ξ ∈ Ξ} (X − ξ)`.
* `decode_spec`: the correctness of App. A.2 as planned: a monic annihilator of degree `< κ`
  exists, and every minimal one has positive degree and only roots `enc(x)` with `(1, x)` a
  common zero of the forms.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

/-- **App. A.2, step 2.** The polynomial `g = Σ_i c_i X^i` annihilates the moment window:
`Σ_{i ≤ deg g} c_i m_{j+i} = 0` for every `0 ≤ j < κ − 1`. -/
def Annihilates (P : Params) {E : Type*} [Semiring E] (m : ℕ → E) (g : E[X]) : Prop :=
  ∀ j < P.kappa - 1, ∑ i ∈ range (g.natDegree + 1), g.coeff i * m (j + i) = 0

/-- **App. A.2** (correctness of step 2). Let `m_k = Σ_{ξ ∈ Ξ} ξ^k` on the window
`0 ≤ k ≤ 2κ − 3` with `|Ξ| ≤ κ − 1`. A polynomial `g` of degree `< κ` annihilates the window
iff every atom `ξ ∈ Ξ` is a root of `g`. -/
theorem annihilates_iff {E : Type*} [Field E] (P : Params) {m : ℕ → E} {Ξ : Finset E}
    (hm : ∀ k, k + 3 ≤ 2 * P.kappa → m k = ∑ ξ ∈ Ξ, ξ ^ k) (hcard : Ξ.card + 1 ≤ P.kappa)
    {g : E[X]} (hg : g.natDegree < P.kappa) :
    Annihilates P m g ↔ ∀ ξ ∈ Ξ, g.IsRoot ξ := by
  -- On the window, the annihilation sum is `Σ_{ξ ∈ Ξ} g(ξ) ξ^j`.
  have hsum : ∀ j < P.kappa - 1, ∑ i ∈ range (g.natDegree + 1), g.coeff i * m (j + i) =
      ∑ ξ ∈ Ξ, g.eval ξ * ξ ^ j := by
    intro j hj
    have hwin : ∀ i ∈ range (g.natDegree + 1), g.coeff i * m (j + i) =
        ∑ ξ ∈ Ξ, g.coeff i * ξ ^ i * ξ ^ j := by
      intro i hi
      rw [mem_range] at hi
      rw [hm (j + i) (by omega), mul_sum]
      exact sum_congr rfl fun ξ _ => by ring
    rw [sum_congr rfl hwin, sum_comm]
    exact sum_congr rfl fun ξ _ => by rw [eval_eq_sum_range, sum_mul]
  constructor
  · intro h
    exact isolation Ξ (fun ξ => g.eval ξ) (N := P.kappa - 1) (by omega)
      fun j hj => (hsum j hj).symm.trans (h j hj)
  · intro h j hj
    rw [hsum j hj]
    exact sum_eq_zero fun ξ hξ => by rw [(h ξ hξ).eq_zero, zero_mul]

/-- The polynomial `∏_{ξ ∈ Ξ} (X − ξ)` is monic of degree `|Ξ|`, its roots are exactly `Ξ`, and
it divides every nonzero polynomial vanishing on `Ξ`. -/
theorem prod_X_sub_C_spec {E : Type*} [Field E] (Ξ : Finset E) :
    (∏ ξ ∈ Ξ, (X - C ξ)).Monic ∧ (∏ ξ ∈ Ξ, (X - C ξ)).natDegree = Ξ.card ∧
      (∀ ξ, (∏ ξ' ∈ Ξ, (X - C ξ')).IsRoot ξ ↔ ξ ∈ Ξ) ∧
      ∀ g : E[X], g ≠ 0 → (∀ ξ ∈ Ξ, g.IsRoot ξ) → (∏ ξ ∈ Ξ, (X - C ξ)) ∣ g := by
  refine ⟨monic_prod_of_monic _ _ fun ξ _ => monic_X_sub_C ξ, ?_, fun ξ => ?_, fun g hg h => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun ξ _ => monic_X_sub_C ξ]
    simp
  · simp [IsRoot, eval_prod, prod_eq_zero_iff, sub_eq_zero]
  · rw [prod_eq_multiset_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hg,
      Multiset.le_iff_subset Ξ.nodup]
    intro ξ hξ
    exact (mem_roots hg).mpr (h ξ hξ)

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]
  [CharP E 2]

/-- **App. A.2 (decoding), with the atoms.** If `T` solves the gap system (with `enc` injective
and every form of at most `n + 2` monomials) and has weight below `R₀`, there is a nonempty set
`Ξ ⊆ E` of fewer than `κ` atoms such that:
* `u_{0,0,k} = Σ_{ξ ∈ Ξ} ξ^k` for `k < W_iso` (in particular on the window `k ≤ 2κ − 3`);
* every `ξ ∈ Ξ` is `enc(x)` for a common zero `(1, x)` of the forms;
* a polynomial of degree `< κ` annihilates the window iff it vanishes on `Ξ`;
* every monic annihilator of degree `< κ` and least degree is `∏_{ξ ∈ Ξ} (X − ξ)`. -/
theorem decode_atoms (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hy : Function.Injective (enc y))
    (hQ : ∀ h ∈ Q, h.card ≤ P.n + 2) (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) :
    ∃ Ξ : Finset E, Ξ.Nonempty ∧ Ξ.card + 1 ≤ P.kappa ∧
      (∀ k < P.Wiso, u P ζ 0 0 k T = ∑ ξ ∈ Ξ, ξ ^ k) ∧
      (∀ ξ ∈ Ξ, ∃ x, enc y x = ξ ∧ ∀ h ∈ Q, h.eval (Fin.cons 1 x) = 0) ∧
      (∀ g : E[X], g.natDegree < P.kappa →
        (Annihilates P (u P ζ 0 0 · T) g ↔ ∀ ξ ∈ Ξ, g.IsRoot ξ)) ∧
      ∀ g : E[X], g.Monic → g.natDegree < P.kappa → Annihilates P (u P ζ 0 0 · T) g →
        (∀ g' : E[X], g'.Monic → g'.natDegree < g.natDegree →
          ¬ Annihilates P (u P ζ 0 0 · T) g') →
        g = ∏ ξ ∈ Ξ, (X - C ξ) := by
  obtain ⟨Ξ, hne, hcard, hmom, hsat⟩ := atoms_00 P hd hy hQ hT hw
  -- The window `0 ≤ k ≤ 2κ − 3` lies below `W_iso = (n+2)(κ − 1) + 1`.
  have hwin : ∀ k, k + 3 ≤ 2 * P.kappa → k < P.Wiso := by
    intro k hk
    have : 2 * (P.kappa - 1) ≤ (P.n + 2) * (P.kappa - 1) := Nat.mul_le_mul_right _ (by omega)
    have hWiso : P.Wiso = (P.n + 2) * (P.kappa - 1) + 1 := rfl
    omega
  have hiff : ∀ g : E[X], g.natDegree < P.kappa →
      (Annihilates P (u P ζ 0 0 · T) g ↔ ∀ ξ ∈ Ξ, g.IsRoot ξ) := fun g hg =>
    annihilates_iff P (fun k hk => hmom k (hwin k hk)) hcard hg
  obtain ⟨hmon, hdeg, hroot, hdvd⟩ := prod_X_sub_C_spec Ξ
  refine ⟨Ξ, hne, hcard, hmom, hsat, hiff, fun g hgm hg hann hmin => ?_⟩
  have hdeg0 : (∏ ξ ∈ Ξ, (X - C ξ)).natDegree < P.kappa := by omega
  have hann0 : Annihilates P (u P ζ 0 0 · T) (∏ ξ ∈ Ξ, (X - C ξ)) :=
    (hiff _ hdeg0).mpr fun ξ hξ => (hroot ξ).mpr hξ
  have hle : g.natDegree ≤ (∏ ξ ∈ Ξ, (X - C ξ)).natDegree := by
    by_contra hlt
    exact hmin _ hmon (not_le.mp hlt) hann0
  exact eq_of_monic_of_dvd_of_natDegree_le hmon hgm
    (hdvd g hgm.ne_zero ((hiff g hg).mp hann)) hle

/-- **App. A.2 (decoding), correctness.** If `T` solves the gap system (with `enc` injective and
every form of at most `n + 2` monomials) and has weight below `R₀`, then some monic polynomial
of degree `< κ` annihilates the moment window of the `(0, 0)` entry, and every such polynomial
of least degree has positive degree, and each of its roots is `enc(x)` for a common zero
`(1, x)` of the forms. -/
theorem decode_spec (P : Params) (hd : 1 ≤ P.d) {ζ : E} {y : Fin P.n → E}
    {Q : List (Form P.n)} {T : Cell P.n P.r K → ZMod 2} (hy : Function.Injective (enc y))
    (hQ : ∀ h ∈ Q, h.card ≤ P.n + 2) (hT : IsSolution P ζ y Q T)
    (hw : weight T < P.R0 (Fintype.card K)) :
    (∃ g : E[X], g.Monic ∧ g.natDegree < P.kappa ∧ Annihilates P (u P ζ 0 0 · T) g) ∧
      ∀ g : E[X], g.Monic → g.natDegree < P.kappa → Annihilates P (u P ζ 0 0 · T) g →
        (∀ g' : E[X], g'.Monic → g'.natDegree < g.natDegree →
          ¬ Annihilates P (u P ζ 0 0 · T) g') →
        0 < g.natDegree ∧
          ∀ ξ, g.IsRoot ξ → ∃ x, enc y x = ξ ∧ ∀ h ∈ Q, h.eval (Fin.cons 1 x) = 0 := by
  obtain ⟨Ξ, hne, hcard, -, hsat, hiff, hmin⟩ := decode_atoms P hd hy hQ hT hw
  obtain ⟨hmon, hdeg, hroot, -⟩ := prod_X_sub_C_spec Ξ
  have hdeg0 : (∏ ξ ∈ Ξ, (X - C ξ)).natDegree < P.kappa := by omega
  refine ⟨⟨_, hmon, hdeg0, (hiff _ hdeg0).mpr fun ξ hξ => (hroot ξ).mpr hξ⟩,
    fun g hgm hg hann hmin' => ?_⟩
  rw [hmin g hgm hg hann hmin', hdeg]
  exact ⟨hne.card_pos, fun ξ hξ => hsat ξ ((hroot ξ).mp hξ)⟩

end MerkleWE.Lemma316
