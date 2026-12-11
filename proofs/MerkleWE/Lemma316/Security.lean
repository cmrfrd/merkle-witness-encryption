import MerkleWE.MainTheorem
import MerkleWE.Lemma316.Decoding
import MerkleWE.Lemma316.Completeness
import MerkleWE.Lemma316.Bridge
import MerkleWE.Lemma316.Fields
import MerkleWE.Lemma316.FrontEnd.Forms

/-!
# Lemma 3.16 for the gap system of a circuit, and Theorem 4.1 without `hsound`

The WE paper (Guan–Yogev, ePrint 2026/3124) states **Lemma 3.16**: the gap reduction
(Song, ePrint 2026/1655) is a reduction to syndrome decoding (Definition 3.15) with `M` columns and
thresholds `k`, `K`, and it has a decoder. This file proves the three properties for the
syndrome-decoding instance of a circuit `C`, given in the form the scheme uses:
* an instance `(A, s)` that *represents* the gap system for the parameters `gapParams p`,
  the forms `gapForms C v` of `C` (Tseitin + Song's Lemma 3.2), a field `K` with `q`
  elements, any `ζ ∈ E` and encoding vectors `y` (`Represents`, `Bridge.lean`);
* the column order `e : Fin M ≃ Cell`, so that a set `S` of columns is the table
  `tableOf e S`.

Rust's matrix is one such instance, and `exists_represents` constructs one.

* `lemma_3_16_soundness`: **Lemma 3.16, Soundness.** If `C` is unsatisfiable, every solution
  has size at least `K` (Song's Lemma 6.2 with `K ≤ R₀`). This discharges the hypothesis
  `hsound` of `theorem_4_1_security_rom`.
* `gapSupport`, `lemma_3_16_completeness`: **Lemma 3.16, Completeness** (Song's
  Lemma 3.13). For a witness `x`, the support of the honest table of `encodeWitness C v x` is
  a solution of size at most `k`. This needs a power basis with generator `ζ` and `c`
  elements.
* `lemma_3_16_decoding`: **Lemma 3.16, Decoding** (App. A.2). For a solution of size below
  `K`, a minimal monic annihilator of the moment window exists. Every such annihilator has
  positive degree, and each of its roots is `enc(z)` with `decodeWitness C v z` a satisfying
  input of `C`. The Berlekamp–Massey and root-finding algorithms are not formalized; their
  outputs are characterized here.
* `theorem_4_1_security_rom_gap`, `theorem_4_1_security_gap`: **Theorem 4.1** (security in
  the ROM and in the guessing game) for the instance of an unsatisfiable circuit, with no
  `hsound` hypothesis (`s ≠ 0` comes from `Represents.target_ne_zero`).
* `theorem_4_1_security_rom_gap_canonical`: the same with no field or representation
  hypotheses. Over the canonical fields `gapK p = 𝔽_q`, `gapE p = 𝔽_{q^c}`, the generator
  `(gapPB p).gen`, the encoding vectors `gapY p` and the numbering `gapCellEquiv p hp`,
  some `(A, s)` represents the gap system, and the bound holds for every adversary.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]
  [CharP E 2]

/-! ## Lemma 3.16 -/

/-- **WE paper, Lemma 3.16, Soundness** (Song's Lemma 6.2 and Theorem 7.1). Let `(A, s)`
represent the gap system for the circuit `C` (parameters `gapParams p`, forms
`gapForms C v`, `|K| = q`, `enc` injective). If `C` is unsatisfiable, every solution `S` of
`(A, s)` has size at least `K`. -/
theorem lemma_3_16_soundness (p : Inputs) (hp : p.Valid) (C : Circuit) (hC : ¬ C.Satisfiable)
    (hv : gapVars C ≤ p.v) (hK : Fintype.card K = p.q) (ζ : E) (y : Fin p.v → E)
    (hy : Function.Injective (enc y)) (e : Fin p.M ≃ Cell p.v p.r K) {ℓ : ℕ}
    (A : Fin p.M → Vec ℓ) (s : Vec ℓ)
    (hrep : Represents (gapParams p) ζ y (gapForms C p.v) e A s) :
    ∀ S : Finset (Fin p.M), ∑ i ∈ S, A i = s → p.K ≤ S.card := by
  intro S hS
  by_contra hlt
  have hw : weight (tableOf e S) < (gapParams p).R0 (Fintype.card K) := by
    rw [weight_tableOf, hK]
    exact (not_le.mp hlt).trans_le (gap_K_le_R0 p hp)
  exact hC ((gapForms_sat_iff C hv).mp (soundness (gapParams p) (gapParams_d_pos p) hy
    (gapForms_card_le C hv) ((hrep S).mp hS) hw))

/-- **WE paper, Definition 3.15, `Support`** (Song's Lemma 3.13). The columns of the honest
table of the witness `x`: the `i` whose cell `e i` holds a `1` in the honest table of
`z = (1, encodeWitness C v x)` with generator `pb.gen`. -/
noncomputable def gapSupport (p : Inputs) (C : Circuit) (pb : PowerBasis K E)
    (y : Fin p.v → E) (e : Fin p.M ≃ Cell p.v p.r K) (x : Fin C.n → Bool) : Finset (Fin p.M) :=
  univ.filter fun i => honest (gapParams p) pb y (encodeWitness C p.v x) (e i) ≠ 0

omit [Fintype K] [CharP K 2] in
/-- The table of `gapSupport` is the honest table. -/
theorem tableOf_gapSupport (p : Inputs) (C : Circuit) (pb : PowerBasis K E) (y : Fin p.v → E)
    (e : Fin p.M ≃ Cell p.v p.r K) (x : Fin C.n → Bool) :
    tableOf e (gapSupport p C pb y e x) = honest (gapParams p) pb y (encodeWitness C p.v x) := by
  funext c
  have hbit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  simp only [tableOf_apply, gapSupport, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
  split_ifs with h
  · exact (hbit _ h).symm
  · exact (not_not.mp h).symm

/-- **WE paper, Lemma 3.16, Completeness** (Song's Lemma 3.13). Let `(A, s)` represent Song's
system for the circuit `C` with generator `ζ = pb.gen` of a power basis with `c` elements and
`|K| = q`. For every input `x` with `C(x) = 1`, `gapSupport` is a solution of `(A, s)` of size
at most `k = (v+1)²q`. -/
theorem lemma_3_16_completeness (p : Inputs) (hp : p.Valid) (C : Circuit) (hv : gapVars C ≤ p.v)
    {x : Fin C.n → Bool} (hx : C.eval x = true) (hK : Fintype.card K = p.q)
    (pb : PowerBasis K E) (hc : pb.dim = gapC p) (y : Fin p.v → E)
    (e : Fin p.M ≃ Cell p.v p.r K) {ℓ : ℕ} (A : Fin p.M → Vec ℓ) (s : Vec ℓ)
    (hrep : Represents (gapParams p) pb.gen y (gapForms C p.v) e A s) :
    ∑ i ∈ gapSupport p C pb y e x, A i = s ∧ (gapSupport p C pb y e x).card ≤ p.k := by
  have hq : (gapParams p).Wdeg < Fintype.card K := hK ▸ gap_Wdeg_lt_q p hp
  have htab := tableOf_gapSupport p C pb y e x
  refine ⟨(hrep _).mpr ?_, ?_⟩
  · have key : IsSolution (gapParams p) pb.gen y (gapForms C p.v)
        (honest (gapParams p) pb y (encodeWitness C p.v x)) :=
      honest_isSolution (gapParams_d_pos p) hc hq (encodeWitness_root C hv hx)
    convert key using 1
  · have key : weight (honest (gapParams p) pb y (encodeWitness C p.v x)) ≤
        (gapParams p).R1 (Fintype.card K) := honest_weight_le
    rw [hK, gap_R1_eq_k p, ← htab] at key
    exact (weight_tableOf e _).symm.le.trans key

/-- **WE paper, Lemma 3.16, Decoding** (App. A.2). Let `(A, s)` represent the gap system for
the circuit `C` (`|K| = q`, `enc` injective), and let `S` be a solution of size below `K`. Then
a monic polynomial of degree `< κ` annihilates the moments `m_j = u_{0,0,j}` of `tableOf e S`
on the window `0 ≤ j < κ − 1`. Every such polynomial of least degree has positive degree, and
each of its roots is `enc(z)` for a `z` whose decoded input satisfies `C`. -/
theorem lemma_3_16_decoding (p : Inputs) (hp : p.Valid) (C : Circuit) (hv : gapVars C ≤ p.v)
    (hK : Fintype.card K = p.q) (ζ : E) (y : Fin p.v → E) (hy : Function.Injective (enc y))
    (e : Fin p.M ≃ Cell p.v p.r K) {ℓ : ℕ} (A : Fin p.M → Vec ℓ) (s : Vec ℓ)
    (hrep : Represents (gapParams p) ζ y (gapForms C p.v) e A s) (S : Finset (Fin p.M))
    (hS : ∑ i ∈ S, A i = s) (hSK : S.card < p.K) :
    (∃ g : E[X], g.Monic ∧ g.natDegree < (gapParams p).kappa ∧
        Annihilates (gapParams p) (u (gapParams p) ζ 0 0 · (tableOf e S)) g) ∧
      ∀ g : E[X], g.Monic → g.natDegree < (gapParams p).kappa →
        Annihilates (gapParams p) (u (gapParams p) ζ 0 0 · (tableOf e S)) g →
        (∀ g' : E[X], g'.Monic → g'.natDegree < g.natDegree →
          ¬ Annihilates (gapParams p) (u (gapParams p) ζ 0 0 · (tableOf e S)) g') →
        0 < g.natDegree ∧ ∀ ξ, g.IsRoot ξ →
          ∃ z : Fin p.v → ZMod 2, enc y z = ξ ∧ C.eval (decodeWitness C p.v z) = true := by
  have hw : weight (tableOf e S) < (gapParams p).R0 (Fintype.card K) := by
    rw [weight_tableOf, hK]
    exact hSK.trans_le (gap_K_le_R0 p hp)
  obtain ⟨hex, hmin⟩ := decode_spec (gapParams p) (gapParams_d_pos p) hy
    (gapForms_card_le C hv) ((hrep S).mp hS) hw
  refine ⟨hex, fun g hgm hg hann hming => ?_⟩
  obtain ⟨hpos, hroot⟩ := hmin g hgm hg hann hming
  refine ⟨hpos, fun ξ hξ => ?_⟩
  obtain ⟨z, hz, hzQ⟩ := hroot ξ hξ
  exact ⟨z, hz, decodeWitness_root C hzQ⟩

/-! ## Theorem 4.1 without `hsound` -/

/-- **Theorem 4.1, security (random-oracle model)**, for the gap reduction's instance of an
unsatisfiable circuit `C`. The hypothesis `hsound` of `theorem_4_1_security_rom` is
discharged by `lemma_3_16_soundness`, and `s ≠ 0` comes from `Represents.target_ne_zero`.
Every deterministic oracle adversary making `⌊T^{2−ε}⌋` block queries has advantage below
`2^{−K}`. -/
theorem theorem_4_1_security_rom_gap (p : Inputs) (hp : p.Valid) {num den : ℕ}
    (hε : 0 < num ∧ num < den) (hcert : p.certificate num den = true) (C : Circuit)
    (hC : ¬ C.Satisfiable) (hv : gapVars C ≤ p.v) (hK : Fintype.card K = p.q) (ζ : E)
    (y : Fin p.v → E) (hy : Function.Injective (enc y)) (e : Fin p.M ≃ Cell p.v p.r K)
    {ℓ : ℕ} (A : Fin p.M → Vec ℓ) (s : Vec ℓ)
    (hrep : Represents (gapParams p) ζ y (gapForms C p.v) e A s)
    {α : Type*} [Fintype α] [Nonempty α] (Adv : OracleAdv p.M p.D α) :
    |romProb (shareDist A s hrep.target_ne_zero 0)
        (fun y' z H => Adv.output H y' z (p.queries num den) = true) -
      romProb (shareDist A s hrep.target_ne_zero 1)
        (fun y' z H => Adv.output H y' z (p.queries num den) = true)| < (1 / 2 : ℝ) ^ p.K :=
  theorem_4_1_security_rom p hp hε hcert A s hrep.target_ne_zero
    (lemma_3_16_soundness p hp C hC hv hK ζ y hy e A s hrep) Adv

/-- **Theorem 4.1, security (guessing game)**, for the gap reduction's instance of an
unsatisfiable circuit `C`: `theorem_4_1_security` with `hsound` discharged by
`lemma_3_16_soundness`. -/
theorem theorem_4_1_security_gap (p : Inputs) (hp : p.Valid) {num den : ℕ}
    (hε : 0 < num ∧ num < den) (hcert : p.certificate num den = true) (C : Circuit)
    (hC : ¬ C.Satisfiable) (hv : gapVars C ≤ p.v) (hK : Fintype.card K = p.q) (ζ : E)
    (y : Fin p.v → E) (hy : Function.Injective (enc y)) (e : Fin p.M ≃ Cell p.v p.r K)
    {ℓ : ℕ} (A : Fin p.M → Vec ℓ) (s : Vec ℓ)
    (hrep : Represents (gapParams p) ζ y (gapForms C p.v) e A s)
    (σ : Strategy p.M p.D) (out : List (Option Bool) → Bool)
    (hnorep : ∀ y' z, ∀ t₁ < p.queries num den, ∀ t₂ < p.queries num den,
      guessAt σ y' z t₁ = guessAt σ y' z t₂ → t₁ = t₂) :
    |gameProb (shareDist A s hrep.target_ne_zero 0)
        (fun y' z => out (history σ y' z (p.queries num den)) = true) -
      gameProb (shareDist A s hrep.target_ne_zero 1)
        (fun y' z => out (history σ y' z (p.queries num den)) = true)| < (1 / 2 : ℝ) ^ p.K :=
  theorem_4_1_security p hp hε hcert A s hrep.target_ne_zero
    (lemma_3_16_soundness p hp C hC hv hK ζ y hy e A s hrep) σ out hnorep

/-- **Theorem 4.1, security (random-oracle model), canonical instance.** For valid inputs and
an unsatisfiable circuit `C` with `gapVars C ≤ v`, take the canonical fields `gapK p = 𝔽_q`
and `gapE p = 𝔽_{q^c}`, the generator `(gapPB p).gen`, the encoding vectors `gapY p` and the
column numbering `gapCellEquiv p hp`. Some syndrome-decoding instance `(A, s)` with `s ≠ 0`
represents the gap system for `C`. Every solution of it has size at least `K`. Every oracle
adversary making `⌊T^{2−ε}⌋` block queries has advantage below `2^{−K}` against the scheme on
`(A, s)`. -/
theorem theorem_4_1_security_rom_gap_canonical (p : Inputs) (hp : p.Valid) {num den : ℕ}
    (hε : 0 < num ∧ num < den) (hcert : p.certificate num den = true) (C : Circuit)
    (hC : ¬ C.Satisfiable) (hv : gapVars C ≤ p.v) :
    ∃ (ℓ : ℕ) (A : Fin p.M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0),
      Represents (gapParams p) (gapPB p).gen (gapY p) (gapForms C p.v) (gapCellEquiv p hp)
        A s ∧
      (∀ S : Finset (Fin p.M), ∑ i ∈ S, A i = s → p.K ≤ S.card) ∧
      ∀ {α : Type} [Fintype α] [Nonempty α] (Adv : OracleAdv p.M p.D α),
        |romProb (shareDist A s hs0 0)
            (fun y' z H => Adv.output H y' z (p.queries num den) = true) -
          romProb (shareDist A s hs0 1)
            (fun y' z H => Adv.output H y' z (p.queries num den) = true)| <
          (1 / 2 : ℝ) ^ p.K := by
  obtain ⟨ℓ, A, s, hrep⟩ := exists_represents (P := gapParams p) (ζ := (gapPB p).gen)
    (y := gapY p) (Q := gapForms C p.v) (gapCellEquiv p hp)
  have hsound := lemma_3_16_soundness p hp C hC hv (card_gapK p hp) _ _
    (enc_gapY_injective p hp) _ A s hrep
  exact ⟨ℓ, A, s, hrep.target_ne_zero, hrep, hsound, fun Adv =>
    theorem_4_1_security_rom p hp hε hcert A s hrep.target_ne_zero hsound Adv⟩

end MerkleWE.Lemma316
