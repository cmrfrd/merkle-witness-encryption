import MerkleWE.Theorem41
import MerkleWE.Lemma316.System

/-!
# The gap reduction's parameters for the inputs of Lemma 3.16 (Song, Theorem 7.1)

The WE paper's **Lemma 3.16** (Guan–Yogev, App. A) instantiates the gap reduction
(Song, ePrint 2026/1655, "song.txt") with the parameter choice of the proof of
**Song's Theorem 7.1**. For the inputs `(v, r, B)` of `MerkleWE.Inputs`
(`Theorem41.lean`):

* `n = v`, `d` = the least power of two `≥ v^B` (`Inputs.d`), `q` = the least power
  of two `≥ 12 r d v²` (`Inputs.q`), `κ = d^r`;
* `c = ⌈v / log₂ q⌉` (`gapC`, no `max 2`: Song's `c` itself).

`gapParams p` is the resulting `Params` (`Basic.lean`); `K` is any field with `q`
elements. This file proves the facts of the proof of Theorem 7.1 that Lemma 3.16
uses, from `Inputs.Valid` alone (`v ≥ 2`, `r ≥ 1`, `B ≥ 3`):

* `gap_cells_eq_M`, `gap_M_eq`, `gap_R1_eq_k`: **Eq. (2), Eq. (3)**. Song's table
  has `M = (v+1)²q^{r+1}` cells and completeness weight `R₁ = q(v+1)² = k`, the `M` and
  `k` of Lemma 3.16.
* `gap_kappa_ge`: `κ ≥ n + 1` (Song §3.4, "as Section 3 requires").
* `gap_c_mul_qExp_ge`: `c · log₂ q ≥ n`, so `E = 𝔽_{q^c}` has `n` independent
  `y_i` over `𝔽₂` (Theorem 7.1).
* `gap_twelve_Wdeg_lt_q`: `12 W_deg < q`, Theorem 7.1's chain
  `W_deg < 4rdn²/log₂ q ≤ q/(3 log₂ q) ≤ q/12`; hence `W_deg < q` (completeness,
  Lemma 3.13), `2 W_deg < q` (Song's `q > 2W_deg`) and `4 W_deg < q`.
* `four_K_eq`, `gap_K_le_R0`, `gap_K_lt_R0`: the gap. `4K = 3qκ` and
  `R₀ = κ(q − W_deg) > 3qκ/4`, so the soundness threshold `K = ⌈¾ q d^r⌉` of
  Lemma 3.16 is below Song's `R₀`.
* `gapC_pos`: `c ≥ 1`.

The theorems live in `MerkleWE.Lemma316` and take the inputs `p : Inputs`
explicitly, so they are called as `gap_K_lt_R0 p hp`.
-/

namespace MerkleWE.Lemma316

open Finset

/-! ## Definitions -/

/-- **Song, Theorem 7.1.** The extension degree `c = ⌈v / log₂ q⌉` (Song's `c`, with
`n = v`; no `max 2`). -/
def gapC (p : Inputs) : ℕ := (p.v + p.qExp - 1) / p.qExp

/-- **Lemma 3.16 / Song, Theorem 7.1.** The gap reduction's parameters for the inputs `p`:
`n = v`, `r`, `d` (the least power of two `≥ v^B`) and `c = ⌈v / log₂ q⌉`. The field
size is `q = p.q` (the least power of two `≥ 12 r d v²`). -/
def gapParams (p : Inputs) : Params := ⟨p.v, p.r, p.d, gapC p⟩

theorem gapC_def (p : Inputs) : gapC p = (p.v + p.qExp - 1) / p.qExp := rfl

@[simp] theorem gapParams_n (p : Inputs) : (gapParams p).n = p.v := rfl
@[simp] theorem gapParams_r (p : Inputs) : (gapParams p).r = p.r := rfl
@[simp] theorem gapParams_d (p : Inputs) : (gapParams p).d = p.d := rfl
@[simp] theorem gapParams_c (p : Inputs) : (gapParams p).c = gapC p := rfl

/-- Song's `κ = d^r` for the inputs `p`. -/
theorem gapParams_kappa (p : Inputs) : (gapParams p).kappa = p.d ^ p.r := rfl

/-- `d ≥ 1` (Song's `d ≥ 2`, Theorem 7.1). -/
theorem gapParams_d_pos (p : Inputs) : 1 ≤ (gapParams p).d := p.d_pos

/-! ## Sizes (Eq. (2), Eq. (3)) -/

/-- **Lemma 3.16 (Song's Eq. (2)).** Over a field `K` with `q` elements, Song's table has
`|Cell| = (v+1)² q^r q = M` cells, the `M` of Lemma 3.16. -/
theorem gap_cells_eq_M (p : Inputs) {K : Type*} [Fintype K] (hK : Fintype.card K = p.q) :
    Fintype.card (Cell p.v p.r K) = p.M := by
  simp only [Cell, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, prod_const, card_univ,
    hK, Inputs.M]
  ring

/-- **Lemma 3.16 (Song's Eq. (2)).** Song's column count `M = (n+1)²q^{r+1}` is the `M` of
Lemma 3.16. -/
theorem gap_M_eq (p : Inputs) : (gapParams p).M p.q = p.M := rfl

/-- **Lemma 3.16 (Song's Eq. (3)).** Song's completeness weight `R₁ = q(n+1)²` is the
completeness threshold `k = (v+1)² q` of Lemma 3.16. -/
theorem gap_R1_eq_k (p : Inputs) : (gapParams p).R1 p.q = p.k := by
  simp only [Params.R1, gapParams_n, Inputs.k]
  ring

/-! ## Song's hypotheses (Theorem 7.1) -/

/-- **Song, Theorem 7.1.** `κ = d^r ≥ n + 1`, as Section 3 requires: `d ≥ v^B ≥ v³` and
`r ≥ 1`. -/
theorem gap_kappa_ge (p : Inputs) (hp : p.Valid) : p.v + 1 ≤ (gapParams p).kappa := by
  obtain ⟨hv, hr, hB, -⟩ := hp
  have hd : p.v ^ p.B ≤ p.d := Nat.le_pow_clog one_lt_two _
  have h1 : p.v ^ 3 ≤ p.v ^ p.B := Nat.pow_le_pow_right (by omega) hB
  have h2 : p.v + 1 ≤ p.v ^ 3 := by
    rw [show p.v ^ 3 = p.v * (p.v * p.v) by ring]
    nlinarith
  have h3 : p.d ≤ p.d ^ p.r := Nat.le_self_pow (by omega) _
  rw [gapParams_kappa]
  omega

/-- `log₂ q ≥ 1` for valid inputs. -/
theorem qExp_pos (p : Inputs) (hp : p.Valid) : 0 < p.qExp := by
  have := p.qExp_ge hp
  omega

/-- **Song, Theorem 7.1.** `c ≥ 1`: `c = ⌈v / log₂ q⌉` with `v ≥ 2`. -/
theorem gapC_pos (p : Inputs) (hp : p.Valid) : 1 ≤ gapC p := by
  have hq := qExp_pos p hp
  have hv : 2 ≤ p.v := hp.1
  unfold gapC
  rw [Nat.le_div_iff_mul_le hq]
  omega

/-- **Song, Theorem 7.1.** `c · log₂ q ≥ n`: `[E : 𝔽₂] = c log₂ q ≥ n`, so the first `n`
members of an `𝔽₂`-basis of `E` exist. -/
theorem gap_c_mul_qExp_ge (p : Inputs) (hp : p.Valid) : p.v ≤ gapC p * p.qExp := by
  rw [mul_comm]
  exact le_mul_ceilDiv p.v p.qExp (qExp_pos p hp)

/-- `(c − 1) · log₂ q < n`, from `c = ⌈n / log₂ q⌉`. -/
theorem gapC_sub_one_mul_lt (p : Inputs) (hp : p.Valid) : (gapC p - 1) * p.qExp < p.v := by
  have hq := qExp_pos p hp
  have hc := gapC_pos p hp
  have h : ¬ gapC p ≤ gapC p - 1 := by omega
  unfold gapC at h
  rw [ceilDiv_le_iff p.v p.qExp _ hq, not_le] at h
  unfold gapC
  rw [mul_comm]
  exact h

/-- **Song, Theorem 7.1 (the parameter inequalities).** `12 W_deg < q`. Song's chain:
`W_deg · log₂ q = 2r W_syn (d−1)(c−1) log₂ q ≤ 2r · 2n · d · n = 4rdn²` (using
`W_syn = n + 2 ≤ 2n`, `d − 1 ≤ d`, `(c−1) log₂ q < n`), so
`3 W_deg log₂ q ≤ 12 r d n² ≤ q`, and `log₂ q ≥ 6`. If `c = 1` then `W_deg = 0`. -/
theorem gap_twelve_Wdeg_lt_q (p : Inputs) (hp : p.Valid) : 12 * (gapParams p).Wdeg < p.q := by
  have hv : 2 ≤ p.v := hp.1
  have hq6 : 6 ≤ p.qExp := p.qExp_ge hp
  have hc := gapC_sub_one_mul_lt p hp
  have hqpos : 0 < p.q := p.q_pos
  -- `W_deg · log₂ q ≤ 4 r d v²`
  have h1 : (gapParams p).Wdeg * p.qExp ≤ 4 * p.r * p.d * p.v ^ 2 := by
    simp only [Params.Wdeg, Params.Wsyn, gapParams_n, gapParams_r, gapParams_d,
      gapParams_c]
    calc 2 * p.r * (p.v + 2) * (p.d - 1) * (gapC p - 1) * p.qExp
        = 2 * p.r * (p.v + 2) * (p.d - 1) * ((gapC p - 1) * p.qExp) := by ring
      _ ≤ 2 * p.r * (2 * p.v) * p.d * p.v := by
          gcongr
          all_goals omega
      _ = 4 * p.r * p.d * p.v ^ 2 := by ring
  have h2 : 12 * p.r * p.d * p.v ^ 2 ≤ p.q := Nat.le_pow_clog one_lt_two _
  -- so `18 W_deg ≤ 3 W_deg log₂ q ≤ 12 r d v² ≤ q`
  have h3 : 18 * (gapParams p).Wdeg ≤ p.q := by
    calc 18 * (gapParams p).Wdeg = 3 * ((gapParams p).Wdeg * 6) := by ring
      _ ≤ 3 * ((gapParams p).Wdeg * p.qExp) := by gcongr
      _ ≤ 3 * (4 * p.r * p.d * p.v ^ 2) := by gcongr
      _ = 12 * p.r * p.d * p.v ^ 2 := by ring
      _ ≤ p.q := h2
  omega

/-- **Lemma 3.13 (completeness hypothesis).** `W_deg < q`. -/
theorem gap_Wdeg_lt_q (p : Inputs) (hp : p.Valid) : (gapParams p).Wdeg < p.q := by
  have := gap_twelve_Wdeg_lt_q p hp
  omega

/-- **Song, Theorem 7.1.** `q > 2 W_deg`. -/
theorem gap_two_Wdeg_lt_q (p : Inputs) (hp : p.Valid) : 2 * (gapParams p).Wdeg < p.q := by
  have := gap_twelve_Wdeg_lt_q p hp
  omega

/-- **Song, Theorem 7.1.** `4 W_deg < q`, i.e. `W_deg < q/4`, so `q − W_deg > 3q/4`. -/
theorem gap_four_Wdeg_lt_q (p : Inputs) (hp : p.Valid) : 4 * (gapParams p).Wdeg < p.q := by
  have := gap_twelve_Wdeg_lt_q p hp
  omega

/-! ## The gap (Theorem 7.1, Lemma 3.16) -/

/-- **Lemma 3.16.** `4K = 3qκ`, i.e. `K = ¾ q κ` exactly (both `q` and `κ` are powers of
two and `qκ ≥ 4`). -/
theorem four_K_eq (p : Inputs) (hp : p.Valid) : 4 * p.K = 3 * (p.q * (gapParams p).kappa) := by
  have hE : 2 ≤ p.qExp + p.r * p.dExp := by have := p.qExp_ge hp; omega
  have hqκ : p.q * (gapParams p).kappa = 2 ^ (p.qExp + p.r * p.dExp) := by
    rw [gapParams_kappa]
    unfold Inputs.q Inputs.d
    rw [← pow_mul, ← pow_add, mul_comm p.dExp p.r]
  obtain ⟨E', hE'⟩ : ∃ E', p.qExp + p.r * p.dExp = E' + 2 := ⟨_, (Nat.sub_add_cancel hE).symm⟩
  rw [p.K_eq hp, hqκ, hE', Nat.add_sub_cancel, pow_add]
  ring

/-- **Lemma 3.16 / Song, Theorem 7.1 (the gap), strict.** `K < R₀ = κ(q − W_deg)`: since
`4 W_deg < q`, `4R₀ = κ(4q − 4W_deg) > 3qκ = 4K`. -/
theorem gap_K_lt_R0 (p : Inputs) (hp : p.Valid) : p.K < (gapParams p).R0 p.q := by
  have h4W := gap_four_Wdeg_lt_q p hp
  have h4K := four_K_eq p hp
  have hκ : 0 < (gapParams p).kappa := by rw [gapParams_kappa]; exact pow_pos p.d_pos _
  obtain ⟨e, he⟩ : ∃ e, p.q = (gapParams p).Wdeg + e := ⟨p.q - (gapParams p).Wdeg, by omega⟩
  have hsub : p.q - (gapParams p).Wdeg = e := by omega
  rw [Params.R0, hsub]
  have h1 : 4 * p.K = 3 * ((gapParams p).kappa * (gapParams p).Wdeg) +
      3 * ((gapParams p).kappa * e) := by
    rw [h4K, he]; ring
  have h2 : (gapParams p).kappa * (3 * (gapParams p).Wdeg) < (gapParams p).kappa * e :=
    Nat.mul_lt_mul_of_pos_left (by omega) hκ
  have h3 : (gapParams p).kappa * (3 * (gapParams p).Wdeg) =
      3 * ((gapParams p).kappa * (gapParams p).Wdeg) := by ring
  omega

/-- **Lemma 3.16 / Song, Theorem 7.1 (the gap).** `K ≤ R₀ = κ(q − W_deg)`. -/
theorem gap_K_le_R0 (p : Inputs) (hp : p.Valid) : p.K ≤ (gapParams p).R0 p.q :=
  (gap_K_lt_R0 p hp).le

end MerkleWE.Lemma316
