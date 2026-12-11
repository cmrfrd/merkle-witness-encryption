import Mathlib

/-!
# Numeric bounds (Lemma 3.10 and the last step of Lemma 3.11)

* `choose_div_pow_lt_half_pow`: Lemma 3.11, last step. If `16 Q ≤ K D` then
  `C(Q, K) · D^{-K} < 2^{-K}`. The adversary's advantage on a false statement is
  at most `C(Q, K) · D^{-K}`, so a `Q`-query adversary with `Q ≤ KD/16` has
  advantage below `2^{-K}`.
* `choose_div_pow_le`: the intermediate bound `C(Q,K) D^{-K} ≤ (e Q / (K D))^K`.
  The implementation's `security_bits` evaluates this bound exactly as stated
  here.
* `choose_eq_zero_of_lt`: `C(Q, K) = 0` when `Q < K`. With fewer than `K`
  queries an adversary cannot solve `K` puzzles at all.
* `lemma_3_11_final`: the same bound as `choose_div_pow_lt_half_pow`, cleared of
  denominators and stated over `ℕ`: `2^K · C(Q, K) < D^K`.
-/

namespace MerkleWE

open Real

/-- `K! ≥ K^K / e^K`, from `K^K / K! ≤ e^K`. -/
theorem pow_div_exp_le_factorial (K : ℕ) : (K : ℝ) ^ K / exp K ≤ K.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (K : ℝ)) (Nat.cast_nonneg K) K
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [div_le_iff₀ (exp_pos _)]
  linarith

/-- The intermediate bound `C(Q, K) D^{-K} ≤ (e Q / (K D))^K` for `K, D ≥ 1`. -/
theorem choose_div_pow_le (Q K D : ℕ) (hK : 0 < K) (hD : 0 < D) :
    (Q.choose K : ℝ) / (D : ℝ) ^ K ≤ (exp 1 * Q / (K * D)) ^ K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have hKK : (0 : ℝ) < (K : ℝ) ^ K := by positivity
  -- C(Q,K) ≤ Q^K / K! ≤ Q^K e^K / K^K.
  have h1 : (Q.choose K : ℝ) ≤ (Q : ℝ) ^ K / K.factorial := Nat.choose_le_pow_div K Q
  have h2 : (Q : ℝ) ^ K / K.factorial ≤ (Q : ℝ) ^ K * exp K / (K : ℝ) ^ K := by
    rw [div_le_div_iff₀ hf hKK]
    have := pow_div_exp_le_factorial K
    rw [div_le_iff₀ (exp_pos _)] at this
    have hQ : (0 : ℝ) ≤ (Q : ℝ) ^ K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hQ]
  have hexp : exp (K : ℝ) = exp 1 ^ K := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (Q.choose K : ℝ) / (D : ℝ) ^ K
      ≤ (Q : ℝ) ^ K * exp K / (K : ℝ) ^ K / (D : ℝ) ^ K := by
        gcongr; exact h1.trans h2
    _ = (exp 1 * Q / (K * D)) ^ K := by
        rw [hexp, div_pow, mul_pow, mul_pow]; field_simp

/-- **Lemma 3.11, last step.** If `16 Q ≤ K D` with `K, D ≥ 1`, then
`C(Q, K) · D^{-K} < 2^{-K}`. -/
theorem choose_div_pow_lt_half_pow (Q K D : ℕ) (hK : 0 < K) (hD : 0 < D)
    (hQ : 16 * Q ≤ K * D) : (Q.choose K : ℝ) / (D : ℝ) ^ K < (1 / 2 : ℝ) ^ K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hQr : 16 * (Q : ℝ) ≤ K * D := by exact_mod_cast hQ
  have hbase : exp 1 * Q / (K * D) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    nlinarith [mul_le_mul_of_nonneg_left hQr (le_of_lt (exp_pos 1))]
  calc (Q.choose K : ℝ) / (D : ℝ) ^ K ≤ (exp 1 * Q / (K * D)) ^ K := choose_div_pow_le Q K D hK hD
    _ < (1 / 2 : ℝ) ^ K := by
        apply pow_lt_pow_left₀ hbase (by positivity) hK.ne'

/-- With fewer than `K` queries, no `K` puzzles can be solved: `C(Q, K) = 0`. -/
theorem choose_eq_zero_of_lt {Q K : ℕ} (h : Q < K) : Q.choose K = 0 :=
  Nat.choose_eq_zero_of_lt h

/-- **Lemma 3.11, last step (natural-number form).** If `16 Q ≤ K D` with
`K, D ≥ 1`, then `2^K · C(Q, K) < D^K`, which is `C(Q, K) · D^{-K} < 2^{-K}`
with the denominators cleared. -/
theorem lemma_3_11_final (Q K D : ℕ) (hK : 0 < K) (hD : 0 < D) (hQ : 16 * Q ≤ K * D) :
    2 ^ K * Q.choose K < D ^ K := by
  have h := choose_div_pow_lt_half_pow Q K D hK hD hQ
  have hDK : (0 : ℝ) < (D : ℝ) ^ K := by positivity
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [div_lt_iff₀ hDK, one_div, inv_pow] at h
  have hreal : (2 : ℝ) ^ K * Q.choose K < (D : ℝ) ^ K :=
    calc (2 : ℝ) ^ K * Q.choose K < 2 ^ K * ((2 ^ K)⁻¹ * (D : ℝ) ^ K) := by gcongr
      _ = (D : ℝ) ^ K := by field_simp
  exact_mod_cast hreal

end MerkleWE
