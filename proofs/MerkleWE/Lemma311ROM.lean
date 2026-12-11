import MerkleWE.ClaimB2
import MerkleWE.RepeatedGuesses

/-!
# Lemma 3.11 in the random-oracle model

Lemma 3.11 is Claim B.2 followed by Claim B.3 (Appendix B, "Proof of
Lemma 3.11"). This file composes them:

* `claim_b3_coins`: Claim B.3 for a guesser that uses random coins, by
  averaging the deterministic statement over the coins.
* `lemma_3_11_rom`: **Lemma 3.11, first part.** For every block-query oracle
  adversary `A` that makes `Q` queries (repeated queries allowed),
  `|p₀ − p₁| ≤ Pr_b[|U| < K ∧ 𝒴₀, 𝒴₁ differ on U] + C(Q, K) D^{-K}`.
* `lemma_3_11_rom_sameMarginal`: **Lemma 3.11, second part.** If `𝒴₀` and
  `𝒴₁` have the same marginal on every set of fewer than `K` coordinates and
  `16 Q ≤ K D`, then `|p₀ − p₁| < 2^{-K}`.
* `scheme_security_rom`: the shares of Construction 4.2 (§4.4).

## Modelling choices

* The oracle is modelled at block granularity (one query returns the `h + 1`
  oracle points of a block `(i, z)`); see `MerkleWE.ClaimB2`. A point query is a
  projection of a block query.
* Queries outside the blocks of the puzzles are answered by independent
  uniform strings, independent of everything else, and are part of the
  adversary's coins. The adversary is deterministic; a randomized adversary is
  a mixture of deterministic ones and the bounds hold for each.
* Repeated queries are allowed: the tail bound of Claim B.3 is proved for
  guessers that repeat guesses (`MerkleWE.claim_b3_rep`), so no "without loss
  of generality, `A` never repeats a query" assumption is needed.
-/

namespace MerkleWE

open Finset

open scoped Classical

variable {M D : ℕ} {α : Type*}

/-- Lemma 3.11 (averaging over the coins): if `|aω − bω| ≤ cω` for every coin
`ω`, the averages satisfy the same bound. -/
theorem abs_avg_sub_le {Ω : Type*} [Fintype Ω] (a b c : Ω → ℝ) (h : ∀ ω, |a ω - b ω| ≤ c ω) :
    |(∑ ω, a ω) / Fintype.card Ω - (∑ ω, b ω) / Fintype.card Ω| ≤
      (∑ ω, c ω) / Fintype.card Ω := by
  rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => h ω))
    (Nat.cast_nonneg _)

/-- Lemma 3.11 (bookkeeping): an event that never happens has probability
zero. -/
theorem coinProb_eq_zero {Ω : Type*} [Fintype Ω] (μ : Dist M)
    {P : (Fin M → Bool) → (Fin M → Fin D) → Ω → Prop} (h : ∀ y z ω, ¬P y z ω) :
    coinProb μ P = 0 := by
  unfold coinProb
  rw [sum_eq_zero fun ω _ => gameProb_eq_zero μ fun y z => h y z ω, zero_div]

/-- **Claim B.3 with random coins.** Let `B ω` be a family of guessers with
outputs `outB ω` (repeated guesses allowed). Then
`|Pr₀[out] − Pr₁[out]| ≤ Pr_b[|U| < K ∧ 𝒴₀, 𝒴₁ differ on U] + C(Q, K) D^{-K}`,
with the probabilities also over uniform coins. -/
theorem claim_b3_coins {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ₀ μ₁ : Dist M)
    (B : Ω → Strategy M D) (outB : Ω → List (Option Bool) → Bool) (Q K : ℕ)
    (hKM : K ≤ M) (hD : 0 < D) (b : Bool) :
    |coinProb μ₀ (fun y z ω => outB ω (history (B ω) y z Q) = true) -
        coinProb μ₁ (fun y z ω => outB ω (history (B ω) y z Q) = true)| ≤
      coinProb (if b then μ₁ else μ₀) (fun y z ω => (solved (B ω) y z Q).card < K ∧
          ¬SameMarginal μ₀ μ₁ (solved (B ω) y z Q)) + (Q.choose K : ℝ) / (D : ℝ) ^ K := by
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  unfold coinProb
  refine (abs_avg_sub_le _ _ (fun ω => gameProb (if b then μ₁ else μ₀)
      (fun y z => (solved (B ω) y z Q).card < K ∧ ¬SameMarginal μ₀ μ₁ (solved (B ω) y z Q)) +
        (Q.choose K : ℝ) / (D : ℝ) ^ K)
      fun ω => claim_b3_rep μ₀ μ₁ (B ω) (outB ω) Q K hKM hD b).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hpos.ne']

/-- **Lemma 3.11 (first part), in the random-oracle model.** Let `A` be a
deterministic oracle adversary that makes `Q` block queries (repeats allowed),
and let `U` be the set of puzzles it solves. For both `b`,
`|p₀ − p₁| ≤ Pr_b[|U| < K ∧ 𝒴₀, 𝒴₁ have different marginals on U] + C(Q, K) D^{-K}`,
where `p_b = Pr[A outputs 1]` for `y ← 𝒴_b`, uniform keys and a uniform
oracle. -/
theorem lemma_3_11_rom [Fintype α] [Nonempty α] (A : OracleAdv M D α) (Q K : ℕ)
    (hKM : K ≤ M) (hD : 0 < D) (μ₀ μ₁ : Dist M) (b : Bool) :
    |romProb μ₀ (fun y z H => A.output H y z Q = true) -
        romProb μ₁ (fun y z H => A.output H y z Q = true)| ≤
      romProb (if b then μ₁ else μ₀) (fun y z H => (A.solvedSet H y z Q).card < K ∧
          ¬SameMarginal μ₀ μ₁ (A.solvedSet H y z Q)) + (Q.choose K : ℝ) / (D : ℝ) ^ K := by
  obtain ⟨B, outB, -, heq⟩ := claim_b2 A Q
  have e₀ : romProb μ₀ (fun y z H => A.output H y z Q = true) =
      coinProb μ₀ (fun y z ω => outB ω (history (B ω) y z Q) = true) :=
    heq μ₀ fun o _ => o = true
  have e₁ : romProb μ₁ (fun y z H => A.output H y z Q = true) =
      coinProb μ₁ (fun y z ω => outB ω (history (B ω) y z Q) = true) :=
    heq μ₁ fun o _ => o = true
  have e₂ : romProb (if b then μ₁ else μ₀) (fun y z H => (A.solvedSet H y z Q).card < K ∧
        ¬SameMarginal μ₀ μ₁ (A.solvedSet H y z Q)) =
      coinProb (if b then μ₁ else μ₀) (fun y z ω => (solved (B ω) y z Q).card < K ∧
        ¬SameMarginal μ₀ μ₁ (solved (B ω) y z Q)) :=
    heq _ fun _ U => U.card < K ∧ ¬SameMarginal μ₀ μ₁ U
  rw [e₀, e₁, e₂]
  exact claim_b3_coins μ₀ μ₁ B outB Q K hKM hD b

/-- **Lemma 3.11 (second part), in the random-oracle model.** If `𝒴₀` and
`𝒴₁` have the same marginal on every set of fewer than `K` coordinates and
`16 Q ≤ K D`, every block-query adversary that makes `Q` queries has advantage
`|p₀ − p₁| < 2^{-K}`. -/
theorem lemma_3_11_rom_sameMarginal [Fintype α] [Nonempty α] (A : OracleAdv M D α) (Q K : ℕ)
    (μ₀ μ₁ : Dist M)
    (hsm : ∀ U : Finset (Fin M), U.card < K → SameMarginal μ₀ μ₁ U)
    (hK : 0 < K) (hKM : K ≤ M) (hD : 0 < D) (hQ : 16 * Q ≤ K * D) :
    |romProb μ₀ (fun y z H => A.output H y z Q = true) -
        romProb μ₁ (fun y z H => A.output H y z Q = true)| < (1 / 2 : ℝ) ^ K := by
  have h := lemma_3_11_rom A Q K hKM hD μ₀ μ₁ false
  have hzero : romProb (if false = true then μ₁ else μ₀) (fun y z H =>
      (A.solvedSet H y z Q).card < K ∧ ¬SameMarginal μ₀ μ₁ (A.solvedSet H y z Q)) = 0 :=
    coinProb_eq_zero _ fun y z H hyzH => hyzH.2 (hsm _ hyzH.1)
  rw [hzero, zero_add] at h
  exact h.trans_lt (choose_div_pow_lt_half_pow Q K D hK hD hQ)

/-- **§4.4 in the random-oracle model.** If every solution of `(A, s)` has at
least `K ≥ 1` columns (soundness of the reduction, a hypothesis), `K ≤ M` and
`16 Q ≤ K D`, then every block-query adversary that makes `Q` queries
distinguishes the puzzles hiding the shares of `0` from those hiding the shares
of `1` with advantage below `2^{-K}`. -/
theorem scheme_security_rom [Fintype α] [Nonempty α] {ℓ : ℕ} (A : Fin M → Vec ℓ) (s : Vec ℓ)
    (hs0 : s ≠ 0) {K : ℕ} (hsound : ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s → K ≤ S.card)
    (Adv : OracleAdv M D α) (Q : ℕ)
    (hK : 0 < K) (hKM : K ≤ M) (hD : 0 < D) (hQ : 16 * Q ≤ K * D) :
    |romProb (shareDist A s hs0 0) (fun y z H => Adv.output H y z Q = true) -
        romProb (shareDist A s hs0 1) (fun y z H => Adv.output H y z Q = true)| <
      (1 / 2 : ℝ) ^ K :=
  lemma_3_11_rom_sameMarginal Adv Q K _ _
    (fun U hU => shareDist_sameMarginal A s hs0 hsound U hU) hK hKM hD hQ

end MerkleWE
