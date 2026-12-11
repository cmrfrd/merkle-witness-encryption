import MerkleWE.Theorem41
import MerkleWE.ClaimB3
import MerkleWE.Lemma311ROM

/-!
# Theorem 4.1, security (in the guessing-game model)

This file combines the concrete parameters of Theorem 4.1
(`MerkleWE.Theorem41`) with Claim B.3 and its application to the shares of
Construction 4.2 (`MerkleWE.ClaimB3`):

* `theorem_4_1_security`: for valid parameters and `ε = num/den ∈ (0, 1)` whose
  certificate `T^{2−ε} ≤ KD/16` holds, a guesser that makes `⌊T^{2−ε}⌋` distinct
  guesses distinguishes the shares of `0` and `1` with advantage below
  `2^{-K}`, provided every solution of `(A, s)` has at least `K` columns.
* `theorem_4_1_security_rom`: the same bound for an oracle adversary in the
  random-oracle model, which makes `⌊T^{2−ε}⌋` block queries, repeats allowed
  (Claim B.2, `MerkleWE.ClaimB2`, composed with Claim B.3).

## The boundary of what is proved

* **The adversary.** `theorem_4_1_security` is stated in the guessing game of
  Definition B.1. `theorem_4_1_security_rom` is stated for an oracle adversary
  in the random-oracle model, via Claim B.2 (formalized in `MerkleWE.ClaimB2`).
  The remaining modelling choices are those of `MerkleWE.ClaimB2` and
  `MerkleWE.Lemma311ROM`: the oracle is queried at block granularity (a point
  query is a projection of a block query), queries outside the puzzles' blocks
  are part of the adversary's coins, and a randomized adversary is a mixture of
  deterministic ones. Repeated queries are allowed (`MerkleWE.claim_b3_rep`).
* **Soundness of the reduction is a hypothesis here, and is discharged
  elsewhere.** The theorems below take `hsound` ("every solution of `(A, s)`
  has at least `K` columns") so that they apply to any reduction. For the gap
  reduction (Lemma 3.16), `hsound` is proved in the section
  `MerkleWE.Lemma316` (`MerkleWE.Lemma316.lemma_3_16_soundness`), and
  `MerkleWE.Lemma316.theorem_4_1_security_rom_gap` is the version of
  `theorem_4_1_security_rom` with no soundness hypothesis. For the
  implementation's one-hot gadget the corresponding fact is
  `MerkleWE.unsat_solution_card`, with its own threshold `n + 2g + 2` in place
  of `K`.
* **Parameters.** `T`, `K`, `D` and the budget are the concrete numbers of
  `MerkleWE.Theorem41`, and `T^{2−ε} ≤ KD/16` is taken from the checkable
  certificate, not from the asymptotic argument of §4.4.
-/

namespace MerkleWE

open Inputs

/-- **Theorem 4.1, security (guessing-game model).** Let `p` be valid
parameters and `ε = num/den ∈ (0, 1)` such that the certificate for
`T^{2−ε} ≤ KD/16` holds. Let `(A, s)` have `M` columns and target `s ≠ 0`, and
assume every solution has at least `K` columns (Lemma 3.16's soundness on an
unsatisfiable circuit, assumed here). Then every deterministic guesser that
makes `Q = ⌊T^{2−ε}⌋` guesses, never repeating one, has advantage below
`2^{-K}` in distinguishing the shares of `0` from the shares of `1`.

The adversary is a guesser in the game of Definition B.1; the version for an
oracle adversary, through Claim B.2, is `theorem_4_1_security_rom`. -/
theorem theorem_4_1_security (p : Inputs) (hp : p.Valid) {num den : ℕ}
    (hε : 0 < num ∧ num < den) (hcert : p.certificate num den = true) {ℓ : ℕ}
    (A : Fin p.M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0)
    (hsound : ∀ S : Finset (Fin p.M), ∑ i ∈ S, A i = s → p.K ≤ S.card)
    (σ : Strategy p.M p.D) (out : List (Option Bool) → Bool)
    (hnorep : ∀ y z, ∀ t₁ < p.queries num den, ∀ t₂ < p.queries num den,
      guessAt σ y z t₁ = guessAt σ y z t₂ → t₁ = t₂) :
    |gameProb (shareDist A s hs0 0) (fun y z => out (history σ y z (p.queries num den)) = true) -
        gameProb (shareDist A s hs0 1)
          (fun y z => out (history σ y z (p.queries num den)) = true)| <
      (1 / 2 : ℝ) ^ p.K :=
  scheme_security A s hs0 hsound σ out (p.queries num den) hnorep p.K_pos (p.K_le_M hp) p.D_pos
    (p.query_bound_of_certificate hp hcert (by omega) (by omega))

/-- **Theorem 4.1, security (random-oracle model).** Under the hypotheses of
`theorem_4_1_security`, every deterministic oracle adversary that makes
`Q = ⌊T^{2−ε}⌋` block queries (repeats allowed) distinguishes the
ciphertext puzzles of `0` from those of `1` with advantage below `2^{-K}`. The
probabilities are over the shares, the keys and a uniform random oracle.

Claim B.2 is formalized (`MerkleWE.claim_b2`) at block granularity; queries
outside the puzzles' blocks are part of the adversary's coins. The gap
reduction's soundness (Lemma 3.16) is the hypothesis `hsound`, which
`MerkleWE.Lemma316.theorem_4_1_security_rom_gap` discharges. -/
theorem theorem_4_1_security_rom (p : Inputs) (hp : p.Valid) {num den : ℕ}
    (hε : 0 < num ∧ num < den) (hcert : p.certificate num den = true) {ℓ : ℕ}
    (A : Fin p.M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0)
    (hsound : ∀ S : Finset (Fin p.M), ∑ i ∈ S, A i = s → p.K ≤ S.card)
    {α : Type*} [Fintype α] [Nonempty α] (Adv : OracleAdv p.M p.D α) :
    |romProb (shareDist A s hs0 0)
        (fun y z H => Adv.output H y z (p.queries num den) = true) -
      romProb (shareDist A s hs0 1)
        (fun y z H => Adv.output H y z (p.queries num den) = true)| < (1 / 2 : ℝ) ^ p.K :=
  scheme_security_rom A s hs0 hsound Adv _ p.K_pos (p.K_le_M hp) p.D_pos
    (p.query_bound_of_certificate hp hcert (by omega) (by omega))

end MerkleWE
