import MerkleWE.ClaimB3

/-!
# Claim B.2: from oracle queries to guesses (Appendix B.1)

This file formalizes the experiment of Lemma 3.11 in the random-oracle model
and proves Claim B.2: every oracle adversary `A` is simulated, with the same
output and the same set of solved puzzles, by a guesser `B` in the guessing
game of Definition B.1, where `B` uses its own random coins.

## The oracle model

* **Blocks.** For a puzzle index `i` and key `z`, the `h + 1` oracle points
  that matter, `H(0, i, z, j)` for `j ∈ [h]` and `H(1, i, z, 0)`, are grouped
  into one *block* `H i z : α × Bool`. The `Bool` is the low bit of
  `H(1, i, z, 0)` (the bit that masks the hidden bit); `α` holds the `h` check
  hashes and the other `λ − 1` bits of the mask. The faithful instance is
  `α = Fin (2^{hλ + λ − 1})`; the results hold for any finite `α`.
* **Puzzles.** `Puz.Gen` with key `zᵢ` and bit `yᵢ` outputs the block of
  `(i, zᵢ)` with the low bit XORed with `yᵢ` (`puzzles`, `maskBit`): the check
  hashes `t_{i,j}` and `c = H(1, i, zᵢ, 0) ⊕ pad(yᵢ)`.
* **Adversaries** (`OracleAdv`). The adversary sees the puzzles, queries blocks
  `(i, k)` adaptively (`next`), and outputs a bit (`out`). A query to a single
  oracle point of a block is a projection of the block query, so an adversary
  that queries points is simulated by one that queries blocks with at most as
  many queries, the same output, and the same solved set `U` (the puzzles `i`
  for which it queries a point of the block `(i, zᵢ)`). Queries outside the
  domain points of the puzzles are answered by independent uniform strings that
  are independent of `(y, z)` and of the blocks; they are part of the
  adversary's random coins, and a randomized adversary is a mixture of
  deterministic ones. A query sequence in which some rounds make no domain query
  is modelled by an adversary that makes fewer queries. Repeated queries are
  allowed (Lemma 3.11 is proved without a no-repeat hypothesis,
  `MerkleWE.Lemma311ROM`).
* `romProb μ P`: the probability of `P y z H` for `y ← μ`, uniform keys `z`,
  and a uniform oracle `H`.

## Claim B.2

`claim_b2`: for every oracle adversary `A` there are guessers `B ω` and outputs
`outB ω`, indexed by coins `ω` (fake puzzles and the answers to wrong guesses),
such that for every distribution of the hidden bits and every event `F` of
(output, solved set), the probability of `F` in the oracle experiment equals
its probability in the guessing game with uniform coins. If `A` never repeats a
query, `B` never repeats a guess.

The proof follows Appendix B.1: `B ω` runs `A` on the fake puzzles `ω.1` and
answers each query `(i, k)` with `maskBit yᵢ (ω.1 i)` if the guess `(i, k)` is
correct and with `ω.2 i k` otherwise (`guesser`). The view of `A` inside `B ω`
is its view under the oracle `simOracle y z ω` (`simView_history`), and
`ω ↦ (simOracle y z ω, (ω.2 i (zᵢ))ᵢ)` is a bijection
(`simEquiv`), so a uniform `ω` gives a uniform oracle.
-/

namespace MerkleWE

open Finset

open scoped Classical

variable {M D : ℕ} {α : Type*}

/-! ### The oracle experiment -/

/-- A block of oracle answers: the check hashes and high mask bits (`α`) and
the low mask bit. -/
abbrev Ans (α : Type*) := α × Bool

/-- A random oracle, restricted to the blocks `(i, z)` of the puzzles. -/
abbrev Oracle (M D : ℕ) (α : Type*) := Fin M → Fin D → Ans α

/-- XOR the low bit of a block with `b` (`c = H(1, i, z, 0) ⊕ pad(b)`). -/
def maskBit (b : Bool) (a : Ans α) : Ans α := (a.1, xor a.2 b)

/-- Definition 3.9 (masking twice is the identity). -/
@[simp] theorem maskBit_maskBit (b : Bool) (a : Ans α) : maskBit b (maskBit b a) = a := by
  simp [maskBit]

/-- The puzzles `P_i = Puz.Gen^H(i, yᵢ)` with keys `z` (Definition 3.9). -/
def puzzles (H : Oracle M D α) (y : Fin M → Bool) (z : Fin M → Fin D) : Fin M → Ans α :=
  fun i => maskBit (y i) (H i (z i))

/-- A deterministic oracle adversary: the next block query and the output, as
functions of the puzzles and the answers received so far. -/
structure OracleAdv (M D : ℕ) (α : Type*) where
  /-- The next query `(i, k)`. -/
  next : (Fin M → Ans α) → List (Ans α) → Fin M × Fin D
  /-- The output bit. -/
  out : (Fin M → Ans α) → List (Ans α) → Bool

namespace OracleAdv

/-- The answers received by `A` in the first `t` queries. -/
def view (A : OracleAdv M D α) (H : Oracle M D α) (y : Fin M → Bool) (z : Fin M → Fin D) :
    ℕ → List (Ans α)
  | 0 => []
  | t + 1 =>
    view A H y z t ++ [H (A.next (puzzles H y z) (view A H y z t)).1
      (A.next (puzzles H y z) (view A H y z t)).2]

/-- The query made in round `t`. -/
def queryAt (A : OracleAdv M D α) (H : Oracle M D α) (y : Fin M → Bool) (z : Fin M → Fin D)
    (t : ℕ) : Fin M × Fin D :=
  A.next (puzzles H y z) (A.view H y z t)

/-- The output of `A` after `Q` queries. -/
def output (A : OracleAdv M D α) (H : Oracle M D α) (y : Fin M → Bool) (z : Fin M → Fin D)
    (Q : ℕ) : Bool :=
  A.out (puzzles H y z) (A.view H y z Q)

/-- The set `U` of puzzles that `A` solves in the first `Q` queries (Lemma 3.11):
the puzzles `i` whose block `(i, zᵢ)` it queries. -/
def solvedSet (A : OracleAdv M D α) (H : Oracle M D α) (y : Fin M → Bool) (z : Fin M → Fin D)
    (Q : ℕ) : Finset (Fin M) :=
  ((range Q).filter fun t => z (A.queryAt H y z t).1 = (A.queryAt H y z t).2).image
    fun t => (A.queryAt H y z t).1

/-- `A` never repeats a query in its first `Q` rounds. -/
def NoRepeat (A : OracleAdv M D α) (Q : ℕ) : Prop :=
  ∀ (H : Oracle M D α) y z, ∀ s < Q, ∀ t < Q, A.queryAt H y z s = A.queryAt H y z t → s = t

end OracleAdv

/-- The coins of the simulating guesser: fake puzzles, and the answers to wrong
guesses (Appendix B.1: "`B` samples `t_{i,1}, …, t_{i,h}, c_i`"). -/
abbrev Coins (M D : ℕ) (α : Type*) := (Fin M → Ans α) × Oracle M D α

/-- `Pr[P y z ω]` for `y ← μ`, uniform keys `z` and uniform coins `ω ∈ Ω`. -/
noncomputable def coinProb {Ω : Type*} [Fintype Ω] (μ : Dist M)
    (P : (Fin M → Bool) → (Fin M → Fin D) → Ω → Prop) : ℝ :=
  (∑ ω, gameProb μ (fun y z => P y z ω)) / Fintype.card Ω

/-- `Pr[P y z H]` in the experiment of Lemma 3.11: `y ← μ`, uniform keys `z`,
and a uniform random oracle `H`. -/
noncomputable abbrev romProb [Fintype α] (μ : Dist M)
    (P : (Fin M → Bool) → (Fin M → Fin D) → Oracle M D α → Prop) : ℝ :=
  coinProb μ P

/-! ### The simulation -/

namespace OracleAdv

variable (A : OracleAdv M D α)

/-- One step of the simulated view: the answer to a correct guess with bit `b`
becomes the block `maskBit b` of the fake puzzle; `⊥` becomes the coin
`ω.2 i k`. -/
def simStep (ω : Coins M D α) (v : List (Ans α)) (a : Option Bool) : List (Ans α) :=
  v ++ [match a with
    | some b => maskBit b (ω.1 (A.next ω.1 v).1)
    | none => ω.2 (A.next ω.1 v).1 (A.next ω.1 v).2]

/-- The view of `A` simulated from the answers of the guessing game. -/
def simView (ω : Coins M D α) (π : List (Option Bool)) : List (Ans α) :=
  π.foldl (A.simStep ω) []

/-- **Appendix B.1, the algorithm `B`.** The guesser runs `A` on the fake
puzzles `ω.1` and turns each query into a guess. -/
def guesser (ω : Coins M D α) : Strategy M D := fun π => A.next ω.1 (A.simView ω π)

/-- The output of the guesser: the output of the simulated `A`. -/
def guesserOut (ω : Coins M D α) : List (Option Bool) → Bool :=
  fun π => A.out ω.1 (A.simView ω π)

end OracleAdv

/-- The oracle that the simulation presents to `A`: the block `(i, zᵢ)` is the
fake puzzle unmasked with `yᵢ`, and every other block is a coin. -/
def simOracle (y : Fin M → Bool) (z : Fin M → Fin D) (ω : Coins M D α) : Oracle M D α :=
  fun i k => if k = z i then maskBit (y i) (ω.1 i) else ω.2 i k

/-- Appendix B.1: under `simOracle`, the puzzles are the fake puzzles. -/
theorem puzzles_simOracle (y : Fin M → Bool) (z : Fin M → Fin D) (ω : Coins M D α) :
    puzzles (simOracle y z ω) y z = ω.1 := by
  funext i
  simp [puzzles, simOracle]

namespace OracleAdv

variable (A : OracleAdv M D α)

/-- **Appendix B.1 (the view of `A` inside `B`).** The view simulated from the
guessing-game history is the view of `A` under the oracle `simOracle y z ω`. -/
theorem simView_history (ω : Coins M D α) (y : Fin M → Bool) (z : Fin M → Fin D) (t : ℕ) :
    A.simView ω (history (A.guesser ω) y z t) = A.view (simOracle y z ω) y z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hg : A.guesser ω (history (A.guesser ω) y z t) =
        A.next ω.1 (A.view (simOracle y z ω) y z t) := by
      rw [← ih]; rfl
    simp only [history, view]
    rw [simView, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change A.simStep ω (A.simView ω (history (A.guesser ω) y z t))
      (answer y z (A.guesser ω (history (A.guesser ω) y z t))) = _
    rw [hg, ih, puzzles_simOracle]
    unfold simStep
    congr 2
    generalize A.next ω.1 (A.view (simOracle y z ω) y z t) = q
    unfold answer simOracle
    by_cases hc : z q.1 = q.2
    · rw [if_pos hc, if_pos hc.symm]
    · rw [if_neg hc, if_neg (Ne.symm hc)]

/-- Appendix B.1: `B` makes the guess `(i, k)` exactly when `A` queries the
block `(i, k)` under the simulated oracle. -/
theorem guessAt_guesser (ω : Coins M D α) (y : Fin M → Bool) (z : Fin M → Fin D) (t : ℕ) :
    guessAt (A.guesser ω) y z t = A.queryAt (simOracle y z ω) y z t := by
  unfold guessAt queryAt
  rw [puzzles_simOracle]
  exact congrArg (A.next ω.1) (A.simView_history ω y z t)

/-- Appendix B.1: "`A` solves puzzle `i` iff `B` makes the guess `(i, zᵢ)`". -/
theorem solved_guesser (ω : Coins M D α) (y : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ) :
    solved (A.guesser ω) y z Q = A.solvedSet (simOracle y z ω) y z Q := by
  unfold solved solvedSet
  simp only [A.guessAt_guesser]

/-- Appendix B.1: `B` outputs what `A` outputs under the simulated oracle. -/
theorem guesserOut_history (ω : Coins M D α) (y : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ) :
    A.guesserOut ω (history (A.guesser ω) y z Q) = A.output (simOracle y z ω) y z Q := by
  unfold guesserOut output
  rw [A.simView_history, puzzles_simOracle]

/-- Appendix B.1: "`B` … never makes the same guess twice" if `A` never repeats
a query. -/
theorem guesser_noRepeat {Q : ℕ} (hA : A.NoRepeat Q) :
    ∀ (ω : Coins M D α) y z, ∀ s < Q, ∀ t < Q,
      guessAt (A.guesser ω) y z s = guessAt (A.guesser ω) y z t → s = t := by
  intro ω y z s hs t ht h
  rw [A.guessAt_guesser, A.guessAt_guesser] at h
  exact hA _ y z s hs t ht h

end OracleAdv

/-! ### Uniform coins give a uniform oracle -/

/-- **Appendix B.1 (the simulated oracle is uniform).** For fixed `y` and `z`,
`ω ↦ (simOracle y z ω, (ω.2 i (zᵢ))ᵢ)` is a bijection between the coins and
pairs (oracle, unused coins). -/
def simEquiv (y : Fin M → Bool) (z : Fin M → Fin D) :
    Coins M D α ≃ Oracle M D α × (Fin M → Ans α) where
  toFun ω := (simOracle y z ω, fun i => ω.2 i (z i))
  invFun p := (fun i => maskBit (y i) (p.1 i (z i)), fun i k => if k = z i then p.2 i else p.1 i k)
  left_inv ω := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun k => ?_)
    · simp [simOracle]
    · by_cases hk : k = z i
      · subst hk; simp
      · simp [simOracle, hk]
  right_inv p := by
    refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => ?_)
    · by_cases hk : k = z i
      · subst hk; simp [simOracle]
      · simp [simOracle, hk]
    · simp

/-- Appendix B.1 (counting form): for every event `E` of the oracle, the coins
whose simulated oracle satisfies `E` number `#{H | E H}` times the number of
unused coins. -/
theorem card_simOracle [Fintype α] (E : Oracle M D α → Prop) (y : Fin M → Bool) (z : Fin M → Fin D) :
    (univ.filter fun ω : Coins M D α => E (simOracle y z ω)).card =
      (univ.filter fun H : Oracle M D α => E H).card * Fintype.card (Fin M → Ans α) := by
  rw [← card_univ (α := Fin M → Ans α), ← card_product]
  apply card_equiv (simEquiv y z)
  intro ω
  simp [simEquiv]

/-- Appendix B.1 (bookkeeping): `Pr[P]` with coins as a count over keys and
coins. -/
theorem coinProb_eq_count {Ω : Type*} [Fintype Ω] (μ : Dist M)
    (P : (Fin M → Bool) → (Fin M → Fin D) → Ω → Prop) :
    coinProb μ P = (∑ y, μ.w y * ∑ z, ((univ.filter fun ω => P y z ω).card : ℝ)) /
      ((D : ℝ) ^ M * Fintype.card Ω) := by
  have hswap : ∀ y, ∑ ω : Ω, (univ.filter fun z => P y z ω).card =
      ∑ z, (univ.filter fun ω => P y z ω).card := by
    intro y
    simp only [card_filter]
    exact sum_comm
  simp only [coinProb, gameProb]
  calc (∑ ω : Ω, ∑ y, μ.w y * ((univ.filter fun z => P y z ω).card : ℝ) / (D : ℝ) ^ M) /
        Fintype.card Ω
      = (∑ y, ∑ ω : Ω, μ.w y * ((univ.filter fun z => P y z ω).card : ℝ) / (D : ℝ) ^ M) /
          Fintype.card Ω := by rw [sum_comm]
    _ = ((∑ y, μ.w y * ∑ z, ((univ.filter fun ω => P y z ω).card : ℝ)) / (D : ℝ) ^ M) /
          Fintype.card Ω := by
        congr 1
        rw [sum_div]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_div, ← mul_sum]
        congr 2
        exact_mod_cast hswap y
    _ = _ := by rw [div_div]

/-- Appendix B.1 (bookkeeping): probabilities agree when the coin counts agree
up to a constant factor `c` that also relates the numbers of coins. -/
theorem coinProb_transfer {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : Dist M)
    (P : (Fin M → Bool) → (Fin M → Fin D) → Ω → Prop)
    (P' : (Fin M → Bool) → (Fin M → Fin D) → Ω' → Prop) (c : ℕ) (hc : 0 < c)
    (hcard : Fintype.card Ω' = Fintype.card Ω * c)
    (h : ∀ y z, (univ.filter fun ω' => P' y z ω').card = (univ.filter fun ω => P y z ω).card * c) :
    coinProb μ P = coinProb μ P' := by
  rw [coinProb_eq_count, coinProb_eq_count, hcard]
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  simp only [h]
  push_cast
  simp only [← sum_mul, ← mul_assoc]
  rw [mul_div_mul_right _ _ hcr.ne']

/-- **Claim B.2 (from queries to guesses).** For every oracle adversary `A`
there are guessers `B ω` with outputs `outB ω`, indexed by uniform coins `ω`,
such that for every distribution `μ` of the hidden bits and every event `F` of
(output, solved set), `F` has the same probability for `A` in the experiment of
Lemma 3.11 as for `B` in the guessing game. If `A` never repeats a query, `B`
never repeats a guess. -/
theorem claim_b2 [Fintype α] [Nonempty α] (A : OracleAdv M D α) (Q : ℕ) :
    ∃ (B : Coins M D α → Strategy M D) (outB : Coins M D α → List (Option Bool) → Bool),
      (A.NoRepeat Q →
        ∀ ω y z, ∀ s < Q, ∀ t < Q, guessAt (B ω) y z s = guessAt (B ω) y z t → s = t) ∧
      ∀ (μ : Dist M) (F : Bool → Finset (Fin M) → Prop),
        romProb μ (fun y z H => F (A.output H y z Q) (A.solvedSet H y z Q)) =
          coinProb μ (fun y z ω => F (outB ω (history (B ω) y z Q)) (solved (B ω) y z Q)) := by
  refine ⟨A.guesser, A.guesserOut, A.guesser_noRepeat, fun μ F => ?_⟩
  apply coinProb_transfer μ _ _ (Fintype.card (Fin M → Ans α)) Fintype.card_pos
  · rw [Fintype.card_prod, mul_comm]
  · intro y z
    rw [← card_simOracle (fun H => F (A.output H y z Q) (A.solvedSet H y z Q)) y z]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, A.guesserOut_history, A.solved_guesser]

end MerkleWE
