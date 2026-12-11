import MerkleWE.Guessing
import MerkleWE.Construction

/-!
# Claim B.3: guesses reveal only the solved bits (Appendix B.2)

This file proves Claim B.3 in full for deterministic adaptive guessers, and
applies it to the shares of Construction 4.2.

## Setting (Definition B.1, Appendix B.2)

* `Dist M`: a probability distribution on the hidden bits `y ∈ {0,1}^M` (the
  distributions `𝒴₀`, `𝒴₁`). Keys `z ∈ [D]^M` are uniform and independent of
  `y`, and `gameProb μ P` is `Pr[P y z]` for `y ← μ` and uniform `z`.
* The guesser is a deterministic strategy `σ` (Guessing.lean): "fix the random
  coins of `B`; it suffices to prove the claim for every choice of the coins".
  Its view after `Q` rounds is the answer history `history σ y z Q`, and it
  outputs `out (history σ y z Q)`.
* `solved σ y z Q`: the set `U` of puzzles that the guesser solves (the puzzles
  of its correct guesses among the first `Q`).
* `SameMarginal μ₀ μ₁ U`: `𝒴₀` and `𝒴₁` have the same marginal on `U`.

## The proof (following Appendix B.2)

1. History prefixes (`history_take`, `history_eq_of_eq`).
2. `history_congr` (Eq. (3)): the history depends on `y` only through the bits
   of the solved puzzles. Conversely (`agree_of_history_eq`) equal histories
   force `y` to agree on the solved puzzles. Hence, for fixed keys `z`, the
   bit vectors that produce a given history `π` form the cylinder
   `{y : y_i = α_i for i ∈ U(π)}` (`fiber_eq_cylinder`).
3. `sum_eq_of_sameMarginal` (Eq. (4)): an event that depends only on the
   history and lies outside `Rev` (histories whose solved set has different
   marginals) has the same probability for `𝒴₀` and `𝒴₁`.
4. `adv_le_rev`: `|Pr₀[out] − Pr₁[out]| ≤ Pr_b[Rev]` for both `b`.
5. `tail_le` ("`K` correct guesses"): `Pr_b[|U| ≥ K] ≤ C(Q,K) D^{-K}`, from
   `guessing_tail_adaptive`.
6. `claim_b3`: Claim B.3.

## Application to Construction 4.2

* `shareDist A s hs0 b`: the distribution of the shares `yᵢ = ⟨u, aᵢ⟩` for a
  uniform `u` with `⟨u, s⟩ = b` (Definition 3.12).
* `shareDist_sameMarginal`: if every solution of `(A, s)` has at least `K`
  columns, the two share distributions have the same marginal on every set of
  fewer than `K` puzzles (Lemma 3.13, §4.4).
* `scheme_security`: with `16 Q ≤ K D`, every deterministic guesser that makes
  `Q` distinct guesses has advantage below `2^{-K}` (Lemma 3.11 and §4.4, in
  the guessing-game model; `MerkleWE.scheme_security_rom` is the
  random-oracle version).

## Scope

This is the guessing-game model of Definition B.1. Claim B.2 (simulating an
oracle adversary by a guesser with the same output and solved set) is
formalized in `MerkleWE.ClaimB2`, and the composition (Lemma 3.11 in the
random-oracle model) is in `MerkleWE.Lemma311ROM`. The no-repeat hypothesis
of `claim_b3` is used only by `tail_le`; `MerkleWE.claim_b3_rep` proves the
claim for guessers that repeat guesses. A randomized guesser is a mixture of
deterministic ones, and the bounds hold for each.
-/

namespace MerkleWE

open Finset Matrix

open scoped Classical

variable {M D : ℕ}

/-! ### Distributions and probabilities -/

/-- A probability distribution on the hidden bits `y ∈ {0,1}^M`. -/
structure Dist (M : ℕ) where
  /-- The probability of each bit vector. -/
  w : (Fin M → Bool) → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ y, 0 ≤ w y
  /-- Probabilities sum to one. -/
  sum_one : ∑ y, w y = 1

/-- `Pr[P y z]` for `y ← μ` and independent uniform keys `z ∈ [D]^M`. -/
noncomputable def gameProb (μ : Dist M) (P : (Fin M → Bool) → (Fin M → Fin D) → Prop) : ℝ :=
  ∑ y, μ.w y * ((univ.filter fun z => P y z).card : ℝ) / (D : ℝ) ^ M

/-- `μ₀` and `μ₁` have the same marginal on the coordinates `U`. -/
def SameMarginal (μ₀ μ₁ : Dist M) (U : Finset (Fin M)) : Prop :=
  ∀ p : Fin M → Bool,
    ∑ y with ∀ i ∈ U, y i = p i, μ₀.w y = ∑ y with ∀ i ∈ U, y i = p i, μ₁.w y

/-- The set `U` of puzzles solved in the first `Q` rounds: the puzzles of the
correct guesses. -/
def solved (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ) : Finset (Fin M) :=
  ((range Q).filter fun t => z (guessAt σ y z t).1 = (guessAt σ y z t).2).image
    fun t => (guessAt σ y z t).1

/-! ### Elementary facts about `gameProb` -/

/-- Appendix B.2 (probability bookkeeping): probabilities are nonnegative. -/
theorem gameProb_nonneg (μ : Dist M) (P : (Fin M → Bool) → (Fin M → Fin D) → Prop) :
    0 ≤ gameProb μ P :=
  sum_nonneg fun y _ => div_nonneg (mul_nonneg (μ.nonneg y) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- Appendix B.2 (probability bookkeeping): a larger event has larger
probability. -/
theorem gameProb_mono (μ : Dist M) {P P' : (Fin M → Bool) → (Fin M → Fin D) → Prop}
    (h : ∀ y z, P y z → P' y z) : gameProb μ P ≤ gameProb μ P' := by
  refine sum_le_sum fun y _ => ?_
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg y)
  exact_mod_cast card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact h y z hz

/-- Appendix B.2 (probability bookkeeping): an event that never happens has
probability zero. -/
theorem gameProb_eq_zero (μ : Dist M) {P : (Fin M → Bool) → (Fin M → Fin D) → Prop}
    (h : ∀ y z, ¬P y z) : gameProb μ P = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have : (univ.filter fun z => P y z) = ∅ := filter_false_of_mem fun z _ => h y z
  rw [this, card_empty, Nat.cast_zero, mul_zero, zero_div]

/-- Appendix B.2 (probability bookkeeping): `Pr[P] = Pr[P ∧ R] + Pr[P ∧ ¬R]`. -/
theorem gameProb_split (μ : Dist M) (P R : (Fin M → Bool) → (Fin M → Fin D) → Prop) :
    gameProb μ P = gameProb μ (fun y z => P y z ∧ R y z) + gameProb μ (fun y z => P y z ∧ ¬R y z) := by
  unfold gameProb
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_div, ← mul_add, ← Nat.cast_add, ← card_union_of_disjoint]
  · congr 4
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  · rw [disjoint_left]
    intro z h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2 h1.2

/-- Appendix B.2 (probability bookkeeping): the union bound. -/
theorem gameProb_le_add (μ : Dist M) {P P₁ P₂ : (Fin M → Bool) → (Fin M → Fin D) → Prop}
    (h : ∀ y z, P y z → P₁ y z ∨ P₂ y z) :
    gameProb μ P ≤ gameProb μ P₁ + gameProb μ P₂ := by
  unfold gameProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← add_div, ← mul_add]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg y)
  rw [← Nat.cast_add]
  exact_mod_cast (card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢; exact h y z hz).trans
      (card_union_le _ _)

/-- Appendix B.2 (probability bookkeeping): the sure event has probability one. -/
theorem gameProb_true (μ : Dist M) (hD : 0 < D) :
    gameProb μ (fun (_ : Fin M → Bool) (_ : Fin M → Fin D) => True) = 1 := by
  have hDM : (D : ℝ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
  calc gameProb μ (fun (_ : Fin M → Bool) (_ : Fin M → Fin D) => True) = ∑ y, μ.w y := by
        have key : ∀ F : Finset (Fin M → Fin D), (∀ z, z ∈ F) → (F.card : ℝ) = (D : ℝ) ^ M := by
          intro F hF
          rw [eq_univ_of_forall hF, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          push_cast
          rfl
        unfold gameProb
        refine sum_congr rfl fun y _ => ?_
        rw [key]
        · field_simp
        · intro z
          simp
    _ = 1 := μ.sum_one

/-- Appendix B.2 (probability bookkeeping): `Pr[P]` as a sum over keys first. -/
theorem gameProb_eq_sum (μ : Dist M) (P : (Fin M → Bool) → (Fin M → Fin D) → Prop) :
    gameProb μ P = (∑ z, ∑ y with P y z, μ.w y) / (D : ℝ) ^ M := by
  unfold gameProb
  rw [← sum_div]
  congr 1
  calc ∑ y, μ.w y * ((univ.filter fun z => P y z).card : ℝ)
      = ∑ y, ∑ z, if P y z then μ.w y else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ z, ∑ y, if P y z then μ.w y else 0 := sum_comm
    _ = ∑ z, ∑ y with P y z, μ.w y := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_filter]

/-! ### Histories -/

section Histories

variable (σ : Strategy M D)

/-- Appendix B.2 (histories): after `t` rounds the history has `t` answers. -/
theorem history_length (y : Fin M → Bool) (z : Fin M → Fin D) (t : ℕ) :
    (history σ y z t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

/-- Appendix B.2 (histories): the history after `t ≤ Q` rounds is a prefix of
the history after `Q` rounds. -/
theorem history_take (y : Fin M → Bool) (z : Fin M → Fin D) {t Q : ℕ} (h : t ≤ Q) :
    (history σ y z Q).take t = history σ y z t := by
  induction Q with
  | zero =>
    obtain rfl : t = 0 := by omega
    rfl
  | succ Q ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [history, List.take_append_of_le_length (by rw [history_length]; omega), ih (by omega)]
    · exact List.take_of_length_le (by rw [history_length])

variable {σ}

/-- Appendix B.2 (histories): equal histories after `Q` rounds are equal after
every `t ≤ Q` rounds. -/
theorem history_eq_of_eq {y y' : Fin M → Bool} {z : Fin M → Fin D} {Q : ℕ}
    (h : history σ y z Q = history σ y' z Q) {t : ℕ} (ht : t ≤ Q) :
    history σ y z t = history σ y' z t := by
  rw [← history_take σ y z ht, ← history_take σ y' z ht, h]

/-- Appendix B.2 (histories): equal histories make the same guesses. -/
theorem guessAt_eq_of_history_eq {y y' : Fin M → Bool} {z : Fin M → Fin D} {Q : ℕ}
    (h : history σ y z Q = history σ y' z Q) {t : ℕ} (ht : t ≤ Q) :
    guessAt σ y z t = guessAt σ y' z t := by
  unfold guessAt
  rw [history_eq_of_eq h ht]

/-- Appendix B.2 (histories): equal histories solve the same puzzles, so the
solved set `U(π)` is a function of the history `π`. -/
theorem solved_eq_of_history_eq {y y' : Fin M → Bool} {z : Fin M → Fin D} {Q : ℕ}
    (h : history σ y z Q = history σ y' z Q) : solved σ y z Q = solved σ y' z Q := by
  ext i
  simp only [solved, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
    have hg := guessAt_eq_of_history_eq h ht.le
    exact ⟨t, ⟨ht, by rw [← hg]; exact hc⟩, by rw [hg]⟩
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
    have hg := guessAt_eq_of_history_eq h ht.le
    exact ⟨t, ⟨ht, by rw [hg]; exact hc⟩, by rw [hg]⟩

/-- **Appendix B.2, Eq. (3).** The history depends on the hidden bits only
through the bits of the solved puzzles: if `y` and `y'` agree on
`U = solved σ y z Q`, the game follows the same history for both. -/
theorem history_congr (y y' : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ)
    (hagree : ∀ i ∈ solved σ y z Q, y i = y' i) : history σ y z Q = history σ y' z Q := by
  suffices h : ∀ t ≤ Q, history σ y z t = history σ y' z t from h Q le_rfl
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    rw [history, history, ← ih']
    congr 2
    unfold answer
    split_ifs with hc
    · congr 1
      apply hagree
      simp only [solved, mem_image, mem_filter, mem_range]
      exact ⟨t, ⟨by omega, hc⟩, rfl⟩
    · rfl

/-- **Appendix B.2, Eq. (3), converse.** If the game follows the same history
for `y` and `y'`, they agree on the solved puzzles (the answers to the correct
guesses are their bits). -/
theorem agree_of_history_eq {y y' : Fin M → Bool} {z : Fin M → Fin D} {Q : ℕ}
    (h : history σ y z Q = history σ y' z Q) : ∀ i ∈ solved σ y z Q, y i = y' i := by
  intro i hi
  simp only [solved, mem_image, mem_filter, mem_range] at hi
  obtain ⟨t, ⟨ht, hc⟩, rfl⟩ := hi
  have h1 := history_eq_of_eq h (Nat.succ_le_of_lt ht)
  have h0 := history_eq_of_eq h ht.le
  rw [history, history, h0] at h1
  have h2 := List.append_cancel_left h1
  have hc' : z (σ (history σ y' z t)).1 = (σ (history σ y' z t)).2 := by
    rw [← h0]; exact hc
  simp only [List.cons.injEq, and_true, answer, if_pos hc'] at h2
  show y (σ (history σ y z t)).1 = y' (σ (history σ y z t)).1
  rw [h0]
  exact Option.some_injective _ h2

/-- **Appendix B.2 (`Pr_b[π] = 𝒴_b(E(π)) ζ(π)`, the `y` part).** For fixed
keys, the bit vectors that follow the same history as `y₀` are exactly those
that agree with `y₀` on the puzzles it solves. -/
theorem fiber_eq_cylinder (y₀ : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ) :
    (univ.filter fun y => history σ y z Q = history σ y₀ z Q) =
      univ.filter fun y => ∀ i ∈ solved σ y₀ z Q, y i = y₀ i := by
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    exact (agree_of_history_eq h.symm i hi).symm
  · intro h
    exact (history_congr y₀ y z Q fun i hi => (h i hi).symm).symm

end Histories

/-! ### Histories that reveal nothing -/

/-- **Appendix B.2, Eq. (4), for fixed keys.** Let `Φ` be an event that
depends only on the history, and on which the solved set always has the same
marginal under `μ₀` and `μ₁`. Then `Φ` has the same `μ₀`- and `μ₁`-probability
(for every fixed key vector `z`). -/
theorem sum_eq_of_sameMarginal (μ₀ μ₁ : Dist M) (σ : Strategy M D) (z : Fin M → Fin D) (Q : ℕ)
    (Φ : (Fin M → Bool) → Prop)
    (hinv : ∀ y y', history σ y z Q = history σ y' z Q → (Φ y ↔ Φ y'))
    (hsm : ∀ y, Φ y → SameMarginal μ₀ μ₁ (solved σ y z Q)) :
    ∑ y with Φ y, μ₀.w y = ∑ y with Φ y, μ₁.w y := by
  have hmaps : ∀ y ∈ univ.filter Φ, history σ y z Q ∈
      (univ.filter Φ).image fun y => history σ y z Q := fun y hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to hmaps μ₀.w, ← sum_fiberwise_of_maps_to hmaps μ₁.w]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 hπ
  have hΦ₀ : Φ y₀ := (mem_filter.1 hy₀).2
  -- The fiber of `π` inside `Φ` is the whole fiber, which is a cylinder.
  have hfib : ((univ.filter Φ).filter fun y => history σ y z Q = history σ y₀ z Q) =
      univ.filter fun y => ∀ i ∈ solved σ y₀ z Q, y i = y₀ i := by
    rw [← fiber_eq_cylinder]
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(hinv y y₀ h).2 hΦ₀, h⟩
  rw [hfib]
  exact hsm y₀ hΦ₀ y₀

/-- **Appendix B.2, Eq. (4).** An event that depends only on the history (for
each key vector) and avoids `Rev` has the same probability under `𝒴₀` and
`𝒴₁`. -/
theorem prob_follow_eq (μ₀ μ₁ : Dist M) (σ : Strategy M D) (Q : ℕ)
    (P : (Fin M → Bool) → (Fin M → Fin D) → Prop)
    (hinv : ∀ y y' z, history σ y z Q = history σ y' z Q → (P y z ↔ P y' z))
    (hsm : ∀ y z, P y z → SameMarginal μ₀ μ₁ (solved σ y z Q)) :
    gameProb μ₀ P = gameProb μ₁ P := by
  rw [gameProb_eq_sum, gameProb_eq_sum]
  congr 1
  exact sum_congr rfl fun z _ =>
    sum_eq_of_sameMarginal μ₀ μ₁ σ z Q (fun y => P y z) (fun y y' h => hinv y y' z h)
      (fun y h => hsm y z h)

/-- The event `Rev`: the solved puzzles have different marginals. -/
def Rev (μ₀ μ₁ : Dist M) (σ : Strategy M D) (Q : ℕ) (y : Fin M → Bool) (z : Fin M → Fin D) :
    Prop :=
  ¬SameMarginal μ₀ μ₁ (solved σ y z Q)

/-- **Appendix B.2 (`Pr₀[Rev] = Pr₁[Rev]`).** By Eq. (4) summed over the
histories outside `Rev`. -/
theorem prob_rev_eq (μ₀ μ₁ : Dist M) (σ : Strategy M D) (Q : ℕ) (hD : 0 < D) :
    gameProb μ₀ (Rev μ₀ μ₁ σ Q) = gameProb μ₁ (Rev μ₀ μ₁ σ Q) := by
  have hnot : gameProb μ₀ (fun y z => ¬Rev μ₀ μ₁ σ Q y z) =
      gameProb μ₁ (fun y z => ¬Rev μ₀ μ₁ σ Q y z) := by
    apply prob_follow_eq μ₀ μ₁ σ Q
    · intro y y' z h
      rw [Rev, Rev, solved_eq_of_history_eq h]
    · intro y z h
      exact not_not.1 h
  have hsplit := fun (μ : Dist M) => gameProb_split μ
    (fun (_ : Fin M → Bool) (_ : Fin M → Fin D) => True) (Rev μ₀ μ₁ σ Q)
  have h₀ := hsplit μ₀
  have h₁ := hsplit μ₁
  simp only [true_and, gameProb_true _ hD] at h₀ h₁
  linarith

/-- **Appendix B.2 ("Histories that reveal nothing").** For both `b`,
`|Pr₀[out] − Pr₁[out]| ≤ Pr_b[Rev]`. -/
theorem adv_le_rev (μ₀ μ₁ : Dist M) (σ : Strategy M D) (out : List (Option Bool) → Bool)
    (Q : ℕ) (hD : 0 < D) (b : Bool) :
    |gameProb μ₀ (fun y z => out (history σ y z Q) = true) -
        gameProb μ₁ (fun y z => out (history σ y z Q) = true)| ≤
      gameProb (if b then μ₁ else μ₀) (Rev μ₀ μ₁ σ Q) := by
  set Out : (Fin M → Bool) → (Fin M → Fin D) → Prop := fun y z => out (history σ y z Q) = true
  -- Split off the part of `out` outside `Rev`; it is the same for both bits.
  have hsplit₀ := gameProb_split μ₀ Out (Rev μ₀ μ₁ σ Q)
  have hsplit₁ := gameProb_split μ₁ Out (Rev μ₀ μ₁ σ Q)
  have hnot : gameProb μ₀ (fun y z => Out y z ∧ ¬Rev μ₀ μ₁ σ Q y z) =
      gameProb μ₁ (fun y z => Out y z ∧ ¬Rev μ₀ μ₁ σ Q y z) := by
    apply prob_follow_eq μ₀ μ₁ σ Q
    · intro y y' z h
      simp only [Out, Rev, h, solved_eq_of_history_eq h]
    · intro y z h
      exact not_not.1 h.2
  -- Both remaining parts lie between `0` and `Pr[Rev]`.
  have hle₀ := gameProb_mono μ₀ (P := fun y z => Out y z ∧ Rev μ₀ μ₁ σ Q y z)
    (P' := Rev μ₀ μ₁ σ Q) fun _ _ h => h.2
  have hle₁ := gameProb_mono μ₁ (P := fun y z => Out y z ∧ Rev μ₀ μ₁ σ Q y z)
    (P' := Rev μ₀ μ₁ σ Q) fun _ _ h => h.2
  have hn₀ := gameProb_nonneg μ₀ (fun y z => Out y z ∧ Rev μ₀ μ₁ σ Q y z)
  have hn₁ := gameProb_nonneg μ₁ (fun y z => Out y z ∧ Rev μ₀ μ₁ σ Q y z)
  have hrev := prob_rev_eq μ₀ μ₁ σ Q hD
  have hR : gameProb (if b then μ₁ else μ₀) (Rev μ₀ μ₁ σ Q) = gameProb μ₀ (Rev μ₀ μ₁ σ Q) := by
    cases b
    · rfl
    · exact hrev.symm
  rw [hR, abs_sub_le_iff]
  constructor <;> linarith

/-! ### `K` correct guesses -/

/-- Appendix B.2 ("`K` correct guesses"): without repeated guesses, the number
of solved puzzles is the number of correct guesses. -/
theorem card_solved (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ)
    (hnorep : ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t) :
    (solved σ y z Q).card = numCorrect σ y z Q := by
  unfold solved numCorrect
  apply card_image_of_injOn
  apply correct_injOn _ (guessAt σ y z) _ z
  · intro t ht
    exact (mem_filter.1 ht).2
  · intro s hs t ht h
    exact hnorep s (mem_range.1 (mem_filter.1 hs).1) t (mem_range.1 (mem_filter.1 ht).1) h

/-- **Appendix B.2 ("`K` correct guesses").** A guesser that never repeats a
guess solves `K` or more puzzles with probability at most `C(Q, K) D^{-K}`,
for every distribution of the hidden bits. -/
theorem tail_le (μ : Dist M) (σ : Strategy M D) (Q K : ℕ)
    (hnorep : ∀ y z, ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t)
    (hKM : K ≤ M) (hD : 0 < D) :
    gameProb μ (fun y z => K ≤ (solved σ y z Q).card) ≤ (Q.choose K : ℝ) / (D : ℝ) ^ K := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (D : ℝ) ^ M = (D : ℝ) ^ K * (D : ℝ) ^ (M - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hKM]
  unfold gameProb
  calc _ ≤ ∑ y, μ.w y * ((Q.choose K : ℝ) * (D : ℝ) ^ (M - K)) / (D : ℝ) ^ M := by
        refine sum_le_sum fun y _ => ?_
        apply div_le_div_of_nonneg_right _ (pow_nonneg hDr.le _)
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg y)
        have h := guessing_tail_adaptive σ y Q K (hnorep y)
        calc _ ≤ ((univ.filter fun z : Fin M → Fin D => K ≤ numCorrect σ y z Q).card : ℝ) := by
              exact_mod_cast card_le_card fun z hz => by
                simp only [mem_filter, mem_univ, true_and] at hz ⊢
                rwa [← card_solved σ y z Q (hnorep y z)]
          _ ≤ _ := by exact_mod_cast h
    _ = (∑ y, μ.w y) * ((Q.choose K : ℝ) * (D : ℝ) ^ (M - K)) / (D : ℝ) ^ M := by
        rw [← sum_div, sum_mul]
    _ = (Q.choose K : ℝ) / (D : ℝ) ^ K := by
        rw [μ.sum_one, one_mul, hpow]
        have : (D : ℝ) ^ (M - K) ≠ 0 := pow_ne_zero _ hDr.ne'
        field_simp

/-! ### Claim B.3 -/

/-- **Claim B.3.** Let `σ` be a deterministic guesser that makes `Q` guesses and
never repeats a guess, and let `U` be the set of puzzles it solves. For both
`b`,
`|Pr₀[out] − Pr₁[out]| ≤ Pr_b[|U| < K ∧ 𝒴₀, 𝒴₁ differ on U] + C(Q, K) D^{-K}`. -/
theorem claim_b3 (μ₀ μ₁ : Dist M) (σ : Strategy M D) (out : List (Option Bool) → Bool) (Q K : ℕ)
    (hnorep : ∀ y z, ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t)
    (hKM : K ≤ M) (hD : 0 < D) (b : Bool) :
    |gameProb μ₀ (fun y z => out (history σ y z Q) = true) -
        gameProb μ₁ (fun y z => out (history σ y z Q) = true)| ≤
      gameProb (if b then μ₁ else μ₀) (fun y z => (solved σ y z Q).card < K ∧
          ¬SameMarginal μ₀ μ₁ (solved σ y z Q)) + (Q.choose K : ℝ) / (D : ℝ) ^ K := by
  calc _ ≤ gameProb (if b then μ₁ else μ₀) (Rev μ₀ μ₁ σ Q) := adv_le_rev μ₀ μ₁ σ out Q hD b
    _ ≤ gameProb (if b then μ₁ else μ₀) (fun y z => (solved σ y z Q).card < K ∧
            ¬SameMarginal μ₀ μ₁ (solved σ y z Q)) +
          gameProb (if b then μ₁ else μ₀) (fun y z => K ≤ (solved σ y z Q).card) := by
        apply gameProb_le_add
        intro y z h
        by_cases hK : (solved σ y z Q).card < K
        · exact Or.inl ⟨hK, h⟩
        · exact Or.inr (not_lt.1 hK)
    _ ≤ _ := by
        gcongr
        exact tail_le _ σ Q K hnorep hKM hD

/-! ### The shares of Construction 4.2 -/

section Shares

variable {ℓ : ℕ}

/-- The hyperplane `{u : ⟨u, s⟩ = b}` of sharing vectors for the bit `b`. -/
noncomputable def hyperplane (s : Vec ℓ) (b : ZMod 2) : Finset (Vec ℓ) :=
  univ.filter fun u => u ⬝ᵥ s = b

/-- The shares `yᵢ = ⟨u, aᵢ⟩` of the sharing vector `u`, as bits. -/
noncomputable def shareVec (A : Fin M → Vec ℓ) (u : Vec ℓ) : Fin M → Bool :=
  fun i => decide (u ⬝ᵥ A i = 1)

/-- Definition 3.12: for `s ≠ 0`, both hyperplanes are nonempty. -/
theorem hyperplane_card_pos (s : Vec ℓ) (hs0 : s ≠ 0) (b : ZMod 2) :
    0 < (hyperplane s b).card := by
  have h0 : 0 < (hyperplane s 0).card :=
    card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, zero_dotProduct s⟩⟩
  have heq : (hyperplane s 0).card = (hyperplane s 1).card := by
    unfold hyperplane
    convert card_hyperplane_eq s hs0 using 3
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl
  · exact h0
  · rw [← heq]; exact h0

/-- **Definition 3.12 as a distribution.** The distribution `𝒴_b` of the
shares `yᵢ = ⟨u, aᵢ⟩` for a uniform `u` with `⟨u, s⟩ = b`. -/
noncomputable def shareDist (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0) (b : ZMod 2) :
    Dist M where
  w y := ((hyperplane s b).filter fun u => shareVec A u = y).card / (hyperplane s b).card
  nonneg y := by positivity
  sum_one := by
    have hpos : (0 : ℝ) < (hyperplane s b).card := by
      exact_mod_cast hyperplane_card_pos s hs0 b
    rw [← sum_div, div_eq_one_iff_eq hpos.ne']
    exact_mod_cast (card_eq_sum_card_fiberwise (f := shareVec A) (t := univ)
      (fun u _ => mem_coe.2 (mem_univ _))).symm

/-- Lemma 3.13 (bookkeeping): the probability under `𝒴_b` that the shares on
`U` equal `p` is the fraction of the hyperplane with those shares. -/
theorem shareDist_cylinder (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0) (b : ZMod 2)
    (U : Finset (Fin M)) (p : Fin M → Bool) :
    ∑ y with ∀ i ∈ U, y i = p i, (shareDist A s hs0 b).w y =
      ((hyperplane s b).filter fun u => ∀ i ∈ U, shareVec A u i = p i).card /
        (hyperplane s b).card := by
  simp only [shareDist]
  rw [← sum_div]
  congr 1
  have hmaps : ∀ u ∈ (hyperplane s b).filter (fun u => ∀ i ∈ U, shareVec A u i = p i),
      shareVec A u ∈ univ.filter fun y : Fin M → Bool => ∀ i ∈ U, y i = p i := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.2
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine sum_congr rfl fun y hy => ?_
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  constructor
  · rintro ⟨hu, rfl⟩
    exact ⟨⟨hu, hy⟩, rfl⟩
  · rintro ⟨⟨hu, -⟩, rfl⟩
    exact ⟨hu, rfl⟩

/-- The shares on `U` equal `p` iff `u` is consistent with the pattern `p` read
in `𝔽₂`. -/
theorem filter_shares_eq_consistent (A : Fin M → Vec ℓ) (s : Vec ℓ) (b : ZMod 2)
    (U : Finset (Fin M)) (p : Fin M → Bool) :
    ((hyperplane s b).filter fun u => ∀ i ∈ U, shareVec A u i = p i) =
      consistent A s U (fun i => if p i then 1 else 0) b := by
  have key : ∀ (x : ZMod 2) (c : Bool), decide (x = 1) = c ↔ x = if c then 1 else 0 := by
    decide
  ext u
  simp only [hyperplane, consistent, shareVec, mem_filter, mem_univ, true_and, key]

/-- **Lemma 3.13 and §4.4, as marginals.** If every solution of `(A, s)` has
at least `K` columns, the share distributions for `b = 0` and `b = 1` have the
same marginal on every set `U` of fewer than `K` puzzles. -/
theorem shareDist_sameMarginal (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0) {K : ℕ}
    (hsound : ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s → K ≤ S.card)
    (U : Finset (Fin M)) (hU : U.card < K) :
    SameMarginal (shareDist A s hs0 0) (shareDist A s hs0 1) U := by
  intro p
  rw [shareDist_cylinder, shareDist_cylinder, filter_shares_eq_consistent,
    filter_shares_eq_consistent, privacy_of_unsat A s U hsound hU]
  have heq : (hyperplane s 0).card = (hyperplane s 1).card := by
    unfold hyperplane
    convert card_hyperplane_eq s hs0 using 3
  rw [heq]

/-- **Security of Construction 4.2 in the guessing game (Lemma 3.11 with
§4.4).** Suppose every solution of `(A, s)` has at least `K ≥ 1` columns
(soundness of the reduction on an unsatisfiable circuit, a hypothesis here),
`K ≤ M`, and `16 Q ≤ K D`. Then every deterministic guesser that makes `Q`
guesses and never repeats one distinguishes the shares of `0` from the shares
of `1` with advantage below `2^{-K}`. This is the guessing-game model; the
random-oracle version, through Claim B.2, is `scheme_security_rom`. -/
theorem scheme_security (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0) {K : ℕ}
    (hsound : ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s → K ≤ S.card)
    (σ : Strategy M D) (out : List (Option Bool) → Bool) (Q : ℕ)
    (hnorep : ∀ y z, ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t)
    (hK : 0 < K) (hKM : K ≤ M) (hD : 0 < D) (hQ : 16 * Q ≤ K * D) :
    |gameProb (shareDist A s hs0 0) (fun y z => out (history σ y z Q) = true) -
        gameProb (shareDist A s hs0 1) (fun y z => out (history σ y z Q) = true)| <
      (1 / 2 : ℝ) ^ K := by
  have h := claim_b3 (shareDist A s hs0 0) (shareDist A s hs0 1) σ out Q K hnorep hKM hD false
  have hzero : gameProb (if false = true then shareDist A s hs0 1 else shareDist A s hs0 0)
      (fun y z => (solved σ y z Q).card < K ∧
        ¬SameMarginal (shareDist A s hs0 0) (shareDist A s hs0 1) (solved σ y z Q)) = 0 :=
    gameProb_eq_zero _ fun y z hyz =>
      hyz.2 (shareDist_sameMarginal A s hs0 hsound _ hyz.1)
  rw [hzero, zero_add] at h
  exact h.trans_lt (choose_div_pow_lt_half_pow Q K D hK hD hQ)

end Shares

end MerkleWE
