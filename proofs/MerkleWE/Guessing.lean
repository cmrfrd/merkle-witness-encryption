import MerkleWE.Bounds

/-!
# The guessing game: `K` correct guesses are unlikely (Appendix B, Claim B.3)

Definition B.1 (guessing game): there are `M` puzzles with uniform keys
`z : Fin M → Fin D` and hidden bits `y : Fin M → Bool`. A guess `(i, k)` is
answered with `yᵢ` if `k = zᵢ` and with `⊥` otherwise. Claim B.3 bounds the
advantage of a guesser by `Pr[|U| < K ∧ …] + C(Q, K) · D^{-K}`; this file proves
the second term, the paragraph "`K` correct guesses" of Appendix B.2:

  for every fixed `y`, a guesser that makes `Q` guesses and never repeats a
  guess makes at least `K` correct guesses with probability at most
  `C(Q, K) · D^{-K}` over the keys.

Probabilities over the keys are stated as counts: the number of key vectors
`z ∈ [D]^M` with the event, compared with `D^M`.

* `card_agree`: the key vectors that agree with a given one on a set `P` of
  puzzles number `D^{M - |P|}`.
* `card_correct_le`: Eq. (5) of Appendix B.2. If `K` distinct guesses are all
  correct for some key vector, they hit `K` distinct puzzles, and at most
  `D^{M-K}` key vectors make them all correct (`ζ(π) ≤ D^{-K}`).
* `guessing_tail_nonadaptive`: the bound for a fixed list of `Q` distinct
  guesses: `#{z | ≥ K correct} ≤ C(Q, K) · D^{M-K}`.
* `guessing_tail_adaptive`: the same bound for a deterministic adaptive guesser
  (a function from the answer history to the next guess, `y` fixed), the
  setting of Appendix B.2 after "fix the random coins of `B`". The proof follows
  the paper: the histories `π_J` (correct exactly at the positions in `J`) are
  determined by `J`, a key vector with `≥ K` correct guesses follows `π_J` for
  the set `J` of its first `K` correct positions, and Eq. (5) bounds the key
  vectors that follow each `π_J`.
* `guessing_tail_lt`: combined with Lemma 3.11's last step
  (`lemma_3_11_final`): if `16 Q ≤ K D` then the probability is below `2^{-K}`.

## Scope

Claim B.2 (simulating oracle queries by guesses) is formalized in
`MerkleWE.ClaimB2`, and the "Rev" part of Claim B.3 (histories that reveal
nothing) in `MerkleWE.ClaimB3`. The guesser is
deterministic; a randomized guesser is a mixture of deterministic ones, and the
bound holds for each. The guesser makes exactly `Q` guesses; one that may stop
earlier, after `Q' ≤ Q` guesses, satisfies the bound with `Q'`, and
`C(Q', K) ≤ C(Q, K)`. The count of correct guesses equals the number `|U|` of
solved puzzles, because distinct correct guesses hit distinct puzzles
(`correct_injOn`).
-/

namespace MerkleWE

open Finset

variable {M D : ℕ}

/-! ### Counting key vectors -/

/-- Appendix B.2, Eq. (5) (counting step): the key vectors that agree with `c`
on a set `P` of puzzles number `D^{M - |P|}`. -/
theorem card_agree (P : Finset (Fin M)) (c : Fin M → Fin D) :
    (univ.filter fun z : Fin M → Fin D => ∀ p ∈ P, z p = c p).card = D ^ (M - P.card) := by
  have hpi : (univ.filter fun z : Fin M → Fin D => ∀ p ∈ P, z p = c p) =
      Fintype.piFinset fun p => if p ∈ P then {c p} else univ := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      split_ifs with hp
      · exact mem_singleton.2 (h p hp)
      · exact mem_univ _
    · intro h p hp
      have := h p
      rw [if_pos hp] at this
      exact mem_singleton.1 this
  have hcompl : (univ.filter fun p => p ∉ P) = Pᶜ := by ext p; simp
  have hcard : ∀ p, (if p ∈ P then ({c p} : Finset (Fin D)) else univ).card =
      if p ∈ P then 1 else D := by
    intro p; split_ifs <;> simp
  rw [hpi, Fintype.card_piFinset]
  simp_rw [hcard]
  rw [prod_ite, prod_const_one, one_mul, prod_const, hcompl, card_compl, Fintype.card_fin]

/-- Appendix B.2 ("if two positions in `S(π)` have the same puzzle, then their
guessed keys differ"): two correct guesses on the same puzzle are the same
guess. Hence, for a
guesser that never repeats a guess, its correct guesses hit distinct puzzles
and their number is the number `|U|` of solved puzzles. -/
theorem correct_injOn {ι : Type*} (J : Finset ι) (g : ι → Fin M × Fin D) (hg : Set.InjOn g J)
    (z : Fin M → Fin D) (hz : ∀ j ∈ J, z (g j).1 = (g j).2) :
    Set.InjOn (fun j => (g j).1) J := by
  intro j hj j' hj' h
  apply hg hj hj'
  exact Prod.ext h (by rw [← hz j hj, ← hz j' hj']; exact congrArg z h)

/-- **Appendix B.2, Eq. (5).** If the guesses `g j` for `j ∈ J` are distinct,
at most `D^{M - |J|}` key vectors make all of them correct
(`ζ(π) ≤ D^{-|J|}`). If some key vector makes them all correct, they hit
`|J|` distinct puzzles, whose keys are then fixed. -/
theorem card_correct_le {ι : Type*} (J : Finset ι) (g : ι → Fin M × Fin D)
    (hg : Set.InjOn g J) :
    (univ.filter fun z : Fin M → Fin D => ∀ j ∈ J, z (g j).1 = (g j).2).card ≤
      D ^ (M - J.card) := by
  rcases (univ.filter fun z : Fin M → Fin D => ∀ j ∈ J, z (g j).1 = (g j).2).eq_empty_or_nonempty
    with hE | ⟨z₀, hz₀⟩
  · rw [hE, card_empty]; exact Nat.zero_le _
  · simp only [mem_filter, mem_univ, true_and] at hz₀
    have hP : (J.image fun j => (g j).1).card = J.card :=
      card_image_of_injOn (correct_injOn J g hg z₀ hz₀)
    have hsub : (univ.filter fun z : Fin M → Fin D => ∀ j ∈ J, z (g j).1 = (g j).2) ⊆
        univ.filter fun z => ∀ p ∈ J.image (fun j => (g j).1), z p = z₀ p := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      rw [hz j hj, hz₀ j hj]
    calc _ ≤ _ := card_le_card hsub
      _ = D ^ (M - (J.image fun j => (g j).1).card) := card_agree _ z₀
      _ = D ^ (M - J.card) := by rw [hP]

/-! ### Non-adaptive guessing -/

/-- **Claim B.3, `K` correct guesses (non-adaptive).** For a list of `Q`
distinct guesses, at most `C(Q, K) · D^{M-K}` key vectors make `K` or more of
them correct: `Pr[|U| ≥ K] ≤ C(Q, K) · D^{-K}`. -/
theorem guessing_tail_nonadaptive {Q : ℕ} (g : Fin Q → Fin M × Fin D)
    (hg : Function.Injective g) (K : ℕ) :
    (univ.filter fun z : Fin M → Fin D =>
        K ≤ (univ.filter fun j => z (g j).1 = (g j).2).card).card ≤
      Q.choose K * D ^ (M - K) := by
  have hsub : (univ.filter fun z : Fin M → Fin D =>
        K ≤ (univ.filter fun j => z (g j).1 = (g j).2).card) ⊆
      (powersetCard K (univ : Finset (Fin Q))).biUnion fun J =>
        univ.filter fun z => ∀ j ∈ J, z (g j).1 = (g j).2 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hz
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ]
    refine ⟨J, hJcard, fun j hj => ?_⟩
    simpa using hJsub hj
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ J ∈ powersetCard K (univ : Finset (Fin Q)),
          (univ.filter fun z : Fin M → Fin D => ∀ j ∈ J, z (g j).1 = (g j).2).card :=
        card_biUnion_le
    _ ≤ ∑ _J ∈ powersetCard K (univ : Finset (Fin Q)), D ^ (M - K) := by
        refine sum_le_sum fun J hJ => ?_
        have h := card_correct_le J g hg.injOn
        rw [(mem_powersetCard.1 hJ).2] at h
        convert h using 2
        ext z
        simp only [mem_filter]
    _ = Q.choose K * D ^ (M - K) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Adaptive guessing -/

/-- The answer to the guess `q = (i, k)` in the guessing game (Definition B.1):
`yᵢ` if `k = zᵢ`, and `⊥` (`none`) otherwise. -/
def answer (y : Fin M → Bool) (z : Fin M → Fin D) (q : Fin M × Fin D) : Option Bool :=
  if z q.1 = q.2 then some (y q.1) else none

/-- A deterministic adaptive guesser: the next guess as a function of the
answers received so far. -/
abbrev Strategy (M D : ℕ) := List (Option Bool) → Fin M × Fin D

/-- The answers received in the first `t` rounds of the game with keys `z`. -/
def history (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D) : ℕ → List (Option Bool)
  | 0 => []
  | t + 1 => history σ y z t ++ [answer y z (σ (history σ y z t))]

/-- The guess made in round `t` of the game with keys `z`. -/
def guessAt (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D) (t : ℕ) : Fin M × Fin D :=
  σ (history σ y z t)

/-- The number of correct guesses among the first `Q` rounds. -/
def numCorrect (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D) (Q : ℕ) : ℕ :=
  ((range Q).filter fun t => z (guessAt σ y z t).1 = (guessAt σ y z t).2).card

/-- The history `π_J` of Appendix B.2: the answers received if exactly the
guesses in the rounds `J` are correct. It depends on `J` but not on the keys. -/
def historyJ (σ : Strategy M D) (y : Fin M → Bool) (J : Finset ℕ) : ℕ → List (Option Bool)
  | 0 => []
  | t + 1 => historyJ σ y J t ++ [if t ∈ J then some (y (σ (historyJ σ y J t)).1) else none]

/-- Appendix B.2 (histories): the game follows `π_J` up to round `t` if the
guesses before round `t` are
correct exactly in the rounds of `J` (Appendix B.2, "the game follows `π`"). -/
theorem history_eq_historyJ (σ : Strategy M D) (y : Fin M → Bool) (z : Fin M → Fin D)
    (J : Finset ℕ) (t : ℕ)
    (h : ∀ s < t, (z (guessAt σ y z s).1 = (guessAt σ y z s).2 ↔ s ∈ J)) :
    history σ y z t = historyJ σ y J t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs => h s (by omega)
    have ht := h t (by omega)
    rw [guessAt, ih'] at ht
    rw [history, historyJ, ih']
    congr 2
    unfold answer
    by_cases hJ : t ∈ J
    · rw [if_pos (ht.2 hJ), if_pos hJ]
    · rw [if_neg (fun hc => hJ (ht.1 hc)), if_neg hJ]

/-- Appendix B.2 ("the set `J` of the positions of its first `K` answers that are
bits"): a prefix of rounds with exactly `K` correct guesses exists once there are at
least `K` correct guesses (the count grows by at most one per round). -/
theorem exists_prefix_card (p : ℕ → Prop) [DecidablePred p] (K : ℕ) :
    ∀ Q, K ≤ ((range Q).filter p).card → ∃ t ≤ Q, ((range t).filter p).card = K := by
  intro Q
  induction Q with
  | zero => intro h; exact ⟨0, le_rfl, by simpa using h.antisymm (Nat.zero_le _) |>.symm⟩
  | succ Q ih =>
    intro h
    have hstep : ((range (Q + 1)).filter p).card ≤ ((range Q).filter p).card + 1 := by
      rw [range_add_one, filter_insert]
      split_ifs
      · exact card_insert_le _ _
      · exact Nat.le_succ _
    by_cases hK : K ≤ ((range Q).filter p).card
    · obtain ⟨t, ht, htK⟩ := ih hK
      exact ⟨t, by omega, htK⟩
    · exact ⟨Q + 1, le_rfl, by omega⟩

/-- **Claim B.3, `K` correct guesses (adaptive).** Fix the hidden bits `y`. For
a deterministic adaptive guesser that makes `Q` guesses and never repeats a
guess, at most `C(Q, K) · D^{M-K}` key vectors lead to `K` or more correct
guesses: `Pr[|U| ≥ K | y] ≤ C(Q, K) · D^{-K}`. -/
theorem guessing_tail_adaptive (σ : Strategy M D) (y : Fin M → Bool) (Q K : ℕ)
    (hnorep : ∀ z : Fin M → Fin D, ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t) :
    (univ.filter fun z : Fin M → Fin D => K ≤ numCorrect σ y z Q).card ≤
      Q.choose K * D ^ (M - K) := by
  -- The key vectors that follow `π_J` until all rounds of `J` are over.
  let follows : Finset ℕ → Finset (Fin M → Fin D) := fun J =>
    univ.filter fun z => ∃ t ≤ Q, J ⊆ range t ∧
      ∀ s < t, (z (guessAt σ y z s).1 = (guessAt σ y z s).2 ↔ s ∈ J)
  -- The guesses of `π_J`.
  let gJ : Finset ℕ → ℕ → Fin M × Fin D := fun J s => σ (historyJ σ y J s)
  -- Every key vector with `≥ K` correct guesses follows some `π_J` with `|J| = K`.
  have hcover : (univ.filter fun z : Fin M → Fin D => K ≤ numCorrect σ y z Q) ⊆
      (powersetCard K (range Q)).biUnion follows := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, numCorrect] at hz
    obtain ⟨t, htQ, htK⟩ := exists_prefix_card _ K Q hz
    simp only [mem_biUnion, mem_powersetCard, follows, mem_filter, mem_univ, true_and]
    refine ⟨(range t).filter fun s => z (guessAt σ y z s).1 = (guessAt σ y z s).2,
      ⟨fun s hs => ?_, htK⟩, t, htQ, filter_subset _ _, fun s hs => ?_⟩
    · have := (mem_filter.1 hs).1
      simp only [mem_range] at this ⊢
      omega
    · simp [hs]
  -- Each `π_J` with `|J| = K` is followed by at most `D^{M-K}` key vectors.
  have hfollow : ∀ J ∈ powersetCard K (range Q), (follows J).card ≤ D ^ (M - K) := by
    intro J hJ
    obtain ⟨hJQ, hJK⟩ := mem_powersetCard.1 hJ
    -- A key vector that follows `π_J` makes the guesses of `π_J` in the rounds of `J`,
    -- and they are correct.
    have hguess : ∀ z ∈ follows J, ∀ j ∈ J,
        guessAt σ y z j = gJ J j ∧ z (gJ J j).1 = (gJ J j).2 := by
      intro z hz j hj
      simp only [follows, mem_filter, mem_univ, true_and] at hz
      obtain ⟨t, -, hJt, hcor⟩ := hz
      have hjt : j < t := mem_range.1 (hJt hj)
      have hhist := history_eq_historyJ σ y z J j fun s hs => hcor s (by omega)
      have hg : guessAt σ y z j = gJ J j := by simp only [guessAt, gJ, hhist]
      exact ⟨hg, hg ▸ (hcor j hjt).2 hj⟩
    rcases (follows J).eq_empty_or_nonempty with hE | ⟨z₀, hz₀⟩
    · rw [hE, card_empty]; exact Nat.zero_le _
    · -- The guesses of `π_J` in the rounds of `J` are distinct (no repeats on `z₀`).
      have hinj : Set.InjOn (gJ J) J := by
        intro j hj j' hj' h
        have hjQ := mem_range.1 (hJQ hj)
        have hj'Q := mem_range.1 (hJQ hj')
        apply hnorep z₀ j hjQ j' hj'Q
        rw [(hguess z₀ hz₀ j hj).1, (hguess z₀ hz₀ j' hj').1]
        exact h
      have hsub : follows J ⊆ univ.filter fun z : Fin M → Fin D =>
          ∀ j ∈ J, z (gJ J j).1 = (gJ J j).2 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and]
        exact fun j hj => (hguess z hz j hj).2
      calc (follows J).card ≤ _ := card_le_card hsub
        _ ≤ D ^ (M - J.card) := card_correct_le J (gJ J) hinj
        _ = D ^ (M - K) := by rw [hJK]
  calc _ ≤ _ := card_le_card hcover
    _ ≤ ∑ J ∈ powersetCard K (range Q), (follows J).card := card_biUnion_le
    _ ≤ ∑ _J ∈ powersetCard K (range Q), D ^ (M - K) := sum_le_sum hfollow
    _ = Q.choose K * D ^ (M - K) := by
        rw [sum_const, card_powersetCard, card_range, smul_eq_mul]

/-- **Claim B.3 with Lemma 3.11's parameters.** If `16 Q ≤ K D` (and
`1 ≤ K ≤ M`, `D ≥ 1`), a deterministic adaptive guesser with `Q` distinct
guesses makes `K` correct guesses with probability below `2^{-K}`:
`2^K · #{z | ≥ K correct} < D^M`. -/
theorem guessing_tail_lt (σ : Strategy M D) (y : Fin M → Bool) (Q K : ℕ)
    (hnorep : ∀ z : Fin M → Fin D, ∀ s < Q, ∀ t < Q, guessAt σ y z s = guessAt σ y z t → s = t)
    (hK : 0 < K) (hKM : K ≤ M) (hD : 0 < D) (hQ : 16 * Q ≤ K * D) :
    2 ^ K * (univ.filter fun z : Fin M → Fin D => K ≤ numCorrect σ y z Q).card < D ^ M := by
  have h1 := guessing_tail_adaptive σ y Q K hnorep
  have h2 := lemma_3_11_final Q K D hK hD hQ
  have hpos : 0 < D ^ (M - K) := pow_pos hD _
  calc 2 ^ K * (univ.filter fun z : Fin M → Fin D => K ≤ numCorrect σ y z Q).card
      ≤ 2 ^ K * (Q.choose K * D ^ (M - K)) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ K * Q.choose K * D ^ (M - K) := by ring
    _ < D ^ K * D ^ (M - K) := Nat.mul_lt_mul_of_pos_right h2 hpos
    _ = D ^ M := by rw [← pow_add, Nat.add_sub_cancel' hKM]

end MerkleWE
