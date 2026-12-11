import MerkleWE.ClaimB3

/-!
# Claim B.3 without the no-repeat hypothesis

Claim B.3 assumes that the guesser never repeats a guess. That hypothesis is
used only in the tail bound `Pr[|U| ≥ K] ≤ C(Q, K) D^{-K}` (`tail_le`). This
file proves the tail bound for every deterministic guesser, repeated guesses
allowed, and derives Claim B.3 without the hypothesis (`claim_b3_rep`).

The argument is the one of Appendix B.2 ("`K` correct guesses"), with *new
solves* in place of correct guesses. A round is a new solve if its guess is
correct and its puzzle was not solved before (`NewSolve`); the number of
solved puzzles is the number of new solves (`card_solved_eq`). Two key vectors
whose new solves happen in exactly the rounds of `J` follow the same history
(`history_eq_of_follow`): a correct guess that is not a new solve repeats an
earlier correct guess, and so is correct for both. Hence the guesses in the
rounds of `J` are determined by `J`, they hit `|J|` distinct puzzles, and at
most `D^{M-|J|}` key vectors make them all correct (`card_correct_le`).
-/

namespace MerkleWE

open Finset

open scoped Classical

variable {M D : ℕ}

section Rep

variable (σ : Strategy M D) (y : Fin M → Bool)

/-- Appendix B.2: the guess of round `t` is correct. -/
def Correct (z : Fin M → Fin D) (t : ℕ) : Prop := z (guessAt σ y z t).1 = (guessAt σ y z t).2

/-- Appendix B.2: round `t` solves a new puzzle (its guess is correct and its
puzzle was not solved in an earlier round). -/
def NewSolve (z : Fin M → Fin D) (t : ℕ) : Prop :=
  Correct σ y z t ∧ (guessAt σ y z t).1 ∉ solved σ y z t

/-- Appendix B.2: the puzzles solved in the first `t` rounds. -/
theorem mem_solved (z : Fin M → Fin D) (t : ℕ) (i : Fin M) :
    i ∈ solved σ y z t ↔ ∃ r < t, Correct σ y z r ∧ (guessAt σ y z r).1 = i := by
  simp only [solved, mem_image, mem_filter, mem_range, Correct]
  constructor
  · rintro ⟨r, ⟨hr, hc⟩, rfl⟩; exact ⟨r, hr, hc, rfl⟩
  · rintro ⟨r, hr, hc, rfl⟩; exact ⟨r, ⟨hr, hc⟩, rfl⟩

/-- Appendix B.2: each round adds at most its own puzzle to the solved set,
and it adds a new puzzle exactly when it is a new solve. -/
theorem card_solved_succ (z : Fin M → Fin D) (t : ℕ) :
    (solved σ y z (t + 1)).card = (solved σ y z t).card + if NewSolve σ y z t then 1 else 0 := by
  have hset : solved σ y z (t + 1) =
      if Correct σ y z t then insert (guessAt σ y z t).1 (solved σ y z t) else solved σ y z t := by
    ext i
    rw [mem_solved]
    split_ifs with hc
    · rw [mem_insert, mem_solved]
      constructor
      · rintro ⟨r, hr, hcr, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · exact Or.inr ⟨r, hr, hcr, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨r, hr, hcr, rfl⟩)
        · exact ⟨t, Nat.lt_succ_self t, hc, rfl⟩
        · exact ⟨r, by omega, hcr, rfl⟩
    · rw [mem_solved]
      constructor
      · rintro ⟨r, hr, hcr, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · exact ⟨r, hr, hcr, rfl⟩
        · exact absurd hcr hc
      · rintro ⟨r, hr, hcr, rfl⟩
        exact ⟨r, by omega, hcr, rfl⟩
  rw [hset]
  unfold NewSolve
  by_cases hc : Correct σ y z t
  · by_cases hm : (guessAt σ y z t).1 ∈ solved σ y z t
    · rw [if_pos hc, insert_eq_of_mem hm, if_neg (fun h => h.2 hm), Nat.add_zero]
    · rw [if_pos hc, card_insert_of_notMem hm, if_pos ⟨hc, hm⟩]
  · rw [if_neg hc, if_neg (fun h => hc h.1), Nat.add_zero]

/-- Appendix B.2: the number of solved puzzles is the number of new solves. -/
theorem card_solved_eq (z : Fin M → Fin D) (Q : ℕ) :
    (solved σ y z Q).card = ((range Q).filter (NewSolve σ y z)).card := by
  induction Q with
  | zero => simp [solved]
  | succ Q ih =>
    rw [card_solved_succ, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => by simp at hm)]
    · rfl

/-- Appendix B.2: equal histories have equal correctness, round by round. -/
theorem correct_iff_of_history_eq {z z' : Fin M → Fin D} {r : ℕ}
    (h : history σ y z (r + 1) = history σ y z' (r + 1)) :
    Correct σ y z r ↔ Correct σ y z' r := by
  have h0 : history σ y z r = history σ y z' r := by
    rw [← history_take σ y z (Nat.le_succ r), ← history_take σ y z' (Nat.le_succ r), h]
  have hg : guessAt σ y z r = guessAt σ y z' r := by unfold guessAt; rw [h0]
  rw [history, history, h0] at h
  have h2 := List.append_cancel_left h
  simp only [List.cons.injEq, and_true] at h2
  unfold Correct
  rw [← hg]
  unfold guessAt
  rw [h0]
  unfold answer at h2
  by_cases hc : z (σ (history σ y z' r)).1 = (σ (history σ y z' r)).2 <;>
    by_cases hc' : z' (σ (history σ y z' r)).1 = (σ (history σ y z' r)).2 <;>
    simp_all

/-- Appendix B.2: if two key vectors follow the same history for `t` rounds,
a correct guess in round `t` that is not a new solve for the first is correct
for the second too (it repeats an earlier correct guess). -/
theorem correct_transfer {z z' : Fin M → Fin D} {t : ℕ}
    (hH : history σ y z t = history σ y z' t)
    (hnew : NewSolve σ y z t → NewSolve σ y z' t) (hc : Correct σ y z t) :
    Correct σ y z' t := by
  have hg : guessAt σ y z t = guessAt σ y z' t := by unfold guessAt; rw [hH]
  by_cases hmem : (guessAt σ y z t).1 ∈ solved σ y z t
  · obtain ⟨r, hr, hcr, hgr⟩ := (mem_solved σ y z t _).1 hmem
    have hHr : history σ y z (r + 1) = history σ y z' (r + 1) := by
      rw [← history_take σ y z (show r + 1 ≤ t by omega),
        ← history_take σ y z' (show r + 1 ≤ t by omega), hH]
    have hcr' := (correct_iff_of_history_eq σ y hHr).1 hcr
    have hgr' : guessAt σ y z r = guessAt σ y z' r := by
      unfold guessAt
      rw [← history_take σ y z (show r ≤ t by omega), ← history_take σ y z' (show r ≤ t by omega),
        hH]
    unfold Correct at hc hcr hcr' ⊢
    rw [← hg]
    rw [← hgr'] at hcr'
    -- Both rounds guess puzzle `i = (g_r).1`; the keys agree.
    have hkey : (guessAt σ y z t).2 = (guessAt σ y z r).2 := by
      rw [← hc, ← hcr, hgr]
    rw [← hgr, hkey]
    exact hcr'
  · exact (hnew ⟨hc, hmem⟩).1

/-- **Appendix B.2 (the game follows `π_J`), with repeated guesses.** Two key
vectors whose new solves before round `t` are exactly the rounds of `J` follow
the same history for `t` rounds. -/
theorem history_eq_of_follow (J : Finset ℕ) {z z' : Fin M → Fin D} :
    ∀ t, (∀ s < t, (NewSolve σ y z s ↔ s ∈ J)) → (∀ s < t, (NewSolve σ y z' s ↔ s ∈ J)) →
      history σ y z t = history σ y z' t := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hz hz'
    have hH := ih (fun s hs => hz s (by omega)) (fun s hs => hz' s (by omega))
    have hcorr : Correct σ y z t ↔ Correct σ y z' t :=
      ⟨correct_transfer σ y hH fun h => (hz' t (by omega)).2 ((hz t (by omega)).1 h),
        correct_transfer σ y hH.symm fun h => (hz t (by omega)).2 ((hz' t (by omega)).1 h)⟩
    unfold Correct guessAt at hcorr
    rw [history, history, hH]
    rw [hH] at hcorr
    congr 2
    unfold answer
    by_cases hc : z (σ (history σ y z' t)).1 = (σ (history σ y z' t)).2
    · rw [if_pos hc, if_pos (hcorr.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hcorr.2 h))]

/-- **Appendix B.2, "`K` correct guesses", with repeated guesses.** For every
deterministic guesser (repeated guesses allowed), at most `C(Q, K) D^{M-K}` key
vectors lead to `K` or more solved puzzles in `Q` rounds. -/
theorem card_tail_rep (Q K : ℕ) :
    (univ.filter fun z : Fin M → Fin D => K ≤ (solved σ y z Q).card).card ≤
      Q.choose K * D ^ (M - K) := by
  -- The key vectors whose new solves before some round `t ≤ Q` are exactly `J`.
  let follows : Finset ℕ → Finset (Fin M → Fin D) := fun J =>
    univ.filter fun z => ∃ t ≤ Q, J ⊆ range t ∧ ∀ s < t, (NewSolve σ y z s ↔ s ∈ J)
  have hcover : (univ.filter fun z : Fin M → Fin D => K ≤ (solved σ y z Q).card) ⊆
      (powersetCard K (range Q)).biUnion follows := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [card_solved_eq] at hz
    obtain ⟨t, htQ, htK⟩ := exists_prefix_card (NewSolve σ y z) K Q hz
    simp only [mem_biUnion, mem_powersetCard, follows, mem_filter, mem_univ, true_and]
    refine ⟨(range t).filter (NewSolve σ y z), ⟨fun s hs => ?_, htK⟩, t, htQ,
      filter_subset _ _, fun s hs => ?_⟩
    · have := (mem_filter.1 hs).1
      simp only [mem_range] at this ⊢
      omega
    · simp [hs]
  have hfollow : ∀ J ∈ powersetCard K (range Q), (follows J).card ≤ D ^ (M - K) := by
    intro J hJ
    obtain ⟨-, hJK⟩ := mem_powersetCard.1 hJ
    rcases (follows J).eq_empty_or_nonempty with hE | ⟨z₀, hz₀⟩
    · rw [hE, card_empty]; exact Nat.zero_le _
    · simp only [follows, mem_filter, mem_univ, true_and] at hz₀
      obtain ⟨t₀, -, hJt₀, hf₀⟩ := hz₀
      -- The guesses of `z₀` in the rounds of `J` are the guesses of every follower.
      have hguess : ∀ z ∈ follows J, ∀ j ∈ J, guessAt σ y z j = guessAt σ y z₀ j ∧
          z (guessAt σ y z₀ j).1 = (guessAt σ y z₀ j).2 := by
        intro z hz j hj
        simp only [follows, mem_filter, mem_univ, true_and] at hz
        obtain ⟨t, -, hJt, hf⟩ := hz
        have hjt : j < t := mem_range.1 (hJt hj)
        have hjt₀ : j < t₀ := mem_range.1 (hJt₀ hj)
        have hH := history_eq_of_follow σ y J j (fun s hs => hf s (by omega))
          (fun s hs => hf₀ s (by omega))
        have hg : guessAt σ y z j = guessAt σ y z₀ j := by unfold guessAt; rw [hH]
        refine ⟨hg, ?_⟩
        have hc := ((hf j hjt).2 hj).1
        unfold Correct at hc
        rwa [hg] at hc
      -- The guesses of `z₀` in the rounds of `J` are new solves, hence distinct.
      have hinj : Set.InjOn (guessAt σ y z₀) J := by
        intro j hj j' hj' h
        have hn := (hf₀ j (mem_range.1 (hJt₀ hj))).2 hj
        have hn' := (hf₀ j' (mem_range.1 (hJt₀ hj'))).2 hj'
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hn'.2 ((mem_solved σ y z₀ j' _).2 ⟨j, hlt, hn.1, by rw [h]⟩)
        · exact hn.2 ((mem_solved σ y z₀ j _).2 ⟨j', hlt, hn'.1, by rw [h]⟩)
      have hsub : follows J ⊆ univ.filter fun z : Fin M → Fin D =>
          ∀ j ∈ J, z (guessAt σ y z₀ j).1 = (guessAt σ y z₀ j).2 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and]
        exact fun j hj => (hguess z hz j hj).2
      calc (follows J).card ≤ _ := card_le_card hsub
        _ ≤ D ^ (M - J.card) := card_correct_le J (guessAt σ y z₀) hinj
        _ = D ^ (M - K) := by rw [hJK]
  calc _ ≤ _ := card_le_card hcover
    _ ≤ ∑ J ∈ powersetCard K (range Q), (follows J).card := card_biUnion_le
    _ ≤ ∑ _J ∈ powersetCard K (range Q), D ^ (M - K) := sum_le_sum hfollow
    _ = Q.choose K * D ^ (M - K) := by
        rw [sum_const, card_powersetCard, card_range, smul_eq_mul]

end Rep

/-- **Appendix B.2 ("`K` correct guesses"), with repeated guesses.** Every
deterministic guesser solves `K` or more puzzles with probability at most
`C(Q, K) D^{-K}`, for every distribution of the hidden bits. -/
theorem tail_le_rep (μ : Dist M) (σ : Strategy M D) (Q K : ℕ) (hKM : K ≤ M) (hD : 0 < D) :
    gameProb μ (fun y z => K ≤ (solved σ y z Q).card) ≤ (Q.choose K : ℝ) / (D : ℝ) ^ K := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (D : ℝ) ^ M = (D : ℝ) ^ K * (D : ℝ) ^ (M - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hKM]
  unfold gameProb
  calc _ ≤ ∑ y, μ.w y * ((Q.choose K : ℝ) * (D : ℝ) ^ (M - K)) / (D : ℝ) ^ M := by
        refine sum_le_sum fun y _ => ?_
        apply div_le_div_of_nonneg_right _ (pow_nonneg hDr.le _)
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg y)
        have h := card_tail_rep σ y Q K
        calc _ ≤ ((univ.filter fun z : Fin M → Fin D => K ≤ (solved σ y z Q).card).card : ℝ) := by
              exact_mod_cast card_le_card fun z hz => by
                simp only [mem_filter, mem_univ, true_and] at hz ⊢
                exact hz
          _ ≤ _ := by exact_mod_cast h
    _ = (∑ y, μ.w y) * ((Q.choose K : ℝ) * (D : ℝ) ^ (M - K)) / (D : ℝ) ^ M := by
        rw [← sum_div, sum_mul]
    _ = (Q.choose K : ℝ) / (D : ℝ) ^ K := by
        rw [μ.sum_one, one_mul, hpow]
        have : (D : ℝ) ^ (M - K) ≠ 0 := pow_ne_zero _ hDr.ne'
        field_simp

/-- **Claim B.3, with repeated guesses allowed.** For every deterministic
guesser `σ` that makes `Q` guesses (repeats allowed) and every `b`,
`|Pr₀[out] − Pr₁[out]| ≤ Pr_b[|U| < K ∧ 𝒴₀, 𝒴₁ differ on U] + C(Q, K) D^{-K}`. -/
theorem claim_b3_rep (μ₀ μ₁ : Dist M) (σ : Strategy M D) (out : List (Option Bool) → Bool)
    (Q K : ℕ) (hKM : K ≤ M) (hD : 0 < D) (b : Bool) :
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
        exact tail_le_rep _ σ Q K hKM hD

end MerkleWE
