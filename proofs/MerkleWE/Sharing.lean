import Mathlib

/-!
# Linear secret sharing (Definition 3.12, Lemma 3.13)

The encryptor picks a linear function `u : 𝔽₂^ℓ` with `⟨u, s⟩ = b` and publishes
(inside puzzles) the shares `yᵢ = ⟨u, aᵢ⟩` for every column `aᵢ` of `A`.

* `share_sum_of_solution`: Lemma 3.13, first part. The shares of any solution
  `S` (a set of columns summing to `s`) XOR to `b`.
* `card_shares_eq`: Lemma 3.13, second part. If `s ∉ span {aᵢ : i ∈ U}`, then for
  every pattern of share values on `U`, exactly as many `u` with `⟨u,s⟩ = 0` as
  with `⟨u,s⟩ = 1` produce it. Combined with `card_hyperplane_eq`, the shares on
  `U` are identically distributed for both messages.
* `sampler_fiber_card`: the Rust sampler draws a uniform `u` and, if
  `⟨u,s⟩ ≠ b`, flips one coordinate `p` with `s p = 1`. Every `v` on the
  hyperplane `⟨v,s⟩ = b` has exactly two preimages, so the output is uniform on
  the hyperplane, which is exactly the distribution of Definition 3.12.
-/

namespace MerkleWE

open Matrix

/-- Vectors over `𝔽₂` of length `ℓ`. -/
abbrev Vec (ℓ : ℕ) := Fin ℓ → ZMod 2

variable {ℓ M : ℕ}

/-- **Lemma 3.13 (first part).** If the columns in `S` sum to `s`, the shares
`⟨u, aᵢ⟩` for `i ∈ S` sum to `⟨u, s⟩`, which is the message bit. -/
theorem share_sum_of_solution (A : Fin M → Vec ℓ) (s u : Vec ℓ) (S : Finset (Fin M))
    (hS : ∑ i ∈ S, A i = s) : ∑ i ∈ S, u ⬝ᵥ A i = u ⬝ᵥ s := by
  rw [← hS, dotProduct_sum]

/-- Adding a vector twice is the identity in characteristic two. -/
theorem add_add_self (w e : Vec ℓ) : w + e + e = w := by
  funext r; simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Every nonzero element of `𝔽₂` is `1`. -/
theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x; decide

/-- The vector `v₀` of the proof of Lemma 3.13: a linear functional that
vanishes on every column in `U` and takes value one on `s`. It exists exactly
when `s` is outside the span of those columns. -/
theorem exists_flip_vector (A : Fin M → Vec ℓ) (s : Vec ℓ) (U : Finset (Fin M))
    (hs : s ∉ Submodule.span (ZMod 2) (A '' U)) :
    ∃ v₀ : Vec ℓ, v₀ ⬝ᵥ s = 1 ∧ ∀ i ∈ U, v₀ ⬝ᵥ A i = 0 := by
  obtain ⟨f, hfs, hker⟩ := Submodule.exists_le_ker_of_notMem hs
  -- Represent the functional `f` by the vector of its values on the unit vectors.
  have hrep : ∀ x : Vec ℓ, f x = (fun r => f (Pi.single r 1)) ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct, Finset.sum_congr rfl]
    intro r _
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun r => f (Pi.single r 1), ?_, fun i hi => ?_⟩
  · rw [← hrep]; exact zmod2_eq_one_of_ne_zero hfs
  · rw [← hrep]
    exact hker (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The linear functions `u` with `⟨u, s⟩ = b` whose shares on `U` equal `y`. -/
def consistent (A : Fin M → Vec ℓ) (s : Vec ℓ) (U : Finset (Fin M)) (y : Fin M → ZMod 2)
    (b : ZMod 2) : Finset (Vec ℓ) :=
  {u | u ⬝ᵥ s = b ∧ ∀ i ∈ U, u ⬝ᵥ A i = y i}

/-- **Lemma 3.13 (second part).** If `s ∉ span {aᵢ : i ∈ U}`, then every pattern
`y` of shares on `U` arises from equally many `u` for both values of the message. -/
theorem card_shares_eq (A : Fin M → Vec ℓ) (s : Vec ℓ) (U : Finset (Fin M))
    (hs : s ∉ Submodule.span (ZMod 2) (A '' U)) (y : Fin M → ZMod 2) :
    (consistent A s U y 0).card = (consistent A s U y 1).card := by
  obtain ⟨v₀, hv₀s, hv₀U⟩ := exists_flip_vector A s U hs
  have hinv : ∀ u : Vec ℓ, u + v₀ + v₀ = u := fun u => add_add_self u v₀
  have hmap : ∀ b : ZMod 2, ∀ u ∈ consistent A s U y b, u + v₀ ∈ consistent A s U y (b + 1) := by
    intro b u hu
    simp only [consistent, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨by rw [add_dotProduct, hu.1, hv₀s], fun i hi => ?_⟩
    rw [add_dotProduct, hu.2 i hi, hv₀U i hi, add_zero]
  apply Finset.card_nbij' (· + v₀) (· + v₀)
  · intro u hu; simpa using hmap 0 u hu
  · intro u hu
    have := hmap 1 u hu
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at this
  · intro u _; exact hinv u
  · intro u _; exact hinv u

/-- For `s ≠ 0`, both message values have the same number of linear functions:
`|{u : ⟨u,s⟩ = 0}| = |{u : ⟨u,s⟩ = 1}|`. With `card_shares_eq`, the conditional
distribution of the shares on `U` is the same for `b = 0` and `b = 1`. -/
theorem card_hyperplane_eq (s : Vec ℓ) (hs : s ≠ 0) :
    (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 0).card =
      (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 1).card := by
  have hspan : s ∉ Submodule.span (ZMod 2) ((fun i : Fin 0 => (0 : Vec ℓ)) '' (∅ : Finset (Fin 0))) := by
    simpa using hs
  have := card_shares_eq (fun _ : Fin 0 => (0 : Vec ℓ)) s ∅ hspan (fun _ => 0)
  simpa [consistent] using this

/-- **Lemma 3.13 (second part), distributional form.** The probability that a
uniformly random `u` on the hyperplane `⟨u,s⟩ = b` produces the share pattern `y`
on `U` does not depend on `b`. -/
theorem share_distribution_indep (A : Fin M → Vec ℓ) (s : Vec ℓ) (hs0 : s ≠ 0)
    (U : Finset (Fin M)) (hs : s ∉ Submodule.span (ZMod 2) (A '' U)) (y : Fin M → ZMod 2) :
    ((consistent A s U y 0).card : ℚ) / (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 0).card =
      ((consistent A s U y 1).card : ℚ) / (Finset.univ.filter fun u : Vec ℓ => u ⬝ᵥ s = 1).card := by
  rw [card_shares_eq A s U hs y, card_hyperplane_eq s hs0]

/-! ### The sampler used by the implementation -/

/-- The implementation's sampler: given a uniform `u`, flip coordinate `p` if the
message bit is wrong. -/
def sampler (s : Vec ℓ) (p : Fin ℓ) (b : ZMod 2) (u : Vec ℓ) : Vec ℓ :=
  if u ⬝ᵥ s = b then u else u + Pi.single p 1

/-- The sampler always lands on the hyperplane `⟨v, s⟩ = b`. -/
theorem sampler_correct (s : Vec ℓ) (p : Fin ℓ) (hp : s p = 1) (b : ZMod 2) (u : Vec ℓ) :
    sampler s p b u ⬝ᵥ s = b := by
  unfold sampler
  split_ifs with h
  · exact h
  · rw [add_dotProduct, single_dotProduct, hp, one_mul]
    generalize u ⬝ᵥ s = x at h ⊢
    revert x b; decide

/-- Every point `v` of the hyperplane has exactly two sampler preimages, `v` and
`v + e_p`. Hence a uniform input gives a uniform output on the hyperplane. -/
theorem sampler_fiber_card (s : Vec ℓ) (p : Fin ℓ) (hp : s p = 1) (b : ZMod 2) (v : Vec ℓ)
    (hv : v ⬝ᵥ s = b) :
    (Finset.univ.filter fun u => sampler s p b u = v).card = 2 := by
  have hflip : (v + Pi.single p 1) ⬝ᵥ s ≠ b := by
    rw [add_dotProduct, single_dotProduct, hp, one_mul, hv]
    have key : ∀ x : ZMod 2, x + 1 ≠ x := by decide
    exact key b
  have hne : v ≠ v + Pi.single p 1 := by
    intro h
    have := congr_fun h p
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    revert this; generalize v p = x; revert x; decide
  have hinv : v + Pi.single p 1 + Pi.single p 1 = v := add_add_self v _
  rw [show (Finset.univ.filter fun u => sampler s p b u = v) = {v, v + Pi.single p 1} by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, sampler]
    constructor
    · intro h
      split_ifs at h with hu
      · exact Or.inl h
      · right; rw [← h, add_add_self]
    · rintro (rfl | rfl)
      · simp [hv]
      · rw [if_neg hflip, hinv]]
  exact Finset.card_pair hne

end MerkleWE
