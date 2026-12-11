import Mathlib

/-!
# Merkle puzzles: work and error of `Puz.Solve` (Definition 3.9, Lemma 3.10)

A puzzle with index `i` hides a bit `y` under a uniform key `z ∈ [D]`. Its check
hashes are `t_j = H(0, i, z, j)` for `j ∈ [h]` and its masked bit is
`c = H(1, i, z, 0) ⊕ y`. `Puz.Solve` scans the keys `0, 1, …, D - 1`, stops at
the least key whose `h` hashes all match, and unmasks `c` with that key.

## The model

Only the oracle answers at the inputs `(0, i, z', j)` matter for which key the
scan finds. For a fixed puzzle index, collect the `h` hashes of key `z'` into one
value `T z'` in a set of size `N = 2^{hλ}`; a uniformly random oracle makes the
table `T : Fin D → Fin N` uniform. The puzzle's tag is `T z`. The masks
`H(1, i, z', 0)` enter only through a function `mask : ℕ → Bool`.

* `scan test s k` tests keys `s, s + 1, …, s + k - 1` in order, stops at the
  first key passing `test`, and reports the key and the number of keys tested.
* `findKey T t = scan (keyTest T t) 0 D` is the first step of `Puz.Solve`;
  `solve` adds the unmasking step.

## Results

* `findKey_tests_le`, `solveQueries_le`: **Lemma 3.10, work.** The scan tests at
  most `D` keys, so `Puz.Solve` makes at most `hD + 1` oracle queries.
* `findKey_planted`, `solve_correct`: if no other key has the same tag as the
  planted key `z`, the scan returns `z` after exactly `z + 1 ≤ D` tests, and
  `Puz.Solve` returns `y`.
* `collision_card`: **Lemma 3.10, error (union bound).** Among all `N^D` tag
  tables, at most a `(D - 1)/N` fraction make another key collide with `z`:
  `#collisions · N ≤ (D - 1) · N^D`.
* `solve_error_card`, `solve_error_prob`: hence `Puz.Solve` errs on at most a
  `(D - 1)/N = (D - 1) · 2^{-hλ}` fraction of oracles.
-/

namespace MerkleWE

/-! ### Collisions -/

section Collision

variable {D N : ℕ}

/-- **Lemma 3.10, error (one term of the union bound).** For two distinct keys
`z' ≠ z`, exactly a `1/N` fraction of tag tables give
them the same tag: `#{T | T z' = T z} · N = N^D`. The bijection is
`(T, k) ↦ T[z' := k]`. -/
theorem card_tag_eq_mul (z z' : Fin D) (hne : z' ≠ z) :
    (Finset.univ.filter fun T : Fin D → Fin N => T z' = T z).card * N = N ^ D := by
  have h : ((Finset.univ.filter fun T : Fin D → Fin N => T z' = T z) ×ˢ
      (Finset.univ : Finset (Fin N))).card = (Finset.univ : Finset (Fin D → Fin N)).card := by
    apply Finset.card_nbij' (fun p => Function.update p.1 z' p.2)
      (fun T => (Function.update T z' (T z), T z'))
    · intro p _; exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro T _
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Finset.coe_univ, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true]
      rw [Function.update_self, Function.update_of_ne hne.symm]
    · rintro ⟨T, k⟩ hp
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Finset.coe_univ, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true] at hp
      simp only [Function.update_idem, Function.update_self, Function.update_of_ne hne.symm,
        Prod.mk.injEq, and_true]
      rw [← hp, Function.update_eq_self]
    · intro T _
      simp only [Function.update_idem, Function.update_eq_self]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Lemma 3.10, error (union bound).** For a fixed key `z`, the tag tables
under which some other key has the same tag as `z` number at most
`(D - 1) · N^{D-1}`: `#collisions · N ≤ (D - 1) · N^D`. With `N = 2^{hλ}`, this
is the error bound `(D - 1) · 2^{-hλ}`. -/
theorem collision_card (z : Fin D) :
    (Finset.univ.filter fun T : Fin D → Fin N => ∃ z' ≠ z, T z' = T z).card * N ≤
      (D - 1) * N ^ D := by
  have hsub : (Finset.univ.filter fun T : Fin D → Fin N => ∃ z' ≠ z, T z' = T z) ⊆
      (Finset.univ.erase z).biUnion fun z' => Finset.univ.filter fun T => T z' = T z := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨z', hne, h⟩ := hT
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    exact ⟨z', hne, h⟩
  calc (Finset.univ.filter fun T : Fin D → Fin N => ∃ z' ≠ z, T z' = T z).card * N
      ≤ ((Finset.univ.erase z).biUnion fun z' =>
          Finset.univ.filter fun T : Fin D → Fin N => T z' = T z).card * N :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ z' ∈ Finset.univ.erase z,
          (Finset.univ.filter fun T : Fin D → Fin N => T z' = T z).card) * N :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ z' ∈ Finset.univ.erase z,
          (Finset.univ.filter fun T : Fin D → Fin N => T z' = T z).card * N :=
        Finset.sum_mul _ _ _
    _ = ∑ _z' ∈ Finset.univ.erase z, N ^ D :=
        Finset.sum_congr rfl fun z' hz' => card_tag_eq_mul z z' (Finset.ne_of_mem_erase hz')
    _ = (D - 1) * N ^ D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

end Collision

/-! ### The scan of `Puz.Solve` -/

/-- Test keys `s, s + 1, …, s + k - 1` in order and stop at the first key that
passes `test`. Returns that key (or `none`) and the number of keys tested. -/
def scan (test : ℕ → Bool) : ℕ → ℕ → Option ℕ × ℕ
  | _, 0 => (none, 0)
  | s, k + 1 =>
    if test s then (some s, 1) else ((scan test (s + 1) k).1, (scan test (s + 1) k).2 + 1)

/-- Lemma 3.10 (work of `Puz.Solve`, Definition 3.9 step 1): the scan tests at
most `k` keys. -/
theorem scan_tests_le (test : ℕ → Bool) (s k : ℕ) : (scan test s k).2 ≤ k := by
  induction k generalizing s with
  | zero => simp [scan]
  | succ k ih =>
    simp only [scan]
    split_ifs
    · simp
    · simpa using ih (s + 1)

/-- Definition 3.9 (`Puz.Solve` step 1 finds the *least* matching key): if `z`
is the first key in the range to pass `test`, the scan returns `z`
after testing the `z - s + 1` keys `s, …, z`. -/
theorem scan_eq_of_first (test : ℕ → Bool) (z : ℕ) (hz : test z = true)
    (hfirst : ∀ z' < z, test z' = false) :
    ∀ s k, s ≤ z → z < s + k → scan test s k = (some z, z - s + 1) := by
  intro s k
  induction k generalizing s with
  | zero => intro h1 h2; omega
  | succ k ih =>
    intro h1 h2
    simp only [scan]
    by_cases hs : s = z
    · subst hs; rw [if_pos hz]; simp
    · rw [if_neg (by rw [hfirst s (by omega)]; decide), ih (s + 1) (by omega) (by omega)]
      simp only [Prod.mk.injEq, true_and]
      omega

section Solve

variable {D N : ℕ}

/-- The test of `Puz.Solve` for key `z'`: do its `h` hashes match the tag `t`? -/
def keyTest (T : Fin D → Fin N) (t : Fin N) (z' : ℕ) : Bool :=
  if h : z' < D then decide (T ⟨z', h⟩ = t) else false

/-- `Puz.Solve`, step 1: the least key in `[D]` whose hashes match the tag `t`,
and the number of keys tested. -/
def findKey (T : Fin D → Fin N) (t : Fin N) : Option ℕ × ℕ := scan (keyTest T t) 0 D

/-- `Puz.Solve`, step 2: unmask `c` with the key found, or `⊥` (`none`). -/
def solve (T : Fin D → Fin N) (mask : ℕ → Bool) (t : Fin N) (c : Bool) : Option Bool :=
  (findKey T t).1.map fun z => xor c (mask z)

/-- The oracle queries of `Puz.Solve` with `h` hashes per key: `h` per key tested
(at most; the implementation stops at the first mismatch), plus one to unmask
if a key is found. -/
def solveQueries (h : ℕ) (T : Fin D → Fin N) (t : Fin N) : ℕ :=
  h * (findKey T t).2 + if ((findKey T t).1).isSome then 1 else 0

/-- **Lemma 3.10, work.** `Puz.Solve` tests at most `D` keys. -/
theorem findKey_tests_le (T : Fin D → Fin N) (t : Fin N) : (findKey T t).2 ≤ D :=
  scan_tests_le _ 0 D

/-- **Lemma 3.10, work.** `Puz.Solve` makes at most `hD + 1` oracle queries. -/
theorem solveQueries_le (h : ℕ) (T : Fin D → Fin N) (t : Fin N) :
    solveQueries h T t ≤ h * D + 1 := by
  unfold solveQueries
  have h1 := Nat.mul_le_mul_left h (findKey_tests_le T t)
  split_ifs <;> omega

/-- **Lemma 3.10, the good event.** If no other key has the same tag as the
planted key `z`, the scan returns `z` after exactly `z + 1 ≤ D` tests. -/
theorem findKey_planted (T : Fin D → Fin N) (z : Fin D) (hcol : ∀ z' ≠ z, T z' ≠ T z) :
    findKey T (T z) = (some (z : ℕ), (z : ℕ) + 1) := by
  have hz : keyTest T (T z) z = true := by simp [keyTest]
  have hfirst : ∀ z' < (z : ℕ), keyTest T (T z) z' = false := by
    intro z' hz'
    have hD : z' < D := by omega
    simp only [keyTest, dif_pos hD, decide_eq_false_iff_not]
    exact hcol ⟨z', hD⟩ (fun h => by rw [Fin.ext_iff] at h; simp at h; omega)
  have := scan_eq_of_first (keyTest T (T z)) z hz hfirst 0 D (Nat.zero_le _) (by omega)
  simpa [findKey] using this

/-- **Lemma 3.10, the good event.** If no other key collides with the planted
key `z`, `Puz.Solve` recovers the hidden bit `y` from `c = y ⊕ mask z`. -/
theorem solve_correct (T : Fin D → Fin N) (mask : ℕ → Bool) (z : Fin D) (y : Bool)
    (hcol : ∀ z' ≠ z, T z' ≠ T z) : solve T mask (T z) (xor y (mask z)) = some y := by
  simp only [solve, findKey_planted T z hcol, Option.map_some, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false]

/-- **Lemma 3.10, error.** For any planted key `z`, bit `y` and masks,
`Puz.Solve` fails on at most `(D - 1) · N^{D-1}` of the `N^D` tag tables. -/
theorem solve_error_card (mask : ℕ → Bool) (z : Fin D) (y : Bool) :
    (Finset.univ.filter fun T : Fin D → Fin N =>
        solve T mask (T z) (xor y (mask z)) ≠ some y).card * N ≤ (D - 1) * N ^ D := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (collision_card z)
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  by_contra hno
  push Not at hno
  exact hT (solve_correct T mask z y hno)

/-- **Lemma 3.10, error, probability form.** Over a uniform tag table,
`Pr[Puz.Solve ≠ y] ≤ (D - 1)/N`, which is `(D - 1) · 2^{-hλ}` for `N = 2^{hλ}`. -/
theorem solve_error_prob (hN : 0 < N) (mask : ℕ → Bool) (z : Fin D) (y : Bool) :
    ((Finset.univ.filter fun T : Fin D → Fin N =>
        solve T mask (T z) (xor y (mask z)) ≠ some y).card : ℝ) / (N : ℝ) ^ D ≤
      ((D - 1 : ℕ) : ℝ) / N := by
  have h := solve_error_card (N := N) mask z y
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hND : (0 : ℝ) < (N : ℝ) ^ D := by positivity
  rw [div_le_div_iff₀ hND hNr]
  have : ((Finset.univ.filter fun T : Fin D → Fin N =>
        solve T mask (T z) (xor y (mask z)) ≠ some y).card * N : ℝ) ≤ ((D - 1 : ℕ) : ℝ) * N ^ D := by
    exact_mod_cast h
  linarith

end Solve

end MerkleWE
