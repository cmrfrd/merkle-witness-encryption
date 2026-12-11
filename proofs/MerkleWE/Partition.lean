import Mathlib

/-!
# The one-hot parity argument

The circuit gadget (`MerkleWE.Gadget`) partitions its columns into *groups*:
one group per wire (the two columns "wire `w` is 0" and "wire `w` is 1") and
one group per gate (the four columns "gate `i` reads `(a, b)`"). Each group has
a row of the syndrome-decoding system with target `1`, so a solution `S` meets
every group in an odd number of columns.

This file proves the counting facts that follow from that, for an arbitrary
map `f : α → β` sending a column to its group:

* `partition_card`: if every fiber of `f` on `S` has odd size, then
  `|β| ≤ |S|` and `|S| ≡ |β| (mod 2)`.
* `partition_exact`: if moreover `|S| < |β| + 2`, every fiber has exactly one
  element. This is how a solution smaller than the soundness threshold
  `K = k + 2` is shown to be *one-hot*, so that it encodes a wire assignment.

These facts are not stated in the paper; they replace Song's soundness argument
(Lemma 3.16) for the simple gadget used by the implementation.
-/

namespace MerkleWE

variable {α β : Type*} [Fintype β] [DecidableEq β]

/-- Gadget soundness (Definition 3.15), counting step: summing the fiber sizes
over all groups gives `|S|`. -/
theorem card_eq_sum_fibers (f : α → β) (S : Finset α) :
    S.card = ∑ b, (S.filter fun a => f a = b).card :=
  Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_coe.2 (Finset.mem_univ (f a)))

/-- **One-hot parity (gadget soundness, Definition 3.15).** If every group meets
`S` in an odd number of elements, then `S` has at least one element per group,
and `|S|` has the parity of the number of groups. -/
theorem partition_card (f : α → β) (S : Finset α)
    (hodd : ∀ b, Odd (S.filter fun a => f a = b).card) :
    Fintype.card β ≤ S.card ∧ S.card % 2 = Fintype.card β % 2 := by
  have hsum := card_eq_sum_fibers f S
  constructor
  · -- Each odd fiber has at least one element.
    rw [hsum, Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun b _ => (hodd b).pos
  · -- Each odd fiber is `1` modulo `2`.
    rw [hsum, Finset.sum_nat_mod, Fintype.card_eq_sum_ones]
    congr 1
    exact Finset.sum_congr rfl fun b _ => Nat.odd_iff.1 (hodd b)

/-- **One-hot parity (gadget soundness with `K = k + 2`, Definition 3.15).** If every group meets
`S` in an odd number of elements and `|S| < |β| + 2`, then every group meets
`S` in exactly one element. -/
theorem partition_exact (f : α → β) (S : Finset α)
    (hodd : ∀ b, Odd (S.filter fun a => f a = b).card)
    (hS : S.card < Fintype.card β + 2) (b : β) :
    (S.filter fun a => f a = b).card = 1 := by
  set c : β → ℕ := fun b => (S.filter fun a => f a = b).card with hc
  -- The excess `c b - 1` of each fiber sums to `|S| - |β| < 2`.
  have hexcess : ∑ b', (c b' - 1) + Fintype.card β = S.card := by
    rw [card_eq_sum_fibers f S, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b' _ => Nat.sub_add_cancel (hodd b').pos
  have hle : c b - 1 ≤ ∑ b', (c b' - 1) :=
    Finset.single_le_sum (f := fun b' => c b' - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  -- An odd number whose excess over one is below two is one.
  obtain ⟨m, hm⟩ := hodd b
  change c b = 2 * m + 1 at hm
  change c b = 1
  omega

end MerkleWE
