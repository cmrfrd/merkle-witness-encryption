import MerkleWE.Gadget

/-!
# Sanity checks for the gadget on small circuits

Concrete instances of the definitions in `MerkleWE.Gadget`, checked by
evaluation (`decide`, or `decide +kernel` where well-founded recursion in
`Circuit.wireVal` blocks the elaborator's evaluator; neither uses
`native_decide` or extra axioms). They pin down the conventions shared with the
Rust implementation: column and row counts, which column sets are solutions,
and what `support` and `decode` compute.

* `notC`: one NOT gate, `n = 1`, `g = 1`, `inA = inB = 0` (the two input
  positions read the same wire, giving separate `A` and `B` consistency rows),
  output wire `1`. Here `M = 2·2 + 4 = 8`, `ℓ = 2 + 1 + 6 + 1 = 10`, and
  `k = n + 2g = 3`.
* `andC`: one AND gate on inputs `0` and `1`, output wire `2`.
-/

namespace MerkleWE.Examples

/-- One NOT gate: wire `1 = ¬ wire 0`, output wire `1`. -/
abbrev notC : Circuit where
  n := 1
  g := 1
  op := fun _ a _ => !a
  inA := fun _ => 0
  inB := fun _ => 0
  hA := fun _ => by omega
  hB := fun _ => by omega
  out := 1

/-- One AND gate: wire `2 = wire 0 ∧ wire 1`, output wire `2`. -/
abbrev andC : Circuit where
  n := 2
  g := 1
  op := fun _ a b => a && b
  inA := fun _ => 0
  inB := fun _ => 1
  hA := fun _ => by omega
  hB := fun _ => by omega
  out := 2

-- Sizes: `M = 2(n+g) + 4g` columns and `(n+g) + g + 6g + 1` rows.
example : Fintype.card (Col notC) = 8 := by decide
example : Fintype.card (Row notC) = 10 := by decide
example : Fintype.card (Col andC) = 10 := by decide

-- The circuit itself.
example : notC.eval (fun _ => false) = true := by decide +kernel
example : notC.eval (fun _ => true) = false := by decide +kernel
example : andC.eval (fun _ => true) = true := by decide +kernel

-- The honest support of the satisfying input `x₀ = 0` of the NOT circuit.
example : support notC (fun _ => false) =
    {Col.wire 0 false, Col.wire 1 true, Col.gate 0 false false} := by decide +kernel
example : IsSolution (C := notC) {Col.wire 0 false, Col.wire 1 true, Col.gate 0 false false} := by
  decide
example : decode notC {Col.wire 0 false, Col.wire 1 true, Col.gate 0 false false} =
    fun _ => false := by decide

-- The honest columns of the non-satisfying input `x₀ = 1` fail the `pin` row.
example : ¬ IsSolution (C := notC) {Col.wire 0 true, Col.wire 1 false, Col.gate 0 true true} := by
  decide
-- A gate record that disagrees with its input wire fails a consistency row.
example : ¬ IsSolution (C := notC) {Col.wire 0 false, Col.wire 1 true, Col.gate 0 true false} := by
  decide
-- With `inA = inB`, the `A` and `B` rows are separate: recording `(0, 1)` fails the `B` row.
example : ¬ IsSolution (C := notC) {Col.wire 0 false, Col.wire 1 true, Col.gate 0 false true} := by
  decide

-- AND: the all-ones assignment is a solution; any other labeling of the output fails.
example : IsSolution (support andC (fun _ => true)) := by decide +kernel
example : IsSolution (C := andC)
    {Col.wire 0 true, Col.wire 1 true, Col.wire 2 true, Col.gate 0 true true} := by decide
example : ¬ IsSolution (C := andC)
    {Col.wire 0 true, Col.wire 1 false, Col.wire 2 true, Col.gate 0 true true} := by decide

end MerkleWE.Examples
