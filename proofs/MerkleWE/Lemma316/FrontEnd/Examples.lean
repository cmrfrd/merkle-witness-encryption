import MerkleWE.Lemma316.FrontEnd.Encoding

/-!
# Lemma 3.16 front end: known answers

The known answers of `conventions.md` for the front end of Lemma 3.16 (WE paper App. A.1: Tseitin
3-CNF, Song's §3.3 preprocessing and Lemma 3.2 encoding), checked by evaluation. They pin the
conventions shared with the Rust implementation (`src/gap/`): clause order and padding, the
coordinates, the forms in order, and the honest assignment.

* `idC`: one input, no gates, output wire `0`. One clause `[0+,0+,0+]`, 4 variables, the forms
  `{00,01,02,04,12}`, `{04,34}`, then the ties `{01,02}`, `{01,03}`; the honest `z` of input `1` is
  `11110` (`z₀ … z₄`).
* `notC`: one input, one gate with table NOT_A on wires `(0, 0)`, output wire `1`. The clauses
  `[0+,1+,0+]`, `[0−,1−,0−]`, `[1+,1+,1+]` (the Tseitin clauses for `(α, β) = (0,1), (1,0)` are
  tautologies), 12 variables, 13 forms; the honest `z` of input `0` is `1010001001110`.

Everything is checked by evaluation with `decide`, or `decide +kernel` where the honest
assignment calls the well-founded `Circuit.wireVal` (as in `MerkleWE.Examples`); no compiled code
is trusted. The forms are compared as lists of `Finset`s, so the order of the list is checked
exactly and each form as a set of monomials.
-/

namespace MerkleWE.Lemma316.FrontEndExamples

open MerkleWE MerkleWE.Lemma316

/-- `id`: one input, no gates, output wire `0`. -/
abbrev idC : Circuit where
  n := 1
  g := 0
  op := fun i => i.elim0
  inA := fun i => i.elim0
  inB := fun i => i.elim0
  hA := fun i => i.elim0
  hB := fun i => i.elim0
  out := 0

/-- `not`: one input, gate `0` with table NOT_A (Rust's truth table `3`) on wires `(0, 0)`, output
wire `1`. -/
abbrev notC : Circuit where
  n := 1
  g := 1
  op := fun _ a _ => !a
  inA := fun _ => 0
  inB := fun _ => 0
  hA := fun _ => by omega
  hB := fun _ => by omega
  out := 1

/-! ### `id` -/

example : tseitin idC = [[⟨0, true⟩]] := by decide

example : gapCNF idC = [![⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩]] := by decide

example : gapVars idC = 4 := by decide

example : rawForms idC =
    [{(0, 0), (0, 1), (0, 2), (0, 4), (1, 2)}, {(0, 4), (3, 4)},
      {(0, 1), (0, 2)}, {(0, 1), (0, 3)}] := by decide

-- The honest `z₀ … z₄` of input `1`, then padding.
example : (List.range 6).map (rawEncode idC fun _ => true) = [1, 1, 1, 1, 0, 0] := by
  decide +kernel

example : rawDecode idC (rawEncode idC fun _ => true) = fun _ => true := by decide +kernel

/-! ### `not` -/

-- The four gate clauses (two of them tautologies), then the output clause.
example : tseitin notC =
    [[⟨0, true⟩, ⟨0, true⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨0, false⟩, ⟨1, true⟩],
      [⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨0, false⟩, ⟨1, false⟩],
      [⟨1, true⟩]] := by decide

example : gapCNF notC =
    [![⟨0, true⟩, ⟨1, true⟩, ⟨0, true⟩], ![⟨0, false⟩, ⟨1, false⟩, ⟨0, false⟩],
      ![⟨1, true⟩, ⟨1, true⟩, ⟨1, true⟩]] := by decide

example : gapVars notC = 12 := by decide

example : rawForms notC =
    [{(0, 0), (0, 1), (0, 2), (0, 4), (1, 2)}, {(0, 4), (3, 4)},
      {(0, 8), (5, 6)}, {(7, 8)},
      {(0, 0), (0, 9), (0, 10), (0, 12), (9, 10)}, {(0, 12), (11, 12)},
      {(0, 1), (0, 3)}, {(0, 1), (0, 5)}, {(0, 2), (0, 6)}, {(0, 1), (0, 7)},
      {(0, 2), (0, 9)}, {(0, 2), (0, 10)}, {(0, 2), (0, 11)}] := by decide

-- `#forms = 5·#clauses − #(wires that occur) = 15 − 2`.
example : (rawForms notC).length = 13 := by decide

-- `first(0) = 1`, `first(1) = 2`.
example : flatCoord (firstOcc (gapCNF notC) 0) = 1 ∧
    flatCoord (firstOcc (gapCNF notC) 1) = 2 := by decide

-- The honest `z₀ … z₁₂` of input `0`, then padding.
example : (List.range 14).map (rawEncode notC fun _ => false) =
    [1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0] := by decide +kernel

example : rawDecode notC (rawEncode notC fun _ => false) = fun _ => false := by decide +kernel

-- The honest assignment is a common zero (by the theorem, and by evaluation).
example : ∀ h ∈ rawForms notC, evalN h (rawEncode notC fun _ => false) = 0 :=
  rawEncode_spec notC (by decide +kernel)

example : ∀ h ∈ rawForms notC, evalN h (rawEncode notC fun _ => false) = 0 := by decide +kernel

-- On `Fin 13` (`v = gapVars notC = 12`): the witness map, a transported form, and the common
-- zero `(1, encodeWitness notC 12 0)`.
example : encodeWitness notC 12 (fun _ => false) = ![0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0] := by
  decide +kernel

example : toFinForm 12 {(0, 12), (11, 12)} = {(0, 12), (11, 12)} := by decide

example : ∀ h ∈ rawForms notC, ∑ ij ∈ toFinForm 12 h,
    (Fin.cons 1 (encodeWitness notC 12 fun _ => false) : Fin 13 → ZMod 2) ij.1 *
      (Fin.cons 1 (encodeWitness notC 12 fun _ => false) : Fin 13 → ZMod 2) ij.2 = 0 :=
  encodeWitness_spec notC le_rfl (by decide +kernel)

example : decodeWitness notC 12 (encodeWitness notC 12 fun _ => false) = fun _ => false := by
  decide +kernel

-- Input `1` does not satisfy `not`: under the wire values `(1, 0)` the output clause `[1+,1+,1+]`
-- is false, so its form `B₂ = z_aux·β̃₂` does not vanish at the encoded assignment.
example : notC.eval (fun _ => true) = false := by decide +kernel

example :
    evalN {(0, 12), (11, 12)} (quadEncode (gapCNF notC) (notC.wireVal fun _ => true)) = 1 := by
  decide +kernel

end MerkleWE.Lemma316.FrontEndExamples
