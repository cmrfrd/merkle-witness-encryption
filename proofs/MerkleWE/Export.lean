import MerkleWE.RustLayout

/-!
# Golden data for the Rust gadget test

This file is not imported by the library. Run it with

```sh
cd proofs && lake env lean MerkleWE/Export.lean > golden/gadget.txt
```

It prints the gadget matrix and target in the Rust layout
(`MerkleWE.RustLayout`) for three fixed circuits. The Rust test parses the file
and compares it with its own `reduce` output. For each circuit it prints:

```
circuit <name>
dims <rows> <cols>
target <one 0/1 character per row>
row <r> <sorted column indices c with a 1 in row r>
```

with one `row` line per row, in increasing order of `r`. The bits come from
`rustTarget` and `rustEntry`, which `rust_target_iff` and `rust_entry_iff` prove
are exactly the target `s` and the entries of the matrix `A` that the Scheme
theorems (`rust_scheme_correct`, `rust_scheme_sound`, …) are about. Here
`rows = n + 8g + 1` and `cols = 2(n + g) + 4g`.

The circuits:

* `not`: `n = 1`, `g = 1`; gate 0 is NOT (`op = fun a _ => !a`) with
  `inA = inB = 0`; output wire `1`.
* `and`: `n = 2`, `g = 1`; gate 0 is AND on wires `0`, `1`; output wire `2`.
* `xor_nand`: `n = 2`, `g = 2`; gate 0 is XOR on wires `0`, `1` (wire `2`),
  gate 1 is NAND on wires `2`, `0` (wire `3`); output wire `3`.
-/

namespace MerkleWE.Export

/-- (a) One NOT gate: wire `1 = ¬ wire 0`, output wire `1`. -/
def notC : Circuit where
  n := 1
  g := 1
  op := fun _ a _ => !a
  inA := fun _ => 0
  inB := fun _ => 0
  hA := by decide
  hB := by decide
  out := ⟨1, by decide⟩

/-- (b) One AND gate: wire `2 = wire 0 ∧ wire 1`, output wire `2`. -/
def andC : Circuit where
  n := 2
  g := 1
  op := fun _ a b => a && b
  inA := fun _ => 0
  inB := fun _ => 1
  hA := by decide
  hB := by decide
  out := ⟨2, by decide⟩

/-- (c) Wire `2 = XOR(wire 0, wire 1)`, wire `3 = NAND(wire 2, wire 0)`,
output wire `3`. -/
def xorNandC : Circuit where
  n := 2
  g := 2
  op := fun i a b => if (i : ℕ) = 0 then xor a b else !(a && b)
  inA := fun i => if (i : ℕ) = 0 then 0 else 2
  inB := fun i => if (i : ℕ) = 0 then 1 else 0
  hA := by decide
  hB := by decide
  out := ⟨3, by decide⟩

/-- The golden-file block of a circuit in the Rust layout. -/
def render (name : String) (C : Circuit) : String :=
  let rows := C.n + 8 * C.g + 1
  let cols := 2 * (C.n + C.g) + 4 * C.g
  let tgt := String.join ((List.range rows).map fun r => if rustTarget C r then "1" else "0")
  let rowLine := fun r =>
    let cs := (List.range cols).filter fun c => rustEntry C r c
    "row " ++ toString r ++ String.join (cs.map fun c => " " ++ toString c) ++ "\n"
  "circuit " ++ name ++ "\n" ++
    "dims " ++ toString rows ++ " " ++ toString cols ++ "\n" ++
    "target " ++ tgt ++ "\n" ++
    String.join ((List.range rows).map rowLine)

#eval IO.print (render "not" notC ++ render "and" andC ++ render "xor_nand" xorNandC)

end MerkleWE.Export
