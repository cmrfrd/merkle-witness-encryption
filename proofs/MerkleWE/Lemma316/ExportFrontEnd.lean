import MerkleWE.Lemma316.FrontEnd.Encoding

/-!
# Golden data for the Rust front end of Lemma 3.16

This file is not imported by the library. Run it with

```sh
cd proofs && lake env lean MerkleWE/Lemma316/ExportFrontEnd.lean > golden/gap_frontend.txt
```

It prints the front end of Lemma 3.16 (WE paper App. A.1: the Tseitin 3-CNF, Song's §3.3
preprocessing and his Lemma 3.2 encoding; `MerkleWE.Lemma316.FrontEnd.CNF` and
`MerkleWE.Lemma316.FrontEnd.Encoding`) for seven fixed circuits, in the format of
`conventions.md`, one block per circuit:

```
circuit <name> inputs=<n> out=<out> gates=<tt>:<a>:<b>;…
clause c=<c> lits=<w><+|->,<w><+|->,<w><+|->      (one per clause of `gapCNF C`)
vars <gapVars C>
form mu=<μ> monos=<i>.<j>,…                         (one per form of `rawForms C`, sorted by (i, j))
assign x=<bits> sat=<0|1> z=<bits|-> back=<bits|->  (one per input, increasing)
end
```

* `tt = Σ op(α,β)·2^{2α+β}` is computed from the circuit's own `op`, and `a`, `b` are `inA`, `inB`,
  so the `circuit` line describes the Lean circuit exactly (NOT_A is 3, AND 8, XOR 6, NAND 7).
* Inputs `x ∈ {0,1}^n` are listed in increasing order of `x` read as a binary number with input 0
  as the most significant bit; the bit string lists input 0 first. `sat` is `C.eval x`. If `sat=1`,
  `z` is `z₁ … z_vars` of the honest assignment `rawEncode C x` (`z₀ = 1` omitted, no padding) and
  `back` is `rawDecode C` of it; otherwise both are `-`.

The circuits (`conventions.md`): `id` (1 input, no gates, out 0), `id2` (2 inputs, no gates,
out 1), `not` (gate `3:0:0`, out 1), `and` (gate `8:0:1`, out 2), `xor_nand` (gates `6:0:1` and
`7:0:2`, out 3), `contra` (gates `3:0:0` and `8:0:1`, out 2, i.e. `x ∧ ¬x`), `and_same` (gate
`8:0:0`, out 1).
-/

namespace MerkleWE.Lemma316.ExportFrontEnd

open MerkleWE MerkleWE.Lemma316

/-- `id`: one input, no gates, output wire `0`. -/
def idC : Circuit where
  n := 1
  g := 0
  op := fun i => i.elim0
  inA := fun i => i.elim0
  inB := fun i => i.elim0
  hA := fun i => i.elim0
  hB := fun i => i.elim0
  out := ⟨0, by decide⟩

/-- `id2`: two inputs, no gates, output wire `1`. -/
def id2C : Circuit where
  n := 2
  g := 0
  op := fun i => i.elim0
  inA := fun i => i.elim0
  inB := fun i => i.elim0
  hA := fun i => i.elim0
  hB := fun i => i.elim0
  out := ⟨1, by decide⟩

/-- `not`: wire `1 = NOT_A(wire 0, wire 0)`, output wire `1` (as `MerkleWE.Export.notC`). -/
def notC : Circuit where
  n := 1
  g := 1
  op := fun _ a _ => !a
  inA := fun _ => 0
  inB := fun _ => 0
  hA := by decide
  hB := by decide
  out := ⟨1, by decide⟩

/-- `and`: wire `2 = AND(wire 0, wire 1)`, output wire `2` (as `MerkleWE.Export.andC`). -/
def andC : Circuit where
  n := 2
  g := 1
  op := fun _ a b => a && b
  inA := fun _ => 0
  inB := fun _ => 1
  hA := by decide
  hB := by decide
  out := ⟨2, by decide⟩

/-- `xor_nand`: wire `2 = XOR(wire 0, wire 1)`, wire `3 = NAND(wire 0, wire 2)` (gates `6:0:1` and
`7:0:2` of `conventions.md`), output wire `3`. -/
def xorNandC : Circuit where
  n := 2
  g := 2
  op := fun i a b => if (i : ℕ) = 0 then xor a b else !(a && b)
  inA := fun _ => 0
  inB := fun i => if (i : ℕ) = 0 then 1 else 2
  hA := by decide
  hB := by decide
  out := ⟨3, by decide⟩

/-- `contra`: wire `1 = NOT_A(wire 0, wire 0)`, wire `2 = AND(wire 0, wire 1)`, output wire `2`
(`x ∧ ¬x`, unsatisfiable). -/
def contraC : Circuit where
  n := 1
  g := 2
  op := fun i a b => if (i : ℕ) = 0 then !a else a && b
  inA := fun _ => 0
  inB := fun i => if (i : ℕ) = 0 then 0 else 1
  hA := by decide
  hB := by decide
  out := ⟨2, by decide⟩

/-- `and_same`: wire `1 = AND(wire 0, wire 0)`, output wire `1`. -/
def andSameC : Circuit where
  n := 1
  g := 1
  op := fun _ a b => a && b
  inA := fun _ => 0
  inB := fun _ => 0
  hA := by decide
  hB := by decide
  out := ⟨1, by decide⟩

/-- Rust's truth-table integer `Σ op(α,β)·2^{2α+β}`. -/
def ttOf (f : Bool → Bool → Bool) : ℕ :=
  (if f false false then 1 else 0) + (if f false true then 2 else 0) +
    (if f true false then 4 else 0) + (if f true true then 8 else 0)

/-- A Boolean as `0`/`1`. -/
def boolStr (b : Bool) : String := if b then "1" else "0"

/-- A bit of `𝔽₂` as `0`/`1`. -/
def bitStr (a : ZMod 2) : String := if a = 1 then "1" else "0"

/-- A literal as `<wire>+` or `<wire>-`. -/
def litStr (l : Lit) : String := toString l.var ++ if l.pos then "+" else "-"

/-- The `gates=` field. -/
def gatesStr (C : Circuit) : String :=
  ";".intercalate ((List.finRange C.g).map fun i =>
    toString (ttOf (C.op i)) ++ ":" ++ toString (C.inA i) ++ ":" ++ toString (C.inB i))

/-- The monomials of a form, `i.j` sorted by `(i, j)`. -/
def monosStr (h : Finset (ℕ × ℕ)) : String :=
  ",".intercalate (((h.image toLex).sort (· ≤ ·)).map fun p =>
    toString (ofLex p).1 ++ "." ++ toString (ofLex p).2)

/-- Input number `k` of `n`, with input 0 as the most significant bit. -/
def inputOf (n k : ℕ) : Fin n → Bool := fun j => k.testBit (n - 1 - j)

/-- The golden-file block of a circuit. -/
def render (name : String) (C : Circuit) : String :=
  let header := "circuit " ++ name ++ " inputs=" ++ toString C.n ++ " out=" ++
    toString (C.out : ℕ) ++ " gates=" ++ gatesStr C ++ "\n"
  let clauses := String.join ((gapCNF C).zipIdx.map fun (cl, c) =>
    "clause c=" ++ toString c ++ " lits=" ++ litStr (cl 0) ++ "," ++ litStr (cl 1) ++ "," ++
      litStr (cl 2) ++ "\n")
  let vars := "vars " ++ toString (gapVars C) ++ "\n"
  let forms := String.join ((rawForms C).zipIdx.map fun (h, mu) =>
    "form mu=" ++ toString mu ++ " monos=" ++ monosStr h ++ "\n")
  let assigns := String.join ((List.range (2 ^ C.n)).map fun k =>
    let x := inputOf C.n k
    let xs := String.join ((List.finRange C.n).map fun j => boolStr (x j))
    if C.eval x then
      let z := rawEncode C x
      let zs := String.join ((List.range (gapVars C)).map fun i => bitStr (z (i + 1)))
      let back := rawDecode C z
      let bs := String.join ((List.finRange C.n).map fun j => boolStr (back j))
      "assign x=" ++ xs ++ " sat=1 z=" ++ zs ++ " back=" ++ bs ++ "\n"
    else "assign x=" ++ xs ++ " sat=0 z=- back=-\n")
  header ++ clauses ++ vars ++ forms ++ assigns ++ "end\n"

#eval IO.print (render "id" idC ++ render "id2" id2C ++ render "not" notC ++ render "and" andC ++
  render "xor_nand" xorNandC ++ render "contra" contraC ++ render "and_same" andSameC)

end MerkleWE.Lemma316.ExportFrontEnd
