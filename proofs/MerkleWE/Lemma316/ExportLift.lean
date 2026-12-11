import MerkleWE.Lemma316.Basic

/-!
# Golden data for the bounded lift (Song, Definition 3.1)

This file is not imported by the library. Run it with

```sh
cd proofs && lake env lean MerkleWE/Lemma316/ExportLift.lean > golden/gap_lift.txt
```

It prints one line per lift `lift_J(a) ∈ {0, …, J(d−1)}^r` (`MerkleWE.Lemma316.lift`,
`Basic.lean`):

```
lift J=.. d=.. r=.. a=.. p=p_0,…,p_{r−1}
```

for every `0 ≤ a ≤ J(d^r − 1)` and `(J, d, r)` in `(1,2,3)`, `(2,4,2)`, `(3,4,3)`, `(8,2,2)`,
`(2,2,3)`, in increasing `a`; and for `(J, d, r) = (3, 8, 3)` only `a ∈ {0, 1, 129, 1533}`.
The coordinates are listed from `h = 0` up (Figure 2: `lift J=3 d=4 r=3 a=129 p=1,0,8`).
-/

namespace MerkleWE.Lemma316.ExportLift

open MerkleWE.Lemma316

/-- One `lift` line. -/
def line (J d r a : ℕ) : String :=
  let p := lift J d r a
  let coords := ",".intercalate ((List.finRange r).map fun h => toString (p h))
  s!"lift J={J} d={d} r={r} a={a} p={coords}"

/-- The lines for every `a ≤ J(d^r − 1)`. -/
def allLines (J d r : ℕ) : List String :=
  (List.range (J * (d ^ r - 1) + 1)).map (line J d r)

/-- All golden lines. -/
def golden : List String :=
  ([(1, 2, 3), (2, 4, 2), (3, 4, 3), (8, 2, 2), (2, 2, 3)].flatMap
      fun (x : ℕ × ℕ × ℕ) => allLines x.1 x.2.1 x.2.2) ++
  [0, 1, 129, 1533].map (line 3 8 3)

#eval IO.print (String.join (golden.map (· ++ "\n")))

end MerkleWE.Lemma316.ExportLift
