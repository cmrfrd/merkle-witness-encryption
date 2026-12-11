import MerkleWE.Theorem41

/-!
# Golden data for the Theorem 4.1 parameters

This file is not imported by the library. Run it with

```sh
cd proofs && lake env lean MerkleWE/ExportTheorem41.lean > golden/theorem41.txt
```

It prints, in decimal, the parameters of `MerkleWE.Theorem41` for fixed inputs,
the §4.4 parameter choices `chooseR`/`chooseB`, and the least degree of `T` for
`ε = 1/2`, `a = 1`. The lines are:

```
theorem41 v=.. n=.. lam=.. w=.. r=.. B=.. a=.. d=.. q=.. M=.. k=.. K=.. T=.. h=.. tau=.. D=.. budget=.. eta=NUM/DEN cert_1_2=0|1 cert_1_4=0|1 cert_9_10=0|1
choose eps=NUM/DEN a=.. r=.. B=..
mindegree eps=1/2 a=1 degree=..
```

* `budget = ⌊KD/16⌋`.
* `eta` is the unreduced fraction `(Br − 3)/((B+2)(r+1+a) + 2)`.
* `cert_x_y` is `certificate p x y` (`ε = x/y`).
* `B=none` when `chooseB` is `none`.
* `mindegree`: the least degree `(B+2)(r+1+a) + 2` of `T` (as a polynomial in
  `v`, §4.4: `T = Θ(v^{(B+2)(r+1+a)+2})`) over `1 ≤ r ≤ 30`, `3 ≤ B ≤ 200`
  with `η > 1 − ε`, for `ε = 1/2` and `a = 1`. The comparison `η > 1 − ε` is
  done in natural numbers: `den·(Br − 3) > (den − num)·((B+2)(r+1+a) + 2)`.
-/

namespace MerkleWE.ExportTheorem41

open Inputs

/-- `0` or `1`. -/
def bit (b : Bool) : String := if b then "1" else "0"

/-- One `theorem41` line. -/
def line (v n lam w r B a : ℕ) : String :=
  let p : Inputs := ⟨v, n, lam, w, r, B, a⟩
  s!"theorem41 v={v} n={n} lam={lam} w={w} r={r} B={B} a={a} d={p.d} q={p.q} M={p.M} " ++
    s!"k={p.k} K={p.K} T={p.T} h={p.h} tau={p.tau} D={p.D} budget={p.K * p.D / 16} " ++
    s!"eta={B * r - 3}/{(B + 2) * (r + 1 + a) + 2} cert_1_2={bit (p.certificate 1 2)} " ++
    s!"cert_1_4={bit (p.certificate 1 4)} cert_9_10={bit (p.certificate 9 10)}"

/-- One `choose` line. -/
def chooseLine (num den a : ℕ) : String :=
  let r := chooseR num den a
  let B := match chooseB num den a r with
    | some B => toString B
    | none => "none"
  s!"choose eps={num}/{den} a={a} r={r} B={B}"

/-- `η > 1 − num/den`, in natural numbers. -/
def etaGt (num den r a B : ℕ) : Bool :=
  (den - num) * ((B + 2) * (r + 1 + a) + 2) < den * (B * r - 3)

/-- The least degree `(B+2)(r+1+a) + 2` over `1 ≤ r ≤ 30`, `3 ≤ B ≤ 200` with
`η > 1 − num/den`. -/
def minDegree (num den a : ℕ) : Option ℕ :=
  let degs := (List.range 31).flatMap fun r => (List.range 201).filterMap fun B =>
    if 1 ≤ r ∧ 3 ≤ B ∧ etaGt num den r a B = true then some ((B + 2) * (r + 1 + a) + 2) else none
  degs.min?

/-- All golden lines. -/
def golden : List String :=
  [line 2 2 128 64 1 3 1, line 4 4 128 64 1 3 1, line 5 1000 128 64 2 4 2,
    line 16 16 64 16 3 19 1, line 100 3000 128 64 5 8 1, line 65536 65536 128 64 3 19 1,
    line 32768 32768 128 64 3 19 1] ++
  ([(1, 2), (1, 3), (1, 10), (9, 10)].flatMap fun (e : ℕ × ℕ) =>
    [1, 2, 3].map fun a => chooseLine e.1 e.2 a) ++
  [s!"mindegree eps=1/2 a=1 degree={(minDegree 1 2 1).getD 0}"]

#eval IO.print (String.join (golden.map (· ++ "\n")))

end MerkleWE.ExportTheorem41
