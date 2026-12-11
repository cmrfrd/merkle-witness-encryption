import MerkleWE.Lemma316.Params

/-!
# Golden data for the gap reduction's parameters (Lemma 3.16, Song's Theorem 7.1)

This file is not imported by the library. Run it with

```sh
cd proofs && lake env lean MerkleWE/Lemma316/ExportParams.lean > golden/gap.txt
```

It prints, in decimal, two kinds of lines.

```
gap v=.. r=.. B=.. d=.. q=.. c=.. kappa=.. Wsyn=.. Wiso=.. Wind=.. Wdeg=.. Pmax=.. M=.. k=.. R0=.. K=..
system n=.. q=.. c=.. d=.. r=.. kappa=.. Wsyn=.. Wiso=.. Wind=.. Wdeg=.. Pmax=.. M=.. R1=.. R0=..
```

* `gap`: the Lemma 3.16 instance of the gap reduction for the inputs `(v, r, B)`
  (`MerkleWE.Inputs`, with `n = v`, `λ = 128`, `w = 64`, `a = 1`, none of which affect the
  printed values): `d`, `q`, `M`, `k`, `K` of `Theorem41.lean`, `c = gapC p`, and the
  budgets `κ`, `W_syn`, `W_iso`, `W_ind`, `W_deg`, `P_max` and `R₀ = κ(q − W_deg)` of
  `gapParams p` (`Params.lean`, `Basic.lean`).
* `system`: the budgets of `Params ⟨n, r, d, c⟩` (`Basic.lean`) over a field of size `q`,
  with `M = (n+1)²q^{r+1}`, `R₁ = q(n+1)²` and `R₀ = κ(q − W_deg)` (natural-number
  subtraction, so `R0=0` when `W_deg ≥ q`).

Every number is computed by the library definitions; nothing is re-implemented here.
-/

namespace MerkleWE.Lemma316.ExportParams

open MerkleWE MerkleWE.Lemma316

/-- One `gap` line for the inputs `(v, r, B)`. -/
def gapLine (v r B : ℕ) : String :=
  let p : Inputs := ⟨v, v, 128, 64, r, B, 1⟩
  let P := gapParams p
  s!"gap v={v} r={r} B={B} d={p.d} q={p.q} c={gapC p} kappa={P.kappa} Wsyn={P.Wsyn} " ++
    s!"Wiso={P.Wiso} Wind={P.Wind} Wdeg={P.Wdeg} Pmax={P.Pmax} M={p.M} k={p.k} " ++
    s!"R0={P.R0 p.q} K={p.K}"

/-- One `system` line for Song's parameters `(n, q, c, d, r)`. -/
def systemLine (n q c d r : ℕ) : String :=
  let P : Params := ⟨n, r, d, c⟩
  s!"system n={n} q={q} c={c} d={d} r={r} kappa={P.kappa} Wsyn={P.Wsyn} Wiso={P.Wiso} " ++
    s!"Wind={P.Wind} Wdeg={P.Wdeg} Pmax={P.Pmax} M={P.M q} R1={P.R1 q} R0={P.R0 q}"

/-- All golden lines. -/
def golden : List String :=
  ([(4, 1, 3), (4, 2, 3), (5, 1, 3), (8, 1, 4), (16, 2, 3), (32, 1, 3), (64, 1, 3)].map
      fun (x : ℕ × ℕ × ℕ) => gapLine x.1 x.2.1 x.2.2) ++
  ([(4, 16, 1, 8, 1), (4, 16, 1, 32, 1), (4, 256, 2, 8, 1), (4, 16, 2, 2, 1), (2, 4, 1, 2, 2),
      (1, 16, 2, 2, 2), (3, 8, 1, 4, 1), (12, 64, 2, 2, 1)].map
      fun (x : ℕ × ℕ × ℕ × ℕ × ℕ) => systemLine x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

#eval IO.print (String.join (golden.map (· ++ "\n")))

end MerkleWE.Lemma316.ExportParams
