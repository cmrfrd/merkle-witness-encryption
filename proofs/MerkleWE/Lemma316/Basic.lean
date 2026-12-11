import MerkleWE.Sharing

/-!
# The gap reduction: parameters, index maps, quadratic forms (Lemma 3.16, App. A.1)

The foundation of the Lemma 3.16 section: the data of Song's binary affine system
(ePrint 2026/1655, "song.txt"), as used by the WE paper's App. A.1 (Guan–Yogev,
ePrint 2026/3124).

* `Params`: Song's integers `n`, `r`, `d`, `c` and the four budgets of
  **Definition 3.5** (`Wsyn`, `Wiso`, `Wind`, `Wdeg`), the moment threshold
  `κ = d^r` (§3.4), the admissible coordinate bound `Pmax = 2·Wsyn·(d−1)`
  (**Definition 3.6**), the column count `M = (n+1)²q^{r+1}` (Eq. (2)), and the
  thresholds `R₀ = κ(q − Wdeg)` (Song §4/§7) and `R₁ = q(n+1)²` (Eq. (3)).
* `ind` and `lift`: **Definition 3.1** (index map and bounded lift). `lift` is
  the greedy expansion from the highest base-`d` position down, by structural
  recursion on the length `r`. Figure 2 is checked by `decide` below.
* `Params.Padm` (**Definition 3.6**), `Params.rep` (the representatives `p^{(k)}`
  of **Definition 3.9**, `lift_{2Wsyn}`), `Params.liftW` (the row and column
  lifts `lift_{Wsyn}` of Definition 3.6 / §4).
* `Form`, `Form.eval`, `QuadSat`: the homogeneous quadratic forms of §3.3 and
  **Lemma 3.2** (satisfiability by some `z = (1, x)`).
* `bit` and `enc`: the cast `𝔽₂ → R` and the assignment encoding
  `enc(x) = Σ yᵢ xᵢ` of §3.4.

All the index maps and the parameter arithmetic are computable, so the golden
exporters can `#eval` them.
-/

namespace MerkleWE.Lemma316

open Finset

/-! ## Parameters (Definition 3.5) -/

/-- Song's parameters (§3.4–§3.5): `n` variables, `r` label coordinates, base `d`
(a power of two in Song) and extension degree `c = [E : K]`. The field size `q`
is the cardinality of the base field `K` and is passed separately. -/
structure Params where
  /-- Number of Boolean variables `n` (the WE paper's `v`). -/
  n : ℕ
  /-- Number of label coordinates `r`. -/
  r : ℕ
  /-- The base `d` of the index map. -/
  d : ℕ
  /-- The extension degree `c = [E : K]`. -/
  c : ℕ
  deriving DecidableEq, Repr

namespace Params

variable (P : Params)

/-- **Definition 3.5.** The synchronization factor `W_syn = n + 2`. -/
def Wsyn : ℕ := P.n + 2

/-- §3.4. The moment threshold `κ = d^r`. -/
def kappa : ℕ := P.d ^ P.r

/-- **Definition 3.5.** The isolation-window length `W_iso = W_syn(κ − 1) + 1`. -/
def Wiso : ℕ := P.Wsyn * (P.kappa - 1) + 1

/-- **Definition 3.5.** The largest exposed moment index `W_ind = 2W_syn(κ − 1)`. -/
def Wind : ℕ := 2 * P.Wsyn * (P.kappa - 1)

/-- **Definition 3.5.** The degree budget `W_deg = 2rW_syn(d − 1)(c − 1)`. -/
def Wdeg : ℕ := 2 * P.r * P.Wsyn * (P.d - 1) * (P.c - 1)

/-- **Definition 3.6.** The bound `2W_syn(d − 1)` on every coordinate of an
admissible multi-index (the WE paper's App. A.1 writes `P = Pmax + 1`). -/
def Pmax : ℕ := 2 * P.Wsyn * (P.d - 1)

/-- **Eq. (2).** The number of table bits `M = (n+1)²q^{r+1}` for a field of size `q`. -/
def M (q : ℕ) : ℕ := (P.n + 1) ^ 2 * q ^ (P.r + 1)

/-- Song's soundness threshold `R₀ = κ(q − W_deg)` (natural-number subtraction). -/
def R0 (q : ℕ) : ℕ := P.kappa * (q - P.Wdeg)

/-- **Eq. (3), Lemma 3.13.** The completeness weight `R₁ = q(n+1)²`. -/
def R1 (q : ℕ) : ℕ := q * (P.n + 1) ^ 2

theorem Wsyn_def : P.Wsyn = P.n + 2 := rfl
theorem kappa_def : P.kappa = P.d ^ P.r := rfl
theorem Wiso_def : P.Wiso = P.Wsyn * (P.kappa - 1) + 1 := rfl
theorem Wind_def : P.Wind = 2 * P.Wsyn * (P.kappa - 1) := rfl
theorem Wdeg_def : P.Wdeg = 2 * P.r * P.Wsyn * (P.d - 1) * (P.c - 1) := rfl
theorem Pmax_def : P.Pmax = 2 * P.Wsyn * (P.d - 1) := rfl
theorem M_def (q : ℕ) : P.M q = (P.n + 1) ^ 2 * q ^ (P.r + 1) := rfl
theorem R0_def (q : ℕ) : P.R0 q = P.kappa * (q - P.Wdeg) := rfl
theorem R1_def (q : ℕ) : P.R1 q = q * (P.n + 1) ^ 2 := rfl

end Params

/-! ## Index map and bounded lift (Definition 3.1) -/

/-- **Definition 3.1.** The exponent index `ind(p) = Σ_h p_h d^h` of a multi-index
`p ∈ ℤ_{≥0}^r` (coordinate `h` has weight `d^h`). -/
def ind (d : ℕ) {r : ℕ} (p : Fin r → ℕ) : ℕ := ∑ h, p h * d ^ (h : ℕ)

theorem ind_def (d : ℕ) {r : ℕ} (p : Fin r → ℕ) : ind d p = ∑ h, p h * d ^ (h : ℕ) := rfl

/-- **Definition 3.1.** The bounded lift `lift_J(a) ∈ {0,…,J(d−1)}^r`: greedy from the
highest base-`d` position `h = r − 1` down to `0`, choosing
`p_h = min(J(d−1), ⌊a_h/d^h⌋)` and passing `a_{h−1} = a_h − p_h d^h` to the lower
positions. Coordinate `h` of the result is the paper's `p_h`. It is meant for
`0 ≤ a ≤ J(d^r − 1)`, where `ind (lift J d r a) = a` (proved in `Lift.lean`); outside
that range it is still defined, but no longer a lift. -/
def lift (J d : ℕ) : (r : ℕ) → ℕ → Fin r → ℕ
  | 0, _ => fun h => h.elim0
  | r + 1, a =>
    Fin.snoc (α := fun _ => ℕ) (lift J d r (a - min (J * (d - 1)) (a / d ^ r) * d ^ r))
      (min (J * (d - 1)) (a / d ^ r))

/-- One step of the greedy lift: the top coordinate is `min(J(d−1), ⌊a/d^r⌋)` and the
lower coordinates lift the remainder. -/
theorem lift_succ (J d r a : ℕ) :
    lift J d (r + 1) a =
      Fin.snoc (α := fun _ => ℕ) (lift J d r (a - min (J * (d - 1)) (a / d ^ r) * d ^ r))
        (min (J * (d - 1)) (a / d ^ r)) := rfl

/-- **Figure 2** of Song, base `d = 4`: `lift₃(129) = (1, 0, 8)` (coordinates `h = 0, 1, 2`). -/
theorem lift_figure2_d4 : lift 3 4 3 129 = ![1, 0, 8] := by decide

/-- **Figure 2** of Song, base `d = 8`: `lift₃(129) = (1, 0, 2)` (coordinates `h = 0, 1, 2`). -/
theorem lift_figure2_d8 : lift 3 8 3 129 = ![1, 0, 2] := by decide

/-- **Figure 2**, the index side: `ind₄(1, 0, 8) = 129 = ind₈(1, 0, 2)`. -/
theorem ind_figure2 : ind 4 ![1, 0, 8] = 129 ∧ ind 8 ![1, 0, 2] = 129 := by decide

namespace Params

variable (P : Params)

/-- **Definition 3.6.** The admissible multi-indices
`𝒫 = {p ∈ ℤ_{≥0}^r : p_h ≤ 2W_syn(d − 1) for all h}`, as a finset. -/
def Padm : Finset (Fin P.r → ℕ) := Fintype.piFinset fun _ => range (P.Pmax + 1)

@[simp]
theorem mem_Padm {p : Fin P.r → ℕ} : p ∈ P.Padm ↔ ∀ h, p h ≤ P.Pmax := by
  simp [Padm, Fintype.mem_piFinset]

/-- **Definition 3.9.** The fixed representative `p^{(k)} = lift_{2W_syn}(k)` of the
exponent `k` (`0 ≤ k ≤ W_ind`). -/
def rep (k : ℕ) : Fin P.r → ℕ := lift (2 * P.Wsyn) P.d P.r k

/-- Definition 3.6 / §4. The row and column lift `lift_{W_syn}(a)` (`0 ≤ a < W_iso`). -/
def liftW (a : ℕ) : Fin P.r → ℕ := lift P.Wsyn P.d P.r a

theorem rep_def (k : ℕ) : P.rep k = lift (2 * P.Wsyn) P.d P.r k := rfl
theorem liftW_def (a : ℕ) : P.liftW a = lift P.Wsyn P.d P.r a := rfl

end Params

/-! ## Quadratic forms (§3.3, Lemma 3.2) -/

/-- §3.3. A homogeneous quadratic form `h(z) = Σ h_{ij} z_i z_j` over `𝔽₂` in
`z = (z₀, …, z_n)`, given by the set of its monomials `(i, j)` (the front end only
produces monomials with `i ≤ j`). -/
abbrev Form (n : ℕ) := Finset (Fin (n + 1) × Fin (n + 1))

/-- §3.3. The value `h(z) = Σ_{(i,j) ∈ h} z_i z_j ∈ 𝔽₂` of a form. -/
def Form.eval {n : ℕ} (h : Form n) (z : Fin (n + 1) → ZMod 2) : ZMod 2 :=
  ∑ ij ∈ h, z ij.1 * z ij.2

theorem Form.eval_def {n : ℕ} (h : Form n) (z : Fin (n + 1) → ZMod 2) :
    h.eval z = ∑ ij ∈ h, z ij.1 * z ij.2 := rfl

/-- **Lemma 3.2** (the right-hand side). A list of forms is satisfiable when some
`x ∈ 𝔽₂ⁿ` makes `z = (1, x)` a common zero. -/
def QuadSat {n : ℕ} (Q : List (Form n)) : Prop :=
  ∃ x : Fin n → ZMod 2, ∀ h ∈ Q, h.eval (Fin.cons 1 x) = 0

/-! ## Bits and the assignment encoding (§3.4) -/

/-- The cast `𝔽₂ → R` into a ring of characteristic two, as a ring hom. This is the
plan's `bitK`, `bitE`, `bitL` (`bit K`, `bit E`, `bit L`). -/
def bit (R : Type*) [Ring R] [CharP R 2] : ZMod 2 →+* R := ZMod.castHom (dvd_refl 2) R

theorem bit_injective (R : Type*) [Ring R] [CharP R 2] : Function.Injective (bit R) :=
  ZMod.castHom_injective R

@[simp]
theorem bit_inj {R : Type*} [Ring R] [CharP R 2] {a b : ZMod 2} : bit R a = bit R b ↔ a = b :=
  (bit_injective R).eq_iff

@[simp]
theorem bit_eq_zero {R : Type*} [Ring R] [CharP R 2] {a : ZMod 2} : bit R a = 0 ↔ a = 0 := by
  rw [← map_zero (bit R), bit_inj]

@[simp]
theorem bit_eq_one {R : Type*} [Ring R] [CharP R 2] {a : ZMod 2} : bit R a = 1 ↔ a = 1 := by
  rw [← map_one (bit R), bit_inj]

/-- Casting a bit into `R` and then along an algebra map `R → S` is casting it into `S`. -/
@[simp]
theorem algebraMap_bit {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [CharP R 2] [CharP S 2]
    (a : ZMod 2) : algebraMap R S (bit R a) = bit S a :=
  RingHom.congr_fun (RingHom.ext_zmod ((algebraMap R S).comp (bit R)) (bit S)) a

/-- §3.4. The assignment encoding `enc(x) = Σ_{i} y_i x_i ∈ E` (Song's `y_{i+1}` is
`y i`). Song takes the `y_i` independent over `𝔽₂`, i.e. `enc y` injective. -/
def enc {n : ℕ} {E : Type*} [Ring E] [CharP E 2] (y : Fin n → E) (x : Fin n → ZMod 2) : E :=
  ∑ i, bit E (x i) * y i

theorem enc_def {n : ℕ} {E : Type*} [Ring E] [CharP E 2] (y : Fin n → E) (x : Fin n → ZMod 2) :
    enc y x = ∑ i, bit E (x i) * y i := rfl

end MerkleWE.Lemma316
