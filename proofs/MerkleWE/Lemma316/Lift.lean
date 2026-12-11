import MerkleWE.Lemma316.Basic

/-!
# The bounded lift and the index map (Song, Definitions 3.1, 3.6, 3.9)

The arithmetic of the index maps behind the gap reduction (Song, ePrint 2026/1655), which the
WE paper (Guan–Yogev, ePrint 2026/3124) uses as **Lemma 3.16** (App. A.1).

* `lift_spec`: **Definition 3.1.** For `0 ≤ a ≤ J(d^r − 1)` the greedy lift
  `lift_J(a)` has coordinates at most `J(d − 1)` and `ind(lift_J(a)) = a` (Song's
  invariant `0 ≤ a_h ≤ J(d^{h+1} − 1)`).
* `ind_add`, `ind_zero`, `lift_zero`: linearity of `ind` and the lift of `0`.
* `ind_le_Wind`: **Definition 3.6.** Every admissible exponent `p ∈ 𝒫` has
  `ind(p) ≤ W_ind`.
* `rep_mem_Padm`, `ind_rep`: **Definition 3.9.** For `0 ≤ k ≤ W_ind` the representative
  `p^{(k)} = lift_{2W_syn}(k)` is admissible and has index `k`.
* `liftW_add_mem`: **Song §4** (the block matrix `U(X)`): for `a < W_iso` and `b < κ`,
  `lift(a) + lift(b) ∈ 𝒫` and `ind(lift(a) + lift(b)) = a + b`.

The only hypothesis is `1 ≤ d` (Song takes `d ≥ 2` a power of two); `ind_le_Wind` holds
for every `d`.
-/

namespace MerkleWE.Lemma316

open Finset

/-! ## The index map -/

/-- `ind` of the zero multi-index is `0`. -/
@[simp]
theorem ind_zero (d : ℕ) {r : ℕ} : ind d (0 : Fin r → ℕ) = 0 := by
  simp [ind]

/-- **Definition 3.1** (linearity of the index map): `ind(p + p') = ind(p) + ind(p')`. -/
theorem ind_add (d : ℕ) {r : ℕ} (p p' : Fin r → ℕ) : ind d (p + p') = ind d p + ind d p' := by
  simp only [ind, Pi.add_apply, add_mul, sum_add_distrib]

/-- `ind` of a multi-index extended by a top coordinate: `ind(q, p) = ind(q) + p·d^r`. -/
theorem ind_snoc (d : ℕ) {r : ℕ} (q : Fin r → ℕ) (p : ℕ) :
    ind d (Fin.snoc (α := fun _ => ℕ) q p) = ind d q + p * d ^ r := by
  simp [ind, Fin.sum_univ_castSucc]

/-- `ind` is monotone in each coordinate. -/
theorem ind_le_ind (d : ℕ) {r : ℕ} {p p' : Fin r → ℕ} (h : ∀ i, p i ≤ p' i) :
    ind d p ≤ ind d p' :=
  sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

/-- The geometric sum `(d − 1)·Σ_{h<r} d^h = d^r − 1` in `ℕ` (true for every `d`, including
`d = 0` where both sides vanish). -/
theorem pred_mul_geom_sum (d r : ℕ) : (d - 1) * ∑ h : Fin r, d ^ (h : ℕ) = d ^ r - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases r with _ | r <;> simp
  · rw [Fin.sum_univ_eq_sum_range (fun h => d ^ h), mul_comm]
    exact geom_sum_mul_of_one_le hd r

/-! ## The bounded lift (Definition 3.1) -/

/-- The lift of `0` is the zero multi-index. -/
@[simp]
theorem lift_zero (J d r : ℕ) : lift J d r 0 = 0 := by
  induction r with
  | zero => funext h; exact h.elim0
  | succ r ih =>
    rw [lift_succ]
    simp only [Nat.zero_div, Nat.zero_le, min_eq_right, zero_mul, Nat.sub_self, ih]
    funext h
    refine Fin.lastCases ?_ (fun i => ?_) h <;> simp

/-- The arithmetic step of Song's invariant: if `a ≤ J(d^{r+1} − 1)`, the remainder
`a − p·d^r` after the greedy choice `p = min(J(d−1), ⌊a/d^r⌋)` is at most `J(d^r − 1)`. -/
theorem lift_step_le {J d r a : ℕ} (hd : 1 ≤ d) (ha : a ≤ J * (d ^ (r + 1) - 1)) :
    a - min (J * (d - 1)) (a / d ^ r) * d ^ r ≤ J * (d ^ r - 1) := by
  have hD : 1 ≤ d ^ r := Nat.one_le_pow _ _ hd
  rcases le_total (J * (d - 1)) (a / d ^ r) with hp | hp
  · -- The cap is active: `a − J(d−1)d^r ≤ J(d^{r+1} − 1) − J(d−1)d^r = J(d^r − 1)`.
    rw [min_eq_left hp, Nat.sub_le_iff_le_add]
    have key : J * (d ^ (r + 1) - 1) = J * (d ^ r - 1) + J * (d - 1) * d ^ r := by
      have h1 : 1 ≤ d ^ (r + 1) := Nat.one_le_pow _ _ hd
      zify [hd, hD, h1]
      rw [pow_succ]
      ring
    omega
  · -- The cap is inactive: the remainder is `a mod d^r < d^r`.
    rw [min_eq_right hp]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp only [zero_mul, Nat.le_zero] at ha
      simp [ha]
    · have hmod : a - a / d ^ r * d ^ r = a % d ^ r := by
        rw [Nat.mod_eq_sub_div_mul, mul_comm]
      rw [hmod]
      have hlt : a % d ^ r < d ^ r := Nat.mod_lt _ hD
      calc a % d ^ r ≤ d ^ r - 1 := by omega
        _ ≤ J * (d ^ r - 1) := Nat.le_mul_of_pos_left _ hJ

/-- **Definition 3.1 (bounded lift).** For `1 ≤ d` and `0 ≤ a ≤ J(d^r − 1)`, the greedy
lift `lift_J(a)` represents `a` (`ind(lift_J(a)) = a`) and every coordinate is at most
`J(d − 1)`. -/
theorem lift_spec {J d r a : ℕ} (hd : 1 ≤ d) (ha : a ≤ J * (d ^ r - 1)) :
    ind d (lift J d r a) = a ∧ ∀ h, lift J d r a h ≤ J * (d - 1) := by
  induction r generalizing a with
  | zero =>
    simp only [pow_zero, Nat.sub_self, mul_zero, Nat.le_zero] at ha
    subst ha
    exact ⟨by simp [ind], fun h => h.elim0⟩
  | succ r ih =>
    obtain ⟨hind, hle⟩ := ih (lift_step_le hd ha)
    have hpa : min (J * (d - 1)) (a / d ^ r) * d ^ r ≤ a :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self a _)
    rw [lift_succ]
    refine ⟨?_, fun h => ?_⟩
    · rw [ind_snoc, hind]
      omega
    · refine Fin.lastCases ?_ (fun i => ?_) h
      · simp only [Fin.snoc_last]
        exact min_le_left _ _
      · simp only [Fin.snoc_castSucc]
        exact hle i

/-- `ind(lift_J(a)) = a` for `0 ≤ a ≤ J(d^r − 1)` (**Definition 3.1**). -/
theorem ind_lift {J d r a : ℕ} (hd : 1 ≤ d) (ha : a ≤ J * (d ^ r - 1)) :
    ind d (lift J d r a) = a :=
  (lift_spec hd ha).1

/-- The coordinates of `lift_J(a)` are at most `J(d − 1)` for `0 ≤ a ≤ J(d^r − 1)`
(**Definition 3.1**). -/
theorem lift_le {J d r a : ℕ} (hd : 1 ≤ d) (ha : a ≤ J * (d ^ r - 1)) (h : Fin r) :
    lift J d r a h ≤ J * (d - 1) :=
  (lift_spec hd ha).2 h

namespace Params

variable (P : Params)

/-! ## Budgets -/

/-- `1 ≤ W_syn`. -/
theorem one_le_Wsyn : 1 ≤ P.Wsyn := by
  rw [Wsyn]; omega

/-- `κ = d^r ≥ 1` when `d ≥ 1`. -/
theorem one_le_kappa (hd : 1 ≤ P.d) : 1 ≤ P.kappa :=
  Nat.one_le_pow _ _ hd

/-- `κ − 1 ≤ W_syn(κ − 1)`. -/
theorem kappa_sub_one_le : P.kappa - 1 ≤ P.Wsyn * (P.kappa - 1) :=
  Nat.le_mul_of_pos_left _ P.one_le_Wsyn

/-- `κ ≤ W_iso`. -/
theorem kappa_le_Wiso : P.kappa ≤ P.Wiso := by
  have := P.kappa_sub_one_le
  rw [Wiso]; omega

/-- **Definition 3.5.** `W_ind = 2·W_syn·(d^r − 1)`, the range of `lift_{2W_syn}`. -/
theorem Wind_eq : P.Wind = 2 * P.Wsyn * (P.d ^ P.r - 1) := rfl

/-- `P_max = 2·W_syn·(d − 1)`, the coordinate bound of `lift_{2W_syn}`. -/
theorem Pmax_eq : P.Pmax = 2 * P.Wsyn * (P.d - 1) := rfl

/-! ## Admissible multi-indices and representatives (Definitions 3.6, 3.9) -/

/-- **Definition 3.6.** Every admissible multi-index has exponent index at most `W_ind`:
`ind(p) ≤ Σ_h 2W_syn(d−1)d^h = 2W_syn(d^r − 1)`. -/
theorem ind_le_Wind {p : Fin P.r → ℕ} (hp : p ∈ P.Padm) : ind P.d p ≤ P.Wind := by
  rw [mem_Padm] at hp
  calc ind P.d p ≤ ind P.d (fun _ => P.Pmax) := ind_le_ind _ hp
    _ = P.Wind := by
      rw [ind, ← mul_sum, Wind, Pmax, kappa, mul_assoc, pred_mul_geom_sum]

/-- The zero multi-index is admissible. -/
@[simp]
theorem zero_mem_Padm : (0 : Fin P.r → ℕ) ∈ P.Padm := by
  simp

/-- **Definition 3.9.** For `0 ≤ k ≤ W_ind`, the representative `p^{(k)}` is admissible. -/
theorem rep_mem_Padm (hd : 1 ≤ P.d) {k : ℕ} (hk : k ≤ P.Wind) : P.rep k ∈ P.Padm := by
  rw [mem_Padm]
  exact fun h => lift_le hd hk h

/-- **Definition 3.9.** For `0 ≤ k ≤ W_ind`, the representative `p^{(k)}` has index `k`. -/
theorem ind_rep (hd : 1 ≤ P.d) {k : ℕ} (hk : k ≤ P.Wind) : ind P.d (P.rep k) = k :=
  ind_lift hd hk

/-- The representative of the exponent `0` is the zero multi-index. -/
@[simp]
theorem rep_zero : P.rep 0 = 0 :=
  lift_zero _ _ _

/-- The row/column lift of `0` is the zero multi-index. -/
@[simp]
theorem liftW_zero : P.liftW 0 = 0 :=
  lift_zero _ _ _

/-- §4. For `a < W_iso`, `lift(a) = lift_{W_syn}(a)` represents `a` and has coordinates at
most `W_syn(d − 1)`. -/
theorem liftW_spec (hd : 1 ≤ P.d) {a : ℕ} (ha : a < P.Wiso) :
    ind P.d (P.liftW a) = a ∧ ∀ h, P.liftW a h ≤ P.Wsyn * (P.d - 1) := by
  apply lift_spec hd
  rw [Wiso, kappa] at ha
  omega

/-- **Song §4** (well-definedness of `U(X)`). For `a < W_iso` and `b < κ`, the sum
`lift(a) + lift(b)` is admissible and `ind(lift(a) + lift(b)) = a + b`. -/
theorem liftW_add_mem (hd : 1 ≤ P.d) {a b : ℕ} (ha : a < P.Wiso) (hb : b < P.kappa) :
    P.liftW a + P.liftW b ∈ P.Padm ∧ ind P.d (P.liftW a + P.liftW b) = a + b := by
  have hb' : b < P.Wiso := hb.trans_le P.kappa_le_Wiso
  obtain ⟨hia, hla⟩ := P.liftW_spec hd ha
  obtain ⟨hib, hlb⟩ := P.liftW_spec hd hb'
  refine ⟨?_, by rw [ind_add, hia, hib]⟩
  rw [mem_Padm]
  intro h
  have := hla h
  have := hlb h
  have h2 : 2 * P.Wsyn * (P.d - 1) = P.Wsyn * (P.d - 1) + P.Wsyn * (P.d - 1) := by ring
  simp only [Pi.add_apply, Pmax, h2]
  omega

end Params

end MerkleWE.Lemma316
