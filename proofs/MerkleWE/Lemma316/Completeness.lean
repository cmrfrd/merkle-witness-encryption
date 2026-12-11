import MerkleWE.Lemma316.System
import MerkleWE.Lemma316.Lift

/-!
# Completeness of the gap system (Song, Lemmas 3.3, 3.4, 3.13; WE paper Lemma 3.16, App. A.1)

The completeness half of the gap reduction (Song, ePrint 2026/1655, "song.txt"), which the WE
paper (Guan–Yogev, ePrint 2026/3124) uses for **Lemma 3.16** ("For completeness,
`Support(C, w)` returns … the support of the solution of weight at most `k` constructed in
the proof of [Son26, Lemma 3.13]", App. A.1).

* `axisPoly`, `aeval_axisPoly`, `natDegree_axisPoly_lt`, `axisPoly_unique`:
  **Lemma 3.3** (axis-wise interpolation). For a power basis `{1, ζ, …, ζ^{c−1}}` of `E`
  over `K`, every `e ∈ E` is `ψ(ζ)` for a unique `ψ ∈ K[X]` of degree `< c`. The axis
  polynomials are `P_{x,h} = axisPoly pb (enc(x)^{d^h})`.
* `lemma_3_4`: **Lemma 3.4** (multi-axis exponent reconstruction):
  `∏_h P_{x,h}(ζ)^{p_h} = enc(x)^{ind(p)}`.
* `honestLabel`, `honest`: the honest table of the proof of **Lemma 3.13**: at each sample
  `s` the block of the label `ℓ_x(s) = (P_{x,0}(s), …, P_{x,r−1}(s))` is `zzᵀ` with
  `z = (1, x)`, and every other block is zero.
* `F_honest`, `u_honest`: the interpolants of the honest table are
  `F_{i,j,p} = zᵢzⱼ ∏_h P_{x,h}^{p_h}` (degree `≤ Σ_h p_h(c−1) ≤ W_deg < q`, so this
  polynomial is its own interpolant), and the moments are `u_{i,j,k} = zᵢzⱼ enc(x)^k`
  (Song's Eq. (4)).
* `honest_isSolution`: **Lemma 3.13** (the seven families hold). Completeness holds for
  every `y`; it needs no independence of the `yᵢ`.
* `honest_ne_zero_iff`, `existsUnique_honest_ne_zero`, `honest_support`, `honest_weight`,
  `honest_weight_le`: the support of the honest table (exactly one nonzero label per
  `(i, j, s)` with `zᵢ = zⱼ = 1`, the support the Rust `Support` returns), its weight
  `q · wt(z)²`, and **Eq. (3)**: the weight is at most `R₁ = q(n+1)²`.

Hypotheses: a power basis `pb` of `E` over `K` with `pb.dim = c` (Song's `ζ` is `pb.gen`),
`W_deg < q`, characteristic two, `d ≥ 1`, and that `(1, x)` is a common zero of the forms
(Lemma 3.2).
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-! ## Axis-wise interpolation (Lemma 3.3) -/

/-- **Lemma 3.3** (axis-wise interpolation). The polynomial `ψ ∈ K[X]` of degree `< c`
with `ψ(ζ) = e`, read off the coordinates of `e` in the power basis
`{1, ζ, …, ζ^{c−1}}` (`ζ = pb.gen`, `c = pb.dim`). Song's axis polynomial is
`P_{x,h} = axisPoly pb (enc(x)^{d^h})`. -/
noncomputable def axisPoly (pb : PowerBasis K E) (e : E) : K[X] :=
  ∑ i : Fin pb.dim, C (pb.basis.repr e i) * X ^ (i : ℕ)

theorem axisPoly_def (pb : PowerBasis K E) (e : E) :
    axisPoly pb e = ∑ i : Fin pb.dim, C (pb.basis.repr e i) * X ^ (i : ℕ) := rfl

/-- **Lemma 3.3** (existence). The axis polynomial of `e` evaluates to `e` at `ζ`. -/
@[simp]
theorem aeval_axisPoly (pb : PowerBasis K E) (e : E) : aeval pb.gen (axisPoly pb e) = e := by
  conv_rhs => rw [← pb.basis.sum_repr e]
  simp [axisPoly, map_sum, Algebra.smul_def, PowerBasis.coe_basis]

/-- **Lemma 3.3** (degree). The axis polynomial has degree `< c = pb.dim`. -/
theorem natDegree_axisPoly_lt (pb : PowerBasis K E) (e : E) :
    (axisPoly pb e).natDegree < pb.dim := by
  rcases eq_or_ne (axisPoly pb e) 0 with h | h
  · rw [h, natDegree_zero]
    exact pb.dim_pos
  · rw [natDegree_lt_iff_degree_lt h]
    exact degree_sum_fin_lt _

/-- **Lemma 3.3** (uniqueness). A polynomial of degree `< c` with value `e` at `ζ` is the
axis polynomial of `e`. -/
theorem axisPoly_unique {pb : PowerBasis K E} {e : E} {f : K[X]} (hf : f.natDegree < pb.dim)
    (he : aeval pb.gen f = e) : f = axisPoly pb e := by
  by_contra hne
  have h0 : f - axisPoly pb e ≠ 0 := sub_ne_zero.mpr hne
  have hroot : aeval pb.gen (f - axisPoly pb e) = 0 := by
    rw [map_sub, he, aeval_axisPoly, sub_self]
  have hle := pb.dim_le_natDegree_of_root h0 hroot
  have hlt : (f - axisPoly pb e).natDegree < pb.dim :=
    (natDegree_sub_le _ _).trans_lt (max_lt hf (natDegree_axisPoly_lt pb e))
  omega

/-! ## Multi-axis exponent reconstruction (Lemma 3.4) -/

variable [CharP E 2]

/-- **Lemma 3.4** (multi-axis exponent reconstruction). With the axis polynomials
`P_{x,h} = axisPoly pb (enc(x)^{d^h})` of Lemma 3.3,
`∏_{h<r} P_{x,h}(ζ)^{p_h} = enc(x)^{ind(p)}` for every `p ∈ ℤ_{≥0}^r`. -/
theorem lemma_3_4 (P : Params) (pb : PowerBasis K E) {n : ℕ} (y : Fin n → E)
    (x : Fin n → ZMod 2) (p : Fin P.r → ℕ) :
    ∏ h : Fin P.r, (aeval pb.gen (axisPoly pb (enc y x ^ P.d ^ (h : ℕ)))) ^ p h =
      enc y x ^ ind P.d p := by
  simp_rw [aeval_axisPoly, ← pow_mul]
  rw [prod_pow_eq_pow_sum, ind]
  simp_rw [mul_comm]

/-! ## The honest table (Lemma 3.13) -/

/-- **Lemma 3.13** (the honest label). `ℓ_x(s) = (P_{x,0}(s), …, P_{x,r−1}(s)) ∈ K^r`, with
the axis polynomials `P_{x,h} = axisPoly pb (enc(x)^{d^h})` of Lemma 3.3. -/
noncomputable def honestLabel (P : Params) (pb : PowerBasis K E) (y : Fin P.n → E)
    (x : Fin P.n → ZMod 2) (s : K) : Fin P.r → K :=
  fun h => (axisPoly pb (enc y x ^ P.d ^ (h : ℕ))).eval s

variable [DecidableEq K]

/-- **Lemma 3.13** (the honest table). With `z = (1, x)`: at each sample `s` the block of
the honest label `ℓ_x(s)` is `zzᵀ`, i.e. `T_{i,j,ℓ_x(s),s} = zᵢzⱼ`, and every other block is
zero. -/
noncomputable def honest (P : Params) (pb : PowerBasis K E) (y : Fin P.n → E)
    (x : Fin P.n → ZMod 2) : Cell P.n P.r K → ZMod 2 := fun c =>
  if c.2.2.1 = honestLabel P pb y x c.2.2.2 then
    (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) c.1 *
      (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) c.2.1
  else 0

section Honest

variable {P : Params} {pb : PowerBasis K E} {y : Fin P.n → E} {x : Fin P.n → ZMod 2}

theorem honest_apply (i j : Fin (P.n + 1)) (ℓ : Fin P.r → K) (s : K) :
    honest P pb y x (i, j, ℓ, s) =
      if ℓ = honestLabel P pb y x s then
        (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i * (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j
      else 0 := rfl

/-! ## The support of the honest table (Lemma 3.13) -/

/-- A bit is nonzero iff it is one. -/
private theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

/-- A product of bits is one iff both are one. -/
private theorem zmod2_mul_eq_one_iff (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b; decide

/-- The support of the honest table: `T_{i,j,ℓ,s} ≠ 0` iff `ℓ = ℓ_x(s)` and `zᵢ = zⱼ = 1`. -/
theorem honest_ne_zero_iff (i j : Fin (P.n + 1)) (ℓ : Fin P.r → K) (s : K) :
    honest P pb y x (i, j, ℓ, s) ≠ 0 ↔
      ℓ = honestLabel P pb y x s ∧ (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1 ∧
        (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j = 1 := by
  rw [honest_apply]
  split_ifs with h
  · rw [zmod2_ne_zero_iff, zmod2_mul_eq_one_iff]
    simp [h]
  · simp [h]

/-- **Lemma 3.13** ("exactly one block is nonzero at each sample point"). For `zᵢ = zⱼ = 1`
and every sample `s`, exactly one label `ℓ` (namely `ℓ_x(s)`) has `T_{i,j,ℓ,s} ≠ 0`. -/
theorem existsUnique_honest_ne_zero {i j : Fin (P.n + 1)}
    (hi : (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1)
    (hj : (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j = 1) (s : K) :
    ∃! ℓ, honest P pb y x (i, j, ℓ, s) ≠ 0 :=
  ⟨honestLabel P pb y x s, (honest_ne_zero_iff i j _ s).2 ⟨rfl, hi, hj⟩,
    fun _ h => ((honest_ne_zero_iff i j _ s).1 h).1⟩

/-- If `zᵢzⱼ = 0`, the honest table vanishes at every `(i, j, ℓ, s)`. -/
theorem honest_eq_zero_of_mul_eq_zero {i j : Fin (P.n + 1)}
    (h : (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i *
      (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j = 0)
    (ℓ : Fin P.r → K) (s : K) : honest P pb y x (i, j, ℓ, s) = 0 := by
  rw [honest_apply]
  split_ifs <;> simp [h]

variable [Fintype K]

/-! ## The weight of the honest table (Lemma 3.13, Eq. (3)) -/

/-- The support of the honest table, as a finset of cells: the cells `(i, j, ℓ_x(s), s)` with
`zᵢ = zⱼ = 1` (the support that the Rust side's `Support` returns). -/
theorem honest_support :
    univ.filter (fun c => honest P pb y x c ≠ 0) =
      ((univ.filter fun i => (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1) ×ˢ
          (univ.filter fun i => (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1) ×ˢ
          (univ : Finset K)).image
        fun t => (t.1, t.2.1, honestLabel P pb y x t.2.2, t.2.2) := by
  ext ⟨i, j, ℓ, s⟩
  simp only [mem_filter, mem_univ, true_and, honest_ne_zero_iff, mem_image, mem_product,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hℓ, hi, hj⟩
    exact ⟨i, j, s, ⟨hi, hj, trivial⟩, rfl, rfl, hℓ.symm, rfl⟩
  · rintro ⟨i', j', s', ⟨hi, hj, -⟩, rfl, rfl, hℓ, rfl⟩
    exact ⟨hℓ.symm, hi, hj⟩

/-- **Lemma 3.13** (the weight). The honest table has weight exactly `q · wt(z)²`, where
`wt(z) = #{i | zᵢ = 1}` and `q = |K|`. -/
theorem honest_weight :
    weight (honest P pb y x) =
      Fintype.card K * #{i | (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1} ^ 2 := by
  rw [weight, honest_support, card_image_of_injective, card_product, card_product, card_univ]
  · ring
  · rintro ⟨i, j, s⟩ ⟨i', j', s'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    rfl

/-- **Lemma 3.13, Eq. (3).** The honest table has weight at most `R₁ = q(n+1)²`. -/
theorem honest_weight_le : weight (honest P pb y x) ≤ P.R1 (Fintype.card K) := by
  rw [honest_weight, Params.R1]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  calc #{i | (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i = 1}
        ≤ #(univ : Finset (Fin (P.n + 1))) := card_filter_le _ _
    _ = P.n + 1 := by rw [card_univ, Fintype.card_fin]

variable [CharP K 2]

/-! ## The interpolants and moments of the honest table (Lemma 3.13) -/

/-- The read-out of the honest table (proof of **Lemma 3.13**):
`f_{i,j,p}(s) = zᵢzⱼ ∏_h P_{x,h}(s)^{p_h}`. -/
theorem fval_honest (i j : Fin (P.n + 1)) (p : Fin P.r → ℕ) (s : K) :
    fval i j p s (honest P pb y x) =
      bit K ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i *
          (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) *
        ∏ h, honestLabel P pb y x s h ^ p h := by
  rw [fval_apply]
  simp_rw [honest_apply, apply_ite (bit K), map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq' univ]
  simp

/-- The honest polynomial `zᵢzⱼ ∏_h P_{x,h}^{p_h}` of the proof of **Lemma 3.13**. -/
noncomputable def honestPoly (P : Params) (pb : PowerBasis K E) (y : Fin P.n → E)
    (x : Fin P.n → ZMod 2) (i j : Fin (P.n + 1)) (p : Fin P.r → ℕ) : K[X] :=
  C (bit K ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i *
      (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j)) *
    ∏ h : Fin P.r, axisPoly pb (enc y x ^ P.d ^ (h : ℕ)) ^ p h

/-- The honest polynomial interpolates the read-out of the honest table. -/
theorem eval_honestPoly (i j : Fin (P.n + 1)) (p : Fin P.r → ℕ) (s : K) :
    (honestPoly P pb y x i j p).eval s = fval i j p s (honest P pb y x) := by
  rw [fval_honest, honestPoly, eval_mul, eval_C, eval_prod]
  simp_rw [eval_pow]
  rfl

omit [DecidableEq K] [Fintype K] in
/-- The degree bound of **Lemma 3.13**: for `p ∈ 𝒫`, `deg (zᵢzⱼ ∏_h P_{x,h}^{p_h}) ≤
Σ_h p_h(c − 1) ≤ r·2W_syn(d − 1)·(c − 1) = W_deg`. -/
theorem natDegree_honestPoly_le (hc : pb.dim = P.c) (i j : Fin (P.n + 1)) {p : Fin P.r → ℕ}
    (hp : p ∈ P.Padm) : (honestPoly P pb y x i j p).natDegree ≤ P.Wdeg := by
  rw [Params.mem_Padm] at hp
  calc (honestPoly P pb y x i j p).natDegree
      ≤ (∏ h : Fin P.r, axisPoly pb (enc y x ^ P.d ^ (h : ℕ)) ^ p h).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ ∑ h : Fin P.r, (axisPoly pb (enc y x ^ P.d ^ (h : ℕ)) ^ p h).natDegree :=
        natDegree_prod_le _ _
    _ ≤ ∑ _h : Fin P.r, P.Pmax * (P.c - 1) := by
        refine sum_le_sum fun h _ => natDegree_pow_le.trans (Nat.mul_le_mul (hp h) ?_)
        have := natDegree_axisPoly_lt pb (enc y x ^ P.d ^ (h : ℕ))
        omega
    _ = P.Wdeg := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Params.Pmax, Params.Wdeg]
        ring

/-- **Lemma 3.13** (the interpolants of the honest table). For `p ∈ 𝒫`, `W_deg < q` and
`pb.dim = c`, `F_{i,j,p} = zᵢzⱼ ∏_h P_{x,h}^{p_h}`: this polynomial has degree `< q` and
agrees with `f_{i,j,p}` on `S = K`, so it is the interpolant of Definition 3.7. -/
theorem F_honest (hc : pb.dim = P.c) (hq : P.Wdeg < Fintype.card K) (i j : Fin (P.n + 1))
    {p : Fin P.r → ℕ} (hp : p ∈ P.Padm) :
    F i j p (honest P pb y x) = honestPoly P pb y x i j p := by
  rw [F_apply]
  refine (Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ fun s _ => ?_).symm
  · rw [card_univ]
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast (natDegree_honestPoly_le hc i j hp).trans_lt hq
  · exact eval_honestPoly i j p s

/-- The honest interpolants at `ζ = pb.gen`, by **Lemma 3.4**:
`F_{i,j,p}(ζ) = zᵢzⱼ enc(x)^{ind(p)}` for `p ∈ 𝒫`. -/
theorem aeval_F_honest (hc : pb.dim = P.c) (hq : P.Wdeg < Fintype.card K) (i j : Fin (P.n + 1))
    {p : Fin P.r → ℕ} (hp : p ∈ P.Padm) :
    aeval pb.gen (F i j p (honest P pb y x)) =
      bit E ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i *
          (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) *
        enc y x ^ ind P.d p := by
  rw [F_honest hc hq i j hp, honestPoly, map_mul, aeval_C, algebraMap_bit, map_prod]
  simp_rw [map_pow]
  rw [lemma_3_4]

/-- **Song's Eq. (4).** The moments of the honest table are
`u_{i,j,k} = zᵢzⱼ enc(x)^k` for `0 ≤ k ≤ W_ind`. -/
theorem u_honest (hd : 1 ≤ P.d) (hc : pb.dim = P.c) (hq : P.Wdeg < Fintype.card K)
    (i j : Fin (P.n + 1)) {k : ℕ} (hk : k ≤ P.Wind) :
    u P pb.gen i j k (honest P pb y x) =
      bit E ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) i *
          (Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) *
        enc y x ^ k := by
  rw [u_apply, aeval_F_honest hc hq i j (P.rep_mem_Padm hd hk), P.ind_rep hd hk]

/-- `b² = b` for a bit cast into a ring of characteristic two. -/
private theorem bit_sq {R : Type*} [Ring R] [CharP R 2] (b : ZMod 2) : bit R b ^ 2 = bit R b := by
  rw [← map_pow, ZMod.pow_card]

/-- **Lemma 3.13** (completeness). If `z = (1, x)` is a common zero of the forms `Q`
(Lemma 3.2), the honest table solves the gap system (in the form of the WE paper's App. A.1)
with `ζ = pb.gen`, for every `y`, provided `[E : K] = c` (`pb.dim = c`), `W_deg < q` and
`d ≥ 1`. -/
theorem honest_isSolution {Q : List (Form P.n)} (hd : 1 ≤ P.d) (hc : pb.dim = P.c)
    (hq : P.Wdeg < Fintype.card K) (hx : ∀ h ∈ Q, h.eval (Fin.cons 1 x) = 0) :
    IsSolution P pb.gen y Q (honest P pb y x) where
  degree i j p hp a ha := by
    rw [F_honest hc hq i j hp]
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_honestPoly_le hc i j hp).trans_lt ha)
  consistency i j p hp := by
    have hk := P.ind_le_Wind hp
    rw [aeval_F_honest hc hq i j hp, aeval_F_honest hc hq i j (P.rep_mem_Padm hd hk),
      P.ind_rep hd hk]
  frobenius i j k hk := by
    rw [u_honest hd hc hq i j hk, u_honest hd hc hq i j (by omega), mul_pow, bit_sq, ← pow_mul,
      mul_comm k 2]
  linear j k hk := by
    have hk' : k ≤ P.Wind := by omega
    rw [u_honest hd hc hq 0 j hk]
    simp_rw [u_honest hd hc hq _ j hk', Fin.cons_zero, Fin.cons_succ, one_mul]
    have he : enc y x = ∑ i, bit E (x i) * y i := rfl
    calc bit E ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) * enc y x ^ (k + 1)
        = enc y x * (bit E ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) * enc y x ^ k) := by ring
      _ = (∑ i, bit E (x i) * y i) *
            (bit E ((Fin.cons 1 x : Fin (P.n + 1) → ZMod 2) j) * enc y x ^ k) := by rw [← he]
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
  forms h hh k hk := by
    simp_rw [u_honest hd hc hq _ _ hk]
    rw [← sum_mul, ← map_sum, ← Form.eval_def, hx h hh, map_zero, zero_mul]
  symmetry i j ℓ s := by
    rw [honest_apply, honest_apply, mul_comm]
  normalization s := by
    simp [honest_apply]

end Honest

end MerkleWE.Lemma316
