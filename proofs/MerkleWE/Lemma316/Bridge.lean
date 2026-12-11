import MerkleWE.Lemma316.System

/-!
# The system is affine, and its `(A, s)` form (Song's Lemma 3.12; WE paper Lemma 3.16, App. A)

Song's **Lemma 3.12** says that every constraint of the system (Definitions 3.8, 3.10,
3.11) is an affine condition over `𝔽₂` on the table bits. The WE paper (Guan–Yogev,
Lemma 3.16 and **App. A**) uses this system as a syndrome-decoding instance `(A, s)`:
a set `S` of columns is a solution when `Σ_{i ∈ S} aᵢ = s`. This file is the bridge
between the two.

* `Residual`, `residual`: the left-hand side minus the right-hand side of every
  constraint, collected in a finite product of `𝔽₂`-, `K`- and `E`-valued function
  spaces (one factor per family; indices outside a family's range give `0`).
* `residual_affine`: the residual is affine in the table, i.e.
  `ρ(T + T') + ρ(0) = ρ(T) + ρ(T')`. Every family is additive (the interpolants and
  moments are `AddMonoidHom`s; the Frobenius family is additive by `CharTwo.add_sq`)
  except normalization, which is affine.
* `isSolution_iff_residual_eq_zero`: **Lemma 3.12** in the form used here: the
  solutions of the seven families are exactly the zeros of the affine map `residual`.
* `exists_represents_of_affine`: a generic bridge. The zero set of an affine map from
  tables into a finite group of exponent two is, along any numbering of the cells,
  the solution set of a syndrome-decoding instance `Σ_{i ∈ S} A i = s` (Song's
  "expanding each `E`-valued equation in an `𝔽₂`-basis of `E`").
* `Represents`, `exists_represents`: `(A, s)` represents the gap system along the
  column order `e` when its solutions are exactly the tables `tableOf e S` solving
  the system; such an `(A, s)` exists for every `e` once `E` is finite over `K`.
* `Represents.target_ne_zero`: a representing target is nonzero (Definition 3.15 of
  the WE paper requires `s ≠ 0`), because the empty table breaks normalization.
-/

namespace MerkleWE.Lemma316

open Finset Polynomial

/-! ## The residual map (Lemma 3.12) -/

/-- **Lemma 3.12** (the target space of the residual). One factor per constraint family,
indexed by the family's parameters:
* 3.8(a) degree: `(i, j, p ∈ 𝒫, a < q) ↦ K` (the coefficient `F̂_{i,j,p,a}`);
* 3.8(b)/App. A.1 consistency: `(i, j, p ∈ 𝒫) ↦ E`;
* 3.10(a) Frobenius: `(i, j, k ≤ W_ind) ↦ E`;
* 3.10(b) linear combination: `(j, k ≤ W_ind) ↦ E`;
* 3.10(c) forms: `(m < |Q|, k ≤ W_ind) ↦ E`;
* 3.11(a) symmetry: `Cell ↦ 𝔽₂`;
* 3.11(b) normalization: `s ∈ K ↦ 𝔽₂`. -/
abbrev Residual (P : Params) (Q : List (Form P.n)) (K E : Type*) [Fintype K] : Type _ :=
  (Fin (P.n + 1) → Fin (P.n + 1) → ↥P.Padm → Fin (Fintype.card K) → K) ×
  (Fin (P.n + 1) → Fin (P.n + 1) → ↥P.Padm → E) ×
  (Fin (P.n + 1) → Fin (P.n + 1) → Fin (P.Wind + 1) → E) ×
  (Fin (P.n + 1) → Fin (P.Wind + 1) → E) ×
  (Fin Q.length → Fin (P.Wind + 1) → E) ×
  (Cell P.n P.r K → ZMod 2) ×
  (K → ZMod 2)

/-- The residual space is finite when `E` is (`K` is finite by assumption). -/
instance Residual.instFinite (P : Params) (Q : List (Form P.n)) (K E : Type*) [Fintype K]
    [Finite E] : Finite (Residual P Q K E) := by
  -- The four-fold function space of the degree family is beyond the default search depth.
  have : Finite (Fin (P.n + 1) → Fin (P.n + 1) → ↥P.Padm → Fin (Fintype.card K) → K) :=
    inferInstance
  infer_instance

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]

/-- **Lemma 3.12** (the residual). For each constraint of the gap system (Definitions 3.8,
3.10, 3.11, with the App. A.1 consistency), its left-hand side minus its right-hand side
on the table `T`; constraints outside a family's index range (`a ≤ W_deg`, `2k > W_ind`,
`k + 1 > W_ind`) give `0`. -/
noncomputable def residual (P : Params) (ζ : E) (y : Fin P.n → E) (Q : List (Form P.n))
    (T : Cell P.n P.r K → ZMod 2) : Residual P Q K E :=
  (fun i j p a => if P.Wdeg < (a : ℕ) then (F i j (p : Fin P.r → ℕ) T).coeff a else 0,
    fun i j p => aeval ζ (F i j (p : Fin P.r → ℕ) T) -
      aeval ζ (F i j (P.rep (ind P.d (p : Fin P.r → ℕ))) T),
    fun i j k => if 2 * (k : ℕ) ≤ P.Wind then
      u P ζ i j (2 * (k : ℕ)) T - u P ζ i j (k : ℕ) T ^ 2 else 0,
    fun j k => if (k : ℕ) + 1 ≤ P.Wind then
      u P ζ 0 j ((k : ℕ) + 1) T - ∑ i : Fin P.n, y i * u P ζ i.succ j (k : ℕ) T else 0,
    fun m k => ∑ ij ∈ Q[m], u P ζ ij.1 ij.2 (k : ℕ) T,
    fun c => T c - T (c.2.1, c.1, c.2.2),
    fun s => ∑ ℓ, T (0, 0, ℓ, s) - 1)

section Residual

variable {P : Params} {ζ : E} {y : Fin P.n → E} {Q : List (Form P.n)}

/-- **Lemma 3.12** (Song): the system is affine over `𝔽₂`. The residual map satisfies
`ρ(T + T') + ρ(0) = ρ(T) + ρ(T')`: every family is additive in the table except
normalization, which is affine. The Frobenius family is additive because squaring is
additive in characteristic two. -/
theorem residual_affine [CharP E 2] (T T' : Cell P.n P.r K → ZMod 2) :
    residual P ζ y Q (T + T') + residual P ζ y Q 0 =
      residual P ζ y Q T + residual P ζ y Q T' := by
  simp only [residual, Prod.mk_add_mk, Prod.mk.injEq, map_add, map_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext <;>
    simp only [Pi.add_apply, Pi.zero_apply, coeff_add, coeff_zero, mul_add, mul_zero,
      sum_add_distrib, sum_const_zero, CharTwo.add_sq] <;>
    (try split_ifs) <;> ring

omit [DecidableEq K] [Algebra K E] in
/-- Every element of the residual space has order two: `x + x = 0`, since `K`, `E` and
`𝔽₂` all have characteristic two. -/
theorem Residual.add_self [CharP E 2] (x : Residual P Q K E) : x + x = 0 := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := x
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext <;> simp [CharTwo.add_self_eq_zero]

/-- **Lemma 3.12** (Song), in the form used here: a table solves the gap system (the seven
families, App. A.1 consistency) if and only if its residual vanishes. -/
theorem isSolution_iff_residual_eq_zero {T : Cell P.n P.r K → ZMod 2} :
    IsSolution P ζ y Q T ↔ residual P ζ y Q T = 0 := by
  simp only [residual, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero]
  constructor
  · rintro ⟨hdeg, hcons, hfrob, hlin, hforms, hsym, hnorm⟩
    refine ⟨fun i j p a => ?_, fun i j p => hcons i j p p.2, fun i j k => ?_, fun j k => ?_,
      fun m k => hforms _ (List.getElem_mem _) k (Nat.lt_succ_iff.mp k.2),
      fun c => hsym c.1 c.2.1 c.2.2.1 c.2.2.2, hnorm⟩
    · split_ifs with ha
      · exact hdeg i j p p.2 a ha
      · rfl
    · split_ifs with hk
      · exact sub_eq_zero.mpr (hfrob i j k hk)
      · rfl
    · split_ifs with hk
      · exact sub_eq_zero.mpr (hlin j k hk)
      · rfl
  · rintro ⟨hdeg, hcons, hfrob, hlin, hforms, hsym, hnorm⟩
    refine ⟨fun i j p hp a ha => ?_, fun i j p hp => hcons i j ⟨p, hp⟩, fun i j k hk => ?_,
      fun j k hk => ?_, fun h hh k hk => ?_, fun i j ℓ s => hsym (i, j, ℓ, s), hnorm⟩
    · by_cases haq : a < Fintype.card K
      · simpa [ha] using hdeg i j ⟨p, hp⟩ ⟨a, haq⟩
      · refine coeff_eq_zero_of_degree_lt ((degree_F_lt i j p T).trans_le ?_)
        exact_mod_cast not_lt.mp haq
    · exact sub_eq_zero.mp (by simpa [hk] using hfrob i j ⟨k, by omega⟩)
    · exact sub_eq_zero.mp (by simpa [hk] using hlin j ⟨k, by omega⟩)
    · obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hh
      exact hforms m ⟨k, Nat.lt_succ_iff.mpr hk⟩

end Residual

/-! ## From an affine system to a syndrome-decoding instance -/

/-- **Lemma 3.12** (Song's last step, "expanding each `E`-valued equation in an `𝔽₂`-basis
of `E`"), generically. Let `Φ` be an affine map from `𝔽₂`-tables on `α` into a finite
abelian group `V` of exponent two, and `Pred` its zero set. Then for every numbering
`e : Fin M ≃ α` of the cells there are `ℓ`, columns `A : Fin M → 𝔽₂^ℓ` and a target
`s ∈ 𝔽₂^ℓ` such that a set `S` of columns sums to `s` exactly when the table of `S`
satisfies `Pred`. (Take an `𝔽₂`-basis of `V`; `A i` is the coordinate vector of
`Φ(eᵢ) − Φ(0)` and `s` that of `Φ(0)`.) -/
theorem exists_represents_of_affine {α V : Type*} [AddCommGroup V] [Finite V]
    (hV : ∀ x : V, x + x = 0) (Φ : (α → ZMod 2) → V)
    (hΦ : ∀ T T', Φ (T + T') + Φ 0 = Φ T + Φ T') (Pred : (α → ZMod 2) → Prop)
    (hP : ∀ T, Pred T ↔ Φ T = 0) {M : ℕ} (e : Fin M ≃ α) :
    ∃ ℓ, ∃ (A : Fin M → Vec ℓ) (s : Vec ℓ),
      ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s ↔ Pred (tableOf e S) := by
  classical
  letI : Module (ZMod 2) V := AddCommGroup.zmodModule fun x => by rw [two_nsmul]; exact hV x
  let b := Module.finBasis (ZMod 2) V
  -- The linear part `Ψ(T) = Φ(T) − Φ(0)` of `Φ`.
  let Ψ : (α → ZMod 2) →+ V :=
    { toFun := fun T => Φ T - Φ 0
      map_zero' := sub_self _
      map_add' := fun T T' => by
        rw [eq_sub_of_add_eq (hΦ T T')]
        abel }
  refine ⟨Module.finrank (ZMod 2) V, fun i => b.equivFun (Ψ (cellInd (e i))), b.equivFun (Φ 0),
    fun S => ?_⟩
  have hΦS : Φ (tableOf e S) = ∑ i ∈ S, Ψ (cellInd (e i)) + Φ 0 := by
    rw [← map_sum, ← tableOf_eq_sum]
    simp [Ψ]
  rw [hP, hΦS, ← map_sum, b.equivFun.injective.eq_iff, add_eq_zero_iff_eq_neg,
    neg_eq_of_add_eq_zero_right (hV (Φ 0))]

/-! ## Representations of the gap system -/

/-- **WE paper, Lemma 3.16 / App. A.** The syndrome-decoding instance `(A, s)` represents
the gap system (parameters `P`, generator `ζ`, encoding vectors `y`, forms `Q`) along the
column order `e : Fin M ≃ Cell`: a set `S` of columns sums to `s` exactly when the table
`tableOf e S` (a `1` at the cells `e i`, `i ∈ S`) solves the system. The WE scheme's
`hsound` is then a statement about the weight of its solutions (`weight_tableOf`). -/
def Represents (P : Params) (ζ : E) (y : Fin P.n → E) (Q : List (Form P.n)) {M ℓ : ℕ}
    (e : Fin M ≃ Cell P.n P.r K) (A : Fin M → Vec ℓ) (s : Vec ℓ) : Prop :=
  ∀ S : Finset (Fin M), ∑ i ∈ S, A i = s ↔ IsSolution P ζ y Q (tableOf e S)

variable {P : Params} {ζ : E} {y : Fin P.n → E} {Q : List (Form P.n)}

/-- **Lemma 3.12** (Song) and **App. A** (WE paper): the gap system is a syndrome-decoding
instance. For every column order `e`, some `(A, s)` represents it, provided `E` is finite
over `K` (so that the residual space is finite). -/
theorem exists_represents [CharP E 2] [Module.Finite K E] {M : ℕ} (e : Fin M ≃ Cell P.n P.r K) :
    ∃ ℓ, ∃ (A : Fin M → Vec ℓ) (s : Vec ℓ), Represents P ζ y Q e A s := by
  have : Finite E := Module.finite_of_finite K
  exact exists_represents_of_affine Residual.add_self (residual P ζ y Q) residual_affine _
    (fun _ => isSolution_iff_residual_eq_zero) e

/-- **WE paper, Definition 3.15** (`s ≠ 0`). A target representing the gap system is
nonzero: the empty set of columns sums to `0`, but the empty table violates the
normalization family 3.11(b) (`Σ_ℓ T_{0,0,ℓ,s} = 1`). -/
theorem Represents.target_ne_zero {M ℓ : ℕ} {e : Fin M ≃ Cell P.n P.r K} {A : Fin M → Vec ℓ}
    {s : Vec ℓ} (h : Represents P ζ y Q e A s) : s ≠ 0 := by
  rintro rfl
  have hnorm := ((h ∅).mp (by simp)).normalization 0
  simp at hnorm

end MerkleWE.Lemma316
