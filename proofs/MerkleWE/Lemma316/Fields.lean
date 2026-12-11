import MerkleWE.Lemma316.Params

/-!
# Canonical fields for Lemma 3.16 (Song, Theorem 7.1)

The proof of **Song's Theorem 7.1** (ePrint 2026/1655, "song.txt"), which the WE
paper's **Lemma 3.16** (Guan–Yogev, App. A) instantiates, fixes the fields of the
reduction: `K = 𝔽_q`, `E = 𝔽_{q^c}` (which contains `K`), a generator `ζ` of `E` over
`K`, and `y₁, …, y_n` the first `n` members of an `𝔽₂`-basis of `E` ("which exist
because `[E : 𝔽₂] = c log₂ q ≥ n`"). This file builds that data, noncomputably, for
the inputs `p : Inputs` of Lemma 3.16 (`gapParams p`, `Params.lean`):

* `gapK p := GaloisField 2 (log₂ q)`, with `card_gapK : |K| = q`;
* `gapE p := FiniteField.Extension (gapK p) 2 (max 1 c)` (`Extension` needs a nonzero
  degree; `gapC_pos` shows `max 1 c = c` for valid inputs), with
  `finrank_gapE : [E : K] = c` and `finrank_zmod_gapE : [E : 𝔽₂] = c log₂ q`;
* `gapPB p`: a power basis of `E` over `K` (`Field.powerBasisOfFiniteOfSeparable`), so
  `ζ := (gapPB p).gen` generates `E` over `K` and `gapPB_dim : (gapPB p).dim = c`
  (the hypothesis of Song's completeness, Lemmas 3.3–3.4);
* `gapY p`: the first `v` vectors of `Module.finBasis 𝔽₂ E`, which are `𝔽₂`-independent
  (`linearIndependent_gapY`), so the encoding `enc(x) = Σ yᵢ xᵢ` of §3.4 is injective
  (`enc_gapY_injective`);
* `gapCellEquiv p hp : Fin M ≃ Cell v r K`: a numbering of the `M = (v+1)²q^{r+1}`
  cells of Song's table (Eq. (2)) by the columns of Lemma 3.16.

`GaloisField` and `FiniteField.Extension` have no global `Fintype`/`DecidableEq`
instances. `gapK` and `gapE` are plain definitions, and this file gives them their
instances (`Field`, `Finite`, `CharP _ 2`, the algebra structures, and `Fintype`,
`DecidableEq` from `Fintype.ofFinite`, `Classical.decEq`), keyed on `gapK p` and
`gapE p` only, so they never meet another instance on `GaloisField`.
-/

namespace MerkleWE.Lemma316

open Finset

variable (p : Inputs)

/-! ## The base field `K = 𝔽_q` -/

/-- **Song, Theorem 7.1.** The base field `K = 𝔽_q` of the reduction, `q = 2^{log₂ q}`:
the Galois field `GaloisField 2 (log₂ q)` (`card_gapK`). -/
def gapK : Type := GaloisField 2 p.qExp

noncomputable instance : Field (gapK p) := inferInstanceAs (Field (GaloisField 2 p.qExp))

instance : Finite (gapK p) := inferInstanceAs (Finite (GaloisField 2 p.qExp))

instance : CharP (gapK p) 2 := inferInstanceAs (CharP (GaloisField 2 p.qExp) 2)

noncomputable instance : Algebra (ZMod 2) (gapK p) :=
  inferInstanceAs (Algebra (ZMod 2) (GaloisField 2 p.qExp))

instance : FiniteDimensional (ZMod 2) (gapK p) :=
  inferInstanceAs (FiniteDimensional (ZMod 2) (GaloisField 2 p.qExp))

noncomputable instance : Fintype (gapK p) := Fintype.ofFinite _

noncomputable instance : DecidableEq (gapK p) := Classical.decEq _

/-- **Song, Theorem 7.1.** `[K : 𝔽₂] = log₂ q`. -/
theorem finrank_zmod_gapK (hp : p.Valid) : Module.finrank (ZMod 2) (gapK p) = p.qExp :=
  GaloisField.finrank 2 (qExp_pos p hp).ne'

/-- **Song, Theorem 7.1.** `|K| = q`. -/
theorem card_gapK (hp : p.Valid) : Fintype.card (gapK p) = p.q := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 2 p.qExp (qExp_pos p hp).ne'

/-! ## The extension field `E = 𝔽_{q^c}` -/

/-- The degree `max 1 c` of `gapE` is nonzero (`FiniteField.Extension` needs it). -/
instance gapC_neZero : NeZero (max 1 (gapC p)) :=
  ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 (gapC p))).ne'⟩

/-- **Song, Theorem 7.1.** The extension field `E = 𝔽_{q^c}` of the reduction, an
extension of `K = gapK p` of degree `max 1 c` (`= c` for valid inputs, `finrank_gapE`). -/
def gapE : Type := FiniteField.Extension (gapK p) 2 (max 1 (gapC p))

noncomputable instance : Field (gapE p) :=
  inferInstanceAs (Field (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

instance : Finite (gapE p) :=
  inferInstanceAs (Finite (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

noncomputable instance : Algebra (gapK p) (gapE p) :=
  inferInstanceAs (Algebra (gapK p) (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

instance : FiniteDimensional (gapK p) (gapE p) :=
  inferInstanceAs
    (FiniteDimensional (gapK p) (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

noncomputable instance : Algebra (ZMod 2) (gapE p) :=
  inferInstanceAs (Algebra (ZMod 2) (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

instance : FiniteDimensional (ZMod 2) (gapE p) :=
  inferInstanceAs
    (FiniteDimensional (ZMod 2) (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

instance : IsScalarTower (ZMod 2) (gapK p) (gapE p) :=
  inferInstanceAs
    (IsScalarTower (ZMod 2) (gapK p) (FiniteField.Extension (gapK p) 2 (max 1 (gapC p))))

instance : CharP (gapE p) 2 :=
  charP_of_injective_algebraMap (algebraMap (gapK p) (gapE p)).injective 2

noncomputable instance : Fintype (gapE p) := Fintype.ofFinite _

noncomputable instance : DecidableEq (gapE p) := Classical.decEq _

/-- **Song, Theorem 7.1.** `[E : K] = c` for valid inputs. -/
theorem finrank_gapE (hp : p.Valid) : Module.finrank (gapK p) (gapE p) = gapC p := by
  have h : Module.finrank (gapK p) (gapE p) = max 1 (gapC p) :=
    FiniteField.finrank_extension (gapK p) 2 (max 1 (gapC p))
  rw [h, max_eq_right (gapC_pos p hp)]

/-- **Song, Theorem 7.1.** `[E : 𝔽₂] = c · log₂ q` for valid inputs. -/
theorem finrank_zmod_gapE (hp : p.Valid) :
    Module.finrank (ZMod 2) (gapE p) = p.qExp * gapC p := by
  have h : Module.finrank (ZMod 2) (gapE p) =
      Module.finrank (ZMod 2) (gapK p) * max 1 (gapC p) :=
    FiniteField.finrank_zmod_extension (gapK p) 2 (max 1 (gapC p))
  rw [h, finrank_zmod_gapK p hp, max_eq_right (gapC_pos p hp)]

/-- **Song, Theorem 7.1.** `|E| = q^c` for valid inputs. -/
theorem card_gapE (hp : p.Valid) : Fintype.card (gapE p) = p.q ^ gapC p := by
  rw [Fintype.card_eq_nat_card]
  have h : Nat.card (gapE p) = Nat.card (gapK p) ^ max 1 (gapC p) :=
    FiniteField.natCard_extension (gapK p) 2 (max 1 (gapC p))
  rw [h, ← Fintype.card_eq_nat_card, card_gapK p hp, max_eq_right (gapC_pos p hp)]

/-! ## The generator `ζ` and the encoding vectors `y` -/

/-- **Song, Theorem 7.1** ("we let `ζ` generate `E` over `K`"). A power basis of `E` over
`K`; its generator `(gapPB p).gen` is Song's `ζ`, and `gapPB_dim` gives `dim = c`. -/
noncomputable def gapPB : PowerBasis (gapK p) (gapE p) :=
  Field.powerBasisOfFiniteOfSeparable (gapK p) (gapE p)

/-- **Song, Theorem 7.1.** The power basis of `E` over `K` has `c = [E : K]` elements. -/
theorem gapPB_dim (hp : p.Valid) : (gapPB p).dim = gapC p := by
  rw [← PowerBasis.finrank, finrank_gapE p hp]

/-- **Song, Theorem 7.1** ("we let `y₁, …, y_n` be the first `n` members of an `𝔽₂`-basis
of `E`"). The first `v` vectors of `Module.finBasis (ZMod 2) E` (`y i` is Song's
`y_{i+1}`); `0` past the dimension, which never happens for valid inputs
(`gap_c_mul_qExp_ge`). -/
noncomputable def gapY : Fin p.v → gapE p := fun i =>
  if h : (i : ℕ) < Module.finrank (ZMod 2) (gapE p) then
    Module.finBasis (ZMod 2) (gapE p) ⟨i, h⟩
  else 0

/-- `v ≤ [E : 𝔽₂]` for valid inputs (`c log₂ q ≥ n`). -/
theorem v_le_finrank_zmod_gapE (hp : p.Valid) : p.v ≤ Module.finrank (ZMod 2) (gapE p) := by
  rw [finrank_zmod_gapE p hp, mul_comm]
  exact gap_c_mul_qExp_ge p hp

/-- For valid inputs, `gapY` is the first `v` vectors of the basis, without padding. -/
theorem gapY_eq (hp : p.Valid) :
    gapY p = Module.finBasis (ZMod 2) (gapE p) ∘ Fin.castLE (v_le_finrank_zmod_gapE p hp) := by
  funext i
  have hi : (i : ℕ) < Module.finrank (ZMod 2) (gapE p) :=
    Nat.lt_of_lt_of_le i.isLt (v_le_finrank_zmod_gapE p hp)
  simp only [gapY, hi, dite_true, Function.comp_apply]
  rfl

/-- **Song, Theorem 7.1.** `y₁, …, y_n` are linearly independent over `𝔽₂`. -/
theorem linearIndependent_gapY (hp : p.Valid) : LinearIndependent (ZMod 2) (gapY p) := by
  rw [gapY_eq p hp]
  exact (Module.finBasis (ZMod 2) (gapE p)).linearIndependent.comp _
    (Fin.castLE_injective _)

/-- **Song §3.4, Theorem 7.1.** The assignment encoding `enc(x) = Σ yᵢ xᵢ` with Song's
`y` is injective on `𝔽₂ⁿ`. -/
theorem enc_gapY_injective (hp : p.Valid) : Function.Injective (enc (gapY p)) := by
  have hsmul : ∀ x : Fin p.v → ZMod 2, enc (gapY p) x = ∑ i, x i • gapY p i := by
    intro x
    rw [enc_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact RingHom.congr_fun (RingHom.ext_zmod (bit (gapE p)) (algebraMap (ZMod 2) (gapE p))) _
  intro x x' hxx'
  rw [hsmul, hsmul] at hxx'
  have h0 : ∑ i, (x - x') i • gapY p i = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hxx', sub_self]
  funext i
  have := (Fintype.linearIndependent_iff.1 (linearIndependent_gapY p hp)) (x - x') h0 i
  rwa [Pi.sub_apply, sub_eq_zero] at this

/-! ## The column numbering -/

/-- **Lemma 3.16 (Song's Eq. (2)).** A numbering `Fin M ≃ Cell v r K` of the
`M = (v+1)²q^{r+1}` cells of Song's table over `K = gapK p` by the `M` columns of
Lemma 3.16 (any bijection; `Fintype.equivFinOfCardEq`). -/
noncomputable def gapCellEquiv (hp : p.Valid) : Fin p.M ≃ Cell p.v p.r (gapK p) :=
  (Fintype.equivFinOfCardEq (gap_cells_eq_M p (card_gapK p hp))).symm

end MerkleWE.Lemma316
