import MerkleWE.Lemma316.Basic
import MerkleWE.Lemma316.System
import MerkleWE.Lemma316.Lift
import MerkleWE.Lemma316.Change
import MerkleWE.Lemma316.Completeness
import MerkleWE.Lemma316.Charging
import MerkleWE.Lemma316.Minors
import MerkleWE.Lemma316.Atomization
import MerkleWE.Lemma316.Isolation
import MerkleWE.Lemma316.LowRank
import MerkleWE.Lemma316.Soundness
import MerkleWE.Lemma316.Decoding
import MerkleWE.Lemma316.Bridge
import MerkleWE.Lemma316.Params
import MerkleWE.Lemma316.Fields
import MerkleWE.Lemma316.FrontEnd.CNF
import MerkleWE.Lemma316.FrontEnd.Encoding
import MerkleWE.Lemma316.FrontEnd.Forms
import MerkleWE.Lemma316.FrontEnd.Examples
import MerkleWE.Lemma316.Security

/-!
# Lemma 3.16: the gap reduction to syndrome decoding

The WE paper (Guan–Yogev, ePrint 2026/3124) builds witness encryption on **Lemma 3.16**, a
reduction from circuit satisfiability to syndrome decoding due to Song (ePrint 2026/1655),
with `M = (v+1)²q^{r+1}` columns, completeness threshold `k = (v+1)²q`, soundness threshold
`K = ⌈¾·q·d^r⌉` and a decoder (App. A): the gap reduction. This section formalizes it and
discharges the hypothesis `hsound` of `theorem_4_1_security_rom` (`MainTheorem.lean`).
Everything lives in the namespace `MerkleWE.Lemma316`. The golden-file exporters
(`Lemma316/Export*.lean`) are scripts and are not imported here.

## Map from the papers to the files

| Paper item | File | Main names |
|---|---|---|
| App. A.1: Tseitin 3-CNF of a circuit | `FrontEnd/CNF` | `tseitin`, `tseitin_sat_iff` |
| Song §3.3: preprocessing (tautologies, repeats, padding) | `FrontEnd/CNF` | `gapCNF`, `gapCNF_sat_iff`, `gapCNF_ne_nil` |
| Song Lemma 3.2: sparse quadratic encoding | `FrontEnd/Encoding`, `FrontEnd/Forms` | `lemma_3_2`, `gapForms`, `gapForms_sat_iff`, `encodeWitness_root`, `decodeWitness_root`, `gapForms_card_le` |
| Known answers of the front end (shared with Rust) | `FrontEnd/Examples` | `decide` checks |
| Song Def. 3.1: index map, bounded lift; Figure 2 | `Basic`, `Lift` | `ind`, `lift`, `lift_spec`, `lift_figure2_d4`, `lift_figure2_d8` |
| Song Defs. 3.5, 3.6, 3.9: budgets, `𝒫`, representatives | `Basic`, `Lift` | `Params`, `Params.Padm`, `Params.rep`, `Params.ind_le_Wind`, `Params.rep_mem_Padm`, `Params.ind_rep`, `Params.liftW_add_mem` |
| Song Defs. 3.7–3.11: the system | `System` | `Cell`, `fval`, `F`, `u`, `IsSolution`, `IsSolutionOriginal` |
| WE App. A.1: the change to 3.8(b) | `Change` | `isSolution_iff_isSolutionOriginal` |
| Song Lemma 3.12 and the `(A, s)` form | `Bridge` | `isSolution_iff_residual_eq_zero`, `Represents`, `exists_represents`, `Represents.target_ne_zero` |
| Song Lemmas 3.3, 3.4, 3.13, Eq. (3): completeness | `Completeness` | `axisPoly`, `lemma_3_4`, `honest`, `honest_isSolution`, `honest_weight_le` |
| Song Lemma 4.1: specialization, per block | `LowRank` | `hankel`, `rank_hankel_eval_le` |
| Song Lemma 4.2: determinantal divisor | `Charging` | `pow_dvd_det` |
| Song Lemma 4.3: rank charging | `Charging`, `LowRank` | `rank_charging`, `R0_le_weight` |
| Song Lemma 5.1: atomization | `Atomization` | `atomization`, `atomization_of_forall` |
| Song Lemma 5.2: short recurrence | `Minors`, `LowRank` | `exists_col_recurrence`, `exists_recurrence` |
| Song Lemma 5.3: atomic moments | `LowRank` | `exists_atoms`, `exists_atoms_all`, `R0_le_weight_or_exists_atoms` |
| Song Lemma 6.1: isolation | `Isolation`, `Soundness` | `isolation`, `isolation_local`, `isolation_atomwise` |
| Song Lemma 6.2: soundness criterion; Eq. (7), Eq. (8) | `Soundness` | `atoms_00`, `soundness`, `indicator_structure` |
| WE App. A.2: decoding | `Decoding` | `Annihilates`, `annihilates_iff`, `decode_atoms`, `decode_spec` |
| Song Thm. 7.1 / WE Lemma 3.16: parameters, `M`, `k`, `K ≤ R₀` | `Params` | `gapParams`, `gapC`, `gap_cells_eq_M`, `gap_R1_eq_k`, `gap_Wdeg_lt_q`, `gap_K_le_R0` |
| Song Thm. 7.1: the fields `𝔽_q ⊆ 𝔽_{q^c}`, `ζ`, `y` | `Fields` | `gapK`, `gapE`, `gapPB`, `gapY`, `card_gapK`, `gapPB_dim`, `enc_gapY_injective`, `gapCellEquiv` |
| WE Lemma 3.16: completeness, soundness, decoding | `Security` | `lemma_3_16_completeness`, `gapSupport`, `lemma_3_16_soundness`, `lemma_3_16_decoding` |
| WE Theorem 4.1, security, without `hsound` | `Security` | `theorem_4_1_security_rom_gap`, `theorem_4_1_security_gap`, `theorem_4_1_security_rom_gap_canonical` |

## Hypotheses actually used

The soundness chain (`LowRank`, `Soundness`, `Decoding`, `lemma_3_16_soundness`) holds for
any finite field `K` and any field extension `E` of characteristic two, and for every
`ζ ∈ E`. It uses only:
* `1 ≤ d`;
* that `enc y` is injective (the `yᵢ` are independent over `𝔽₂`);
* that every form has at most `n + 2` monomials. This replaces Song's `n ≥ 4`; the
  circuit forms have at most five monomials and `v ≥ gapVars C ≥ 4`.

Soundness needs neither `[E : K] = c`, nor a power basis, nor `κ ≥ n + 1`, nor `q > 2W_deg`.
The threshold `R₀ = κ(q − W_deg)` is all it uses, and `K ≤ R₀` (`gap_K_le_R0`) follows from
`4W_deg < q`, which the valid inputs give.

Completeness (`honest_isSolution`, `lemma_3_16_completeness`) needs a power basis of `E` over
`K` with `c` elements and generator `ζ`, `W_deg < q` and `1 ≤ d`. It holds for every `y`.

## What is formalized, and what is not

* **Formalized.**
  - The front end from circuits to forms (Tseitin, Song's preprocessing, Lemma 3.2), with
    the conventions shared with Rust.
  - The gap system (Song's Definitions 3.7–3.11) and the WE paper's change to it.
  - Completeness, soundness (Lemmas 4.1–6.2) and the correctness of App. A.2's decoder.
  - The parameter arithmetic of Lemma 3.16.
  - The existence of the canonical fields and of a representing instance.
  - Theorem 4.1's security for the gap reduction's instance of any unsatisfiable circuit,
    with no `hsound` hypothesis.
* **Characterized but not formalized as algorithms.** The decoder's Berlekamp–Massey and
  root-finding steps. `decode_spec` and `decode_atoms` state what they must output: the minimal
  monic annihilator of the window `0 ≤ j < κ − 1` is `∏_{ξ ∈ Ξ}(X − ξ)`, and each of its roots
  decodes to a satisfying input.
* **Not formalized.**
  - The running-time claims of Lemma 3.16.
  - Whether a particular matrix (for example Rust's) represents the system. The theorems
    quantify over every `(A, s, e)` with `Represents`, and `exists_represents` constructs one.
  - The asymptotics of Song's hardness-of-approximation theorem beyond the concrete
    parameter inequalities of `Params`.

`MerkleWE.lean` imports this module.
-/
