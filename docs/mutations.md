# Mutation testing of the gap reduction

The gap reduction (`src/gap/`) builds Song's binary affine system (Lemma 3.16,
App. A.1). To check that the tests would notice a wrong matrix, 28 plausible
mistakes were injected by hand, one at a time, into a scratch copy of the
crate, and the test suite was run against each. All 28 were caught.

The mutations were applied to the original explicit matrix builder. Its
replacement, `GapMatrix` (`src/gap/matrix.rs`), is pinned to that builder
column by column by the `guard_*` tests, so the result carries over.

Each row gives the mutation, the tests that caught it and, in parentheses, the
total number of failing tests. Test names drop their `paper_…_` prefix: for
example, `matrix_matches_checker` is
`paper_song_lemma_3_12_matrix_matches_checker`. A trailing `…` marks a name
shortened further.

| # | Mutation | Caught by (failing tests) |
|---|---|---|
| 1 | `W_ind − 1` | `paper_song_definition_3_5_parameters`, `layout_known_answers` (17) |
| 2 | Frobenius rows only for `2k < W_ind` | `matrix_matches_checker`, `columns_match_checker_at_c2`, `layout_known_answers` (3) |
| 3 | linear combination uses `u_{0,j,k}`, not `u_{0,j,k+1}` | `lemma_6_2_exhaustive_solution_spaces`, `matrix_matches_checker` (8) |
| 4 | y-basis shifted (`y_i = 2^i`) | `lemma_3_13_completeness`, `matrix_matches_checker` (8) |
| 5 | representatives `lift_{W_syn}` | `definitions_3_6_3_9_admissible_set`, `definition_3_5_parameters` (17) |
| 6 | representatives as ordinary base-d digits | same (17) |
| 7 | `P` without `+1` | `definition_3_5_parameters` (17) |
| 8 | degree rows for `t ≥ W_deg` | `layout_known_answers`, `lemma_3_13_completeness` (15) |
| 9 | degree coefficient `s^{q−t}` | `matrix_matches_checker`, `single_entry_flips…` (8) |
| 10 | `ℓ_s(ζ)` without the `1+` | `matrix_matches_checker`, `columns_match_checker_at_c2` (3) |
| 11 | `0⁰ = 0` in `w_ℓ(p)` | `lemma_6_2_exhaustive…`, `matrix_matches_checker` (8) |
| 12 | symmetry pairs transposed | `matrix_matches_checker`, `columns_match_checker_at_c2` (3) |
| 13 | normalization only at `ℓ = 0` | `honest_shaped_tables…`, `lemma_3_13_completeness` (8) |
| 14 | symmetrized forms | `lemma_3_13_completeness`, `matrix_matches_checker` (8) |
| 15 | `κ = d` with `r = 2` | `definitions_3_6_3_9_admissible_set`, `matrix_matches_checker` (11) |
| 16 | decode window of `κ` moments, not `2κ − 2` | `berlekamp_massey_is_the_least_window_annihilator` (1) |
| 17 | honest label evaluated at 0, not `s` | `lemma_3_13_completeness`, `decodes_honest_tables`, `one_gate_checker_only` (4) |
| 18 | tie to the previous coordinate, not the first occurrence | `lemma_3_2_known_answers`, `equisatisfiable…` (3) |
| 19 | swapped falsity sign | `lemma_3_2_clause_gadget_exhaustive`, `lemma_3_2_known_answers` (7) |
| 20 | padding with the last literal | `tseitin_known_answers`, `preprocessing_invariants` (3) |
| 21 | consistency against the representative of `ind p − 1` | `matrix_matches_checker`, `lemma_6_2_exhaustive…` (5) |
| 22 | `𝒫` numbered most-significant digit first | `matrix_matches_checker`, `decodes_honest_tables` (10) |
| 23 | annihilator from `deg C` (loses root 0) | `decodes_honest_tables`, `lemma_6_2_exhaustive…` (3) |
| 24 | forms rows only for `k < W_ind` | `matrix_matches_checker` (3) |
| 25 | `W_deg` with `c` instead of `c − 1` | `definition_3_5_parameters` (17) |
| 26 | linear combination uses `y_i·u_{i,j,k+1}` | `lemma_3_13_completeness`, `matrix_matches_checker` (7) |
| 27 | `enc(x)` shifted by one bit | `decodes_honest_tables`, `decodes_sums_of_three…` (9) |
| 28 | consistency coefficient without `ℓ_s(ζ)` | `matrix_matches_checker`, `layout_known_answers` (2) |

