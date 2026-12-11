# Performance iteration log

Twenty measured optimization cycles. Each one ran the same steps:

1. Profile and form a hypothesis.
2. Change one thing.
3. Run `cargo test`. Every specialized fast path has an equivalence test or
   proptest against its reference path, so speed never comes at the cost of
   different outputs.
4. Measure.
5. Keep or revert.

**Hardware:** Apple M1 Pro (8 performance + 2 efficiency cores). SHA-256 runs
on the ARMv8 SHA2 instructions.

**Measurement:**

- **Criterion** (`benches/scheme.rs`, baseline `v0` saved before cycle 1).
- **Min-of-N probe.** A separate binary that keeps the best of 9–30 runs. The
  minimum is robust to interference from other processes.
- **Explicit pools for parallel code.** `rayon::ThreadPoolBuilder` pools of
  1/2/4/8 threads, best of 7–21.

**Caveat:** other heavy jobs ran on the host throughout (load average 40–140 on
10 cores). Criterion means were inflated and noisy, so keep/revert decisions
used the min-of-N probe and explicit pools. Parallel speedups beyond 4 threads
could not be observed because no free cores were available.

## Baseline (cycle 0)

| Operation | Time |
|---|---|
| One oracle query (SHA-256 compression) | 35.9 ns |
| `Puz.Solve`, worst case, `D = 2^14` | 653 µs (25 M keys/s) |
| Encrypt, 1024-gate circuit (`M = 6208` puzzles) | 758 µs |
| Decrypt, 64-gate circuit, `D = 2^12` | 10.7 ms |
| Decrypt, SD `k = 16`, `D = 2^16` | 19.3 ms |
| `Aᵀu`, dense 1024 × 4096 | 54.7 µs |
| Gadget reduce, 1024 gates | 79 µs |

## Cycles

### 1. Specialize the key search for SHA-256 — kept

- **Hypothesis.** `Puz.Solve` spends most of its time outside the compression:
  each key builds an 85-byte message and serializes a 32-byte digest.
- **Change.** `Sha256Oracle::find_key` reuses one pre-padded block, rewrites
  only the 8 key bytes, and rejects a key by comparing state word 0 with the
  tag's first 4 bytes before serializing anything.
- **Check.** A proptest against the provided scan uses 1–4-byte tags, which
  produce frequent spurious matches, and requires the same least key.
- **Result.** Solve −43% (20.8 ns/key, the raw compression cost). Decrypt −39%
  and −32%.

### 2. Multi-buffer SHA-256 — reverted

- **Hypothesis.** Single-stream SHA-256 is latency-bound, so interleaving 2–8
  independent compressions would hide the latency.
- **Experiment.** An unrolled ARMv8 intrinsic kernel with 1, 2, 3, 4 and
  8 lanes, verified against `sha2`.
- **Result.** Every width costs about 20.5 ns per block, the same as `sha2`.
  The M1's SHA unit is throughput-bound.
- **Decision.** Not adopted. It would have needed `unsafe` for no gain.

### 3. Chunked parallel key search — kept, behind the opt-in `parallel` feature

- **Change.** `find_map_first` over chunks of 4096 keys. The leftmost matching
  chunk wins, so the result is still the least matching key.
- **Check.** A test with `D = 2^14`, 2^15 and 1–2-byte tags compares against
  the reference.
- **Result.** One `2^14` puzzle went from 342 to 126 µs when cores were free.

### 4. Parallel decryption across the support — kept (`parallel`)

- **Change.** `par_iter` over the witness's puzzles.
- **Result.** k = 32, D = 2^16, best of 7:

  | Threads | Time |
  |---|---|
  | 1 | 21.2 ms |
  | 2 | 10.6 ms |
  | 4 | 5.9 ms (3.6×) |
  | 8 | flat (no free cores on the host) |

### 5. A `const` pre-padded query block — reverted

- **Hypothesis.** Building the block dominates the cost of a generic query.
- **Result.** 35.1 → 34.8 ns, and encryption unchanged. The overhead came from
  writing each digest out, not from encoding.

### 6. Encrypt 64 puzzles per mask word — kept

- **Change.** Generate puzzles in chunks of 64, each returning one packed mask
  word instead of 64 bit-wise `set` calls. With `parallel`, chunks run
  concurrently.
- **Check.** Ciphertexts stay byte-identical (a determinism test).
- **Result.** Sequential encrypt 711 → 609 µs (−14%).

### 7. Sample keys from exactly `log₂ D` bits — kept

- **Hypothesis.** ChaCha throughput (about 585 MB/s) bounds key sampling at
  13.7 ns per key. Bulk `fill_bytes` was measured too and was no faster.
- **Change.** Read key `i` from bits `i·d .. (i+1)·d` of one random stream.
  This is the paper's own budget of `M log D` random bits (Section 4.2).
- **Check.** A uniformity test at every position.
- **Result.** Encrypt 607 → 546 µs (−10%). 5.3× fewer random bytes at
  `d = 12`.

### 8. Word-packed `Aᵀu` — kept

- **Change.** `BitMatrix::transpose_mul_vec` writes 64 shares per output word
  instead of collecting bits through an iterator.
- **Result.** 1024 × 4096: 54.7 → 12.1 µs (4.5×).

### 9. The `gf2::Matrix` trait and a sparse gadget matrix — kept

- **Hypothesis.** The dense gadget matrix is O(g²) memory: about 6.4 MB at
  1024 gates and 600 MB at 10k gates. Most of its bits are zero.
- **Change.**
  - A `Matrix` trait with only the three operations the scheme needs.
  - A CSC `SparseMatrix`.
  - The gadget builds its matrix in O(g), with rows already sorted.
- **Result.**
  - Gadget `Aᵀu` 182 → 18.9 µs.
  - Encrypt 546 → 372 µs (−32%).
  - Matrix 6.4 MB → about 120 KB.

### 10. `RandomOracle::generate`, specialized for SHA-256 — kept

- **Change.** `Puz.Gen` builds one padded block for all `h + 1` queries.
- **Check.** A proptest requires byte-identical tags and mask bits.
- **Result.** Encrypt 372 → 352 µs (−5%).

### 11. Debug-only bound checks in the trusted sparse builder — kept

- **Change.** The public `SparseMatrix::from_columns` still validates.
- **Result.** Gadget reduce 52.2 → 49.0 µs (−6%).

### 12. `Reduction::reduce` returns `Cow` — kept

- **Hypothesis.** The identity reduction cloned the whole dense statement on
  every encryption.
- **Result.** Encrypt SD 4096 × 16384: 1077 → 936 µs (−13%).

### 13. Parallel `Aᵀu` for large matrices — kept (`parallel`)

- **Result.** 4096 × 16384 dense:

  | Threads | Time |
  |---|---|
  | 1 | 202 µs |
  | 2 | 94 µs |
  | 4 | 62 µs |

### 14. Tune the parallel key-search chunk — kept 2^12

| Chunk | Average key | Worst key |
|---|---|---|
| 2^10 | 176 µs | 409 µs |
| 2^12 | 184 µs | 406 µs |
| 2^14 | 340 µs | 637 µs |

Measured on one `D = 2^16` puzzle with 4 threads, best of 15. 2^14 leaves too
few chunks to balance; 2^10 and 2^12 are equivalent, so the coarser 2^12
stays.

### 15. Precomputed consistency rows in the gadget — kept

- **Result.** Reduce 49.0 → 47.8 µs (−2.5%).

### 16. Trusted sorted columns in the gadget — kept

- **Hypothesis.** The per-column `is_sorted` check, a closure over a slice for
  each of 6,208 columns, dominates.
- **Change.** `end_sorted_column`. Sortedness is a `debug_assert`, so the
  exhaustive tests (40,000+ circuits) and the Lean golden test check it.
- **Result.** Reduce 47.8 → 32.7 µs (−32%).

### 17. Packed combinations in the extractor's Gaussian elimination — kept

- **Change.** `XorBasis` tracks combinations as bit vectors instead of index
  lists: O(r³) → O(r³/64).
- **Result.** 3000 vectors of dimension 4000: 2913 → 71 ms (41×).

### 18. Coarser parallel encryption tasks — reverted

- **Experiment.** At least 1024 puzzles per rayon task.
- **Result.** 888 → 938–1014 µs at 4 threads: no gain.

### 19. Batching small-`D` puzzles in parallel decryption — reverted

- **Experiment.** `with_min_len`.
- **Result.** 1638 → 1585–1775 µs: no change. Rayon's adaptive splitting
  already batches.

### 20. Final measurement

| Operation | Baseline | Final |
|---|---|---|
| Key search | 25 M keys/s | 48 M keys/s (20.4 ns/key, the SHA-256 limit) |
| Encrypt, 1024 gates | 758 µs | 332 µs |
| Decrypt, 64 gates, `D = 2^12` | 10.7 ms | 6.24 ms sequential, 1.62 ms `parallel` |
| `Aᵀu`, dense 1024 × 4096 | 54.7 µs | 11.6 µs |
| Gadget reduce, 1024 gates | 79 µs | 33 µs |

Criterion means against `v0`, inflated by the host load: solve −40%, share
−74%, reduce −55%, encrypt −21% to −29%, decrypt −28% to −40%.

## After phase 2 (statement binding)

Binding ciphertexts to their statement put the 32-byte statement digest in
front of the query bytes in the final SHA-256 block. Re-measuring exposed a
regression:

- **Cause.** The specialized `generate` had become slower than two plain
  queries (67.7 vs 46 ns per puzzle). Its per-byte tag extraction now
  dominated.
- **Fix.** Word-wise digest serialization: 43.5 ns per puzzle.
- **Also.** The circuit digest switched to 9-byte gate records:
  12.9 → 5.8 µs per 1024 gates.
- **Net.** Encrypt (1024 gates) 351 µs, against 332 µs before binding. The
  difference is the cost of the statement digest itself. Puzzle solving is
  unchanged.

## Gap reduction: 20 cycles

A second phase of twenty cycles on the gap reduction (`src/gap/`,
Lemma 3.16's reduction, Song's construction). Each cycle ran the same steps
as above, with these differences:

- **Bit-identity guards**, captured from the explicit sparse builder before
  the first change (cycle 0) and kept as tests:
  - **G-FP** (`gap::tests::guard_fp_matrix_fingerprints`): SHA-256 of every
    column of the toy, the gap toy, S1–S5, the toy with three forms, and six
    columns of the `c = 2` instance too large to build.
  - **G-CT** (`tests/gap.rs`, `guard_ct_ciphertext_known_answers`):
    SHA-256 of fixed-seed ciphertexts of both toys, both bits, identical
    with and without `parallel`.
  - **G-ATU** (`guard_atu_transpose_products*`): `Aᵀu` against per-column
    inner products and against the explicit sparse matrix, for random,
    all-ones and family-boundary vectors.
  - **G-COL** (`guard_col_columns_and_sums`): columns, column rows and sums
    of columns against the explicit sparse matrix.
  - **G-MUL** (multiplication tables against `Gf2a::mul`) existed only
    with cycle 9, which was reverted.

  A deliberate bug (the linear block of `i` instead of `j`) made G-ATU
  fail, so it tests what it claims. The independent checker uses none of
  the builder's patterns or `GapMatrix`'s fast paths. It shares only the
  field arithmetic, as before; that includes cycle 14's `c = 1` path in
  `Ext`, which G-FP pins, since the digests came from the original field
  code.
- **Interleaved A/B.** From cycle 5 on, each decision compares the previous
  snapshot's build and the new build in alternating runs of an
  out-of-tree probe, min-of-N each (N = 31 toy and 15 gap for `reduce`,
  51/21 for `Aᵀu`, 21/11 for encrypt), so that both see the same load. The
  toy's short operations swing by up to 1.5× between runs (the scheduler
  moves them between core types), so decisions use the best minimum over
  rounds.
- **Instances.** The toy is `GapParams::toy()` and the gap toy
  `GapParams::toy_with_gap()`, both with the identity circuit: 6,400
  columns, 137,416 and 594,184 rows, 15.3 and 67.1 million nonzeros.

**Caveat:** the host's load average was 3–11 on 10 cores during this phase,
mostly 5–9. Parallel speedups at 8 threads are unreliable.

### Baseline (cycle 0)

| Operation | Toy | Gap toy |
|---|---|---|
| `reduce`, warm | 10.31 ms | 44.86 ms |
| `reduce`, first call in a process | 14.38 ms | 64.05 ms |
| `Aᵀu` | 7.06 ms | 31.11 ms |
| Encrypt, `D = 2^8` | 17.80 ms | 76.82 ms |
| Decrypt | 568 µs | 582 µs |
| Decode the honest solution | 3.24 µs | 5.55 µs |
| `is_solution` of the honest solution | 1.34 ms | 5.88 ms |
| `solve_within`, 400 candidates | 4.78 ms | — |
| Peak RSS of a process that reduces once | 63.1 MB | 270.5 MB |
| Encrypt, `parallel` | 11.78 ms | 49.51 ms |

`reduce` spent about 72% of its time writing 15.3 million CSC entries and
28% computing the coefficient patterns of each `(s, λ)`, twice. Encrypt was
57% `reduce` and 40% `Aᵀu`; puzzles were 1.4%. Decrypt is SHA-256 alone.
`cargo test --lib gap` took 2.67 s and `cargo test` 3.92 s.

### 1. Compute the patterns once — kept

- **Hypothesis.** The patterns are computed in the counting pass and again
  in the emitting pass.
- **Change.** Compute all of them once, then count and emit.
- **Result.** `reduce` −8.2% (toy) and −9.4% (gap toy). Peak RSS +13%,
  from the stored patterns, until cycle 3.

### 2. Packed patterns — kept as the prerequisite of cycle 3

- **Change.** Patterns become bit vectors, set by shifted ORs, emitted by
  scanning their bits.
- **Result.** Computing the patterns −14% and −18%, but `reduce` +49%:
  scanning bits (0.8 ns per entry) is slower than iterating a list of row
  offsets (0.5 ns).
- **Decision.** Kept as the plan's recorded exception: cycle 3 stops
  emitting during `reduce`, and cycle 17 makes emission fast.

### 3. A structured matrix, `GapMatrix` — kept

- **Hypothesis.** Every column `(s, λ, i, j)` is the patterns of `(s, λ)`
  shifted to the blocks of `(i, j)`, so the matrix need not be explicit.
- **Change.** `GapMatrix` stores the patterns of each `(s, λ)` once and
  implements `Matrix`. `nonzeros()` counts from the patterns,
  `column_rows(c)` emits one column, and `to_sparse()` gives today's CSC
  exactly. It is `Reduction::Matrix` for both gap reductions. The limits on
  rows and nonzero entries are unchanged.
- **Check.** All guards, with G-FP digests recomputed from
  `column_rows`, and the exact nonzero counts of the layout test.
- **Result.** `reduce` 14.06 → 1.16 ms (toy) and 61.47 → 4.86 ms (gap toy),
  8.9× and 9.2× against cycle 0. Peak RSS 63.7 → 2.0 MB and
  272.3 → 3.0 MB. `Aᵀu` by gathering the bits of `u` at each column's rows
  is 2.1× slower than the CSC product, until cycle 4.

### 4. Word-level `Aᵀu` — kept

- **Change.** Copy the bits of `u` in every block to word-aligned storage
  once; then each share is the parity of word-wise inner products of the
  cell's patterns with the blocks of `(i, j)`, of `j` and of the forms.
- **Result.** `Aᵀu` 7.06 ms → 132 µs (toy) and 31.1 → 0.44 ms (gap toy)
  against cycle 0. Encrypt 17.80 → 1.60 ms and 76.8 → 5.67 ms.

### 5. Word-level columns and sums — kept

- **Change.** `column` and `sum_columns` XOR shifted pattern words instead
  of flipping one bit per entry.
- **Result.** `is_solution` 1.34 ms → 18.3 µs and 5.92 → 0.068 ms.
  `solve_within` 4.77 → 1.46 ms. `cargo test --lib gap` 2.86 → 2.40 s.

### 6. Skip zero patterns and tails — kept

- **Hypothesis.** At `c = 1` every moment pattern of a sample `s ≠ 0` is
  zero, and the label `ℓ = 0` has degree entries only for `p = 0`.
- **Change.** Inner products stop at a pattern's last nonzero word.
- **Result.** `Aᵀu` −22% (toy) and −16% (gap toy). The plan expected 5%.

### 7. Degree rows per sample — kept

- **Hypothesis.** The degree block of `ι` is `R_s(w_ℓ(p_ι))`, where
  `R_s(w)` holds `w s^{q−1−t}` for every high coefficient `t`. It is
  `𝔽₂`-linear in `w`.
- **Change.** Compute `R_s(ω^b)` for the `a` basis elements once per `s`;
  each `ι` becomes a few word XORs and one shifted OR, instead of `T`
  field products.
- **Result.** `reduce` −68% and −70%.

### 8. Label weights shared across samples — kept

- **Change.** `w_ℓ(p_ι)` depends only on `λ`: compute it once per label
  instead of once per `(s, λ)`.
- **Result.** `reduce` −28% and −35%.

### 9. Multiplication tables for `K` — reverted

- **Change.** A `q × q` table for `a ≤ 8`, logarithms to a searched
  generator above (the modulus need not be primitive), for the builder
  only, with a G-MUL test against `Gf2a::mul`.
- **Result.** `reduce` −2.4% and −2.8%: after cycles 7 and 8, few field
  products are left.
- **Decision.** Reverted (below 5% for added code), with G-MUL.

### 10. One arena for all patterns — kept

- **Change.** The cells share one `Vec<u64>` with a fixed stride, instead
  of about `q^{r+1}(m + 4)` small vectors.
- **Result.** `reduce` −24% to −28% (toy) and −5% to −8.5% (gap toy),
  encrypt −11% (toy). With an unpadded stride, `Aᵀu` was 2.3% slower at
  the toy; padding the stride to 64 bytes, so that every cell starts a
  cache line, made it equal (88.3 µs both).

### 11. Fixed overheads in `System::new` — reverted

- **Measurement first.** `System::new` was 6.6 µs of 193 µs at the toy
  (3.4%) and 18 of 873 µs at the gap toy (2.1%), mostly one allocating
  `lift` per exponent.
- **Change.** The representatives lifted into one reusable buffer:
  `System::new` 6.6 → 1.3 µs.
- **Result.** `reduce` within noise (197.0 vs 198.5 µs; 853 vs 856 µs).
  The ceiling is below the 5% bar, so the flat `forms_at` was not tried.

### 12. Parallel construction — kept (`parallel`)

- **Change.** Cells are filled with `par_chunks_exact_mut`. Each writes
  only its own words, so the result does not depend on the order. Arenas
  below 2^14 words stay sequential.
- **Result.** Best of 21/11:

  | Threads | Toy | Gap toy |
  |---|---|---|
  | sequential | 211 µs | 886 µs |
  | 1 | 199 µs | 851 µs |
  | 2 | 128 µs | 480 µs |
  | 4 | 101 µs | 327 µs |
  | 8 | 104 µs | 308 µs |

### 13. Parallel `Aᵀu` — kept (`parallel`), with a zeroization fix

- **Change.** Each cell's `m²` shares go to their own bytes, in parallel,
  and are then packed. The byte buffer is zeroized.
- **Fix.** Cycle 4's word-aligned copies of `u` were not zeroized, against
  the crate's rule for secrets; they are now `Zeroizing`.
- **Result.** `Aᵀu` at 4 threads 66.7 µs (toy, 1.3×) and 122–143 µs
  (gap toy, 2.1–2.4×). Parallel encrypt of the gap toy −17%; the toy's
  was within noise. Sequential `Aᵀu` +6.7% (toy): about 5 points are the
  zeroization of 2,100 words, the rest the per-cell restructuring.

### 14. A fast path for `E = K` — kept

- **Change.** At `c = 1`, `Ext::mul` and `Ext::scale` are one product in
  `K`, with the same coefficient masking.
- **Check.** `paper_song_theorem_7_1_extension_fields` compares `Ext::mul`
  with `Gf2a::mul` on all pairs at `c = 1`.
- **Result.** `Ext::mul` 8.55 → 5.78 ns. Decode −14% (toy) and −10% (gap
  toy); `reduce` −7% and −5%.

### 15. Incremental moment weights — kept

- **Change.** For `r = 1`, `p(j) = (j)`, so the decoder's moments use
  `w_ℓ(p(j)) = ℓ^j` incrementally: 14 lines.
- **Result.** Decode 5.03 → 2.73 µs (gap toy, −46%) and −10% (toy). Most
  of the toy's remaining moment time is evaluating `ℓ_s(ζ)`.

### 16. Buffer reuse in Berlekamp–Massey — reverted

- **Result.** BM +12% (14 terms) and +10% (62 terms). Honest moments have
  linear complexity 1, so almost no discrepancy is nonzero, and the buffer
  costs more than the clones it saves.

### 17. Vectorized `to_sparse` — kept

- **Change.** Decode each pattern's row offsets once per cell, then copy
  them, shifted, into the cell's `m²` columns
  (`SparseBuilder::extend_shifted`).
- **Result.** `to_sparse` 12.62 → 1.91 ms (toy, 6.6×, about 32 GB/s of
  entries) and 55.4 → 7.76 ms (gap toy, 7.1×).

### 18. Four accumulators in the sparse `Aᵀu` — kept

- **Change.** `SparseMatrix::transpose_mul_vec` sums each column's bits in
  four independent accumulators.
- **Result.** The toy's explicit `Aᵀu` 7.04 → 4.96 ms (1.42×). Gadget
  encrypt, 1024 gates, 328.6 → 324.9 µs: not slower.

### 19. Checker and test time — kept

- **Change.** In the independent checker only: packed output instead of a
  `Vec<bool>` per row, its own cache of label weights (computed by its own
  `weight`), and Newton's expansion in place. Aᵀu was 15% of encrypt, below
  the plan's 25% trigger for a Four-Russians product.
- **Result.** `cargo test --lib gap` 2.32 → 1.67 s (−28%),
  `paper_song_lemma_3_12_matrix_matches_checker` 2.08 → 1.30 s. Every
  checker mutation is still detected.

### 20. Final measurement

Min-of-N through the public API, sequential unless noted:

| Operation | Toy, before | Toy, after | Gap toy, before | Gap toy, after |
|---|---|---|---|---|
| `reduce`, warm | 10.31 ms | 195 µs (53×) | 44.86 ms | 869 µs (52×) |
| `reduce`, first call | 14.38 ms | 293 µs | 64.05 ms | 1.04 ms |
| `Aᵀu` | 7.06 ms | 96 µs (74×) | 31.11 ms | 302 µs (103×) |
| Encrypt | 17.80 ms | 613 µs (29×) | 76.82 ms | 1.62 ms (47×) |
| Decrypt | 568 µs | 568 µs | 582 µs | 582 µs |
| Decode | 3.24 µs | 2.48 µs | 5.55 µs | 2.85 µs |
| `is_solution` (honest) | 1.34 ms | 19.4 µs | 5.88 ms | 71.0 µs |
| `solve_within(400)` | 4.78 ms | 1.42 ms | — | — |
| `to_sparse` | — | 1.99 ms | — | 7.59 ms |
| Peak RSS | 63.1 MB | 1.9 MB | 270.5 MB | 2.9 MB |
| `reduce`, 4 threads | — | 96 µs | — | 351 µs |
| `Aᵀu`, 4 threads | — | 67 µs | — | 139 µs |
| Encrypt, 4 threads | — | 331 µs | — | 817 µs |

Encrypt is now about a third `reduce` and a sixth `Aᵀu`. The rest is
puzzle generation and the sampling of `u` and the keys, which cannot change
without changing the ciphertexts. Decrypt is unchanged: it is SHA-256
alone. `cargo test --lib gap` 2.67 → 1.67 s, and `cargo test`
3.92 → 2.44 s.

Criterion against `gap0`: `reduce` −98.1% (toy and gap toy), shares −98.3%
and −98.7%, encrypt −96.7%, decode −32.6%. Decrypt −11.8%: the code is
unchanged, so this is the host load when `gap0` was recorded.
