# AGENTS.md

## Project

A Rust implementation of **"Witness Encryption from Merkle Puzzles"** by Ziyi
Guan (MIT) and Eylon Yogev (Bar-Ilan), IACR ePrint 2026/3124:
<https://eprint.iacr.org/2026/3124>. Local copies of the papers, if present,
are `paper.pdf` and `song.pdf`; they are git-ignored and never published.

`README.md` is the overview for people; this file is the guide for agents.

The scheme encrypts a bit under an NP statement using only a random oracle
(SHA-256):

1. reduce the statement to syndrome decoding;
2. secret-share the bit with a random linear function;
3. hide each share in a Merkle puzzle.

A decryptor with a witness opens at most `k` puzzles. On a false statement, an
adversary must open `K` puzzles, which takes about `KD` oracle queries
(Lemma 3.11).

This is research code. It is not audited and must not protect real data.

## Status

- **Construction 4.2:** complete (encrypt, decrypt, ciphertext serialization).
- **Section 4.5:** the extractor is complete.
- **Reductions:**
  - the identity reduction for syndrome decoding;
  - an exact, machine-checked circuit-SAT gadget with `K = k + 2`. This gadget gives correctness and extractability, but **no meaningful fine-grained gap**.
- **The gap reduction — Song's construction of Lemma 3.16:** implemented in `src/gap/` exactly as the paper's App. A.1/A.2 specify it, from Song's paper (ePrint 2026/1655, <https://eprint.iacr.org/2026/1655>): Tseitin 3-CNF → Song §3.3 preprocessing → Lemma 3.2 quadratic forms → the binary affine system of Definitions 3.5–3.11 (with A.1's representative-only consistency), and the decoder of A.2 (Berlekamp–Massey, root finding, `enc⁻¹`). Two layers: `gap::QuadraticGapReduction` (`Statement = QuadraticSystem`) and `gap::GapReduction` (`Statement = Circuit`). Their matrix is a `gap::GapMatrix`, which stores the coefficient patterns that the columns of each `(s, λ)` share and computes `Aᵀu`, columns and sums of columns from them; `GapMatrix::to_sparse` gives the same matrix as an explicit `SparseMatrix`, entry for entry. `GapParams::lemma_3_16` reproduces Lemma 3.16's `M`, `k` exactly and `R₀ ≥ K`, with `c = ⌈v/log₂q⌉` (1 for small `v`, so `W_deg = 0`). **Sizes:** with Song's encoding one gate already needs 12–20 quadratic variables, so every circuit instance satisfying Song's hypotheses has ≥ 1.8·10⁸ columns and is refused before allocation (rows > `u32::MAX` or > 2^30 nonzeros). Buildable Song-valid instances are four-variable systems: `GapParams::toy()` (`M = 6400`, 137,416 rows, 15.3 M nonzeros, built in about 0.2 ms and 2 MB) and `toy_with_gap()` (`R₀ = 512 > R₁ = 400`; but `κ = 32 > q^r = 16`, so rank charging never triggers and that toy is sound at every weight — the gap is a parameter fact, not a tested one). Identity circuits run end to end through `GapReduction`. The matrix is checked against an independent field-level checker of the seven families (also on relaxed `c = 2`, `r = 2` instances and single columns of a Song-valid `c = 2` instance), exhaustive front-end checks (> 30,000 circuits), exhaustive solution spaces, and 28 hand-made builder mutations, all caught (`docs/mutations.md`). Lemma 3.16 remains a feasibility result: about 6.7·10⁹ columns at v = 4, and the ε = ½ certificate first holds at v = 2^16.
- **Lean:** `proofs/` machine-checks:
  - Lemma 3.13 and Lemma 3.10's union bound;
  - Claim B.3 and the final step of Lemma 3.11;
  - Construction 4.2's correctness, privacy and extraction;
  - the gadget's completeness, soundness and decoding, with the exact Rust matrix layout;
  - Theorem 4.1's parameter definitions, the §4.2 rounding, the §4.4 choices and the `T^{2−ε} ≤ KD/16` certificate;
  - **Lemma 3.16, the gap reduction** (its own section, `proofs/MerkleWE/Lemma316/`, overview in `Lemma316.lean`): the front end (Tseitin, preprocessing, Lemma 3.2: `gapForms_sat_iff`), the gap system and A.1's change (`IsSolution`, `isSolution_iff_isSolutionOriginal`), Lemma 3.12 (`isSolution_iff_residual_eq_zero`), completeness (Lemmas 3.3, 3.4, 3.13: `honest_isSolution`, `honest_weight`), soundness (Lemmas 4.1–4.3, 5.1–5.3, 6.1, 6.2: `pow_dvd_det`, `rank_charging`, `atomization`, `exists_atoms`, `isolation`, `soundness`), the decoder of A.2 (`decode_spec`), Theorem 7.1's parameter chain (`gap_twelve_Wdeg_lt_q`, `gap_K_lt_R0`), and Lemma 3.16 itself (`lemma_3_16_soundness`, `lemma_3_16_completeness`, `lemma_3_16_decoding`). Soundness needs only `d ≥ 1`, an injective `enc` and forms touching ≤ `n+2` entries — not `κ ≥ n+1`, `q > 2W_deg` or a power basis.
  - **Theorem 4.1's security in the random-oracle model, with no soundness hypothesis** (`Lemma316/Security.lean`, `theorem_4_1_security_rom_gap`, and `theorem_4_1_security_rom_gap_canonical` with no field or representation hypotheses either): for the gap system of an unsatisfiable circuit, every oracle adversary making ⌊T^{2−ε}⌋ queries (repeats allowed) has advantage below 2^{−K}. It instantiates the generic `MainTheorem.lean` `theorem_4_1_security_rom`, whose `hsound` it proves. The chain:
    - Claim B.2: oracle adversary → guesser (`ClaimB2.lean`, `claim_b2`, via a coin/oracle bijection);
    - Claim B.3, for guessers that may repeat (`RepeatedGuesses.lean`, `claim_b3_rep`);
    - Lemma 3.11 in the ROM (`Lemma311ROM.lean`, `lemma_3_11_rom`);
    - the parameter theorems of `Theorem41.lean` (`Inputs.rpow_le_of_certificate`, `chooseB_spec`, `min_degree_half`, …).

    The guessing-game version `theorem_4_1_security` is kept too.
  - **Not formalized:**
    - Berlekamp–Massey and root finding as algorithms (their output is characterized by `decode_spec`), and the running times of Lemma 3.16;
    - that Rust's particular matrix represents the system: the Lean theorems hold for every representing `(A, s)`, and Rust's matrix is tied to them by the independent checker and the golden data;
    - §4.4's asymptotic `tendsto` argument, which the integer certificate replaces.
  - **Modelling choices** (see the docstrings): block-granular oracle answers (a point query is a projection of a block), and off-domain answers as the adversary's coins.

## Layout

| Path | Paper | Contents |
|---|---|---|
| `src/oracle.rs` | Def 3.3, 3.9 | `RandomOracle` trait, `Query`, salted `Sha256Oracle`, `Counting` |
| `src/puzzle.rs` | Def 3.9, Lemma 3.10 | `generate`, `generate_with_key`, `find_key`, `solve` |
| `src/params.rs` | §4.1 | `Params` (D = 2^d, h, λ) and concrete bounds |
| `src/gf2.rs` | — | `BitVec`, `Matrix` trait, dense `BitMatrix`, sparse `SparseMatrix`, `XorBasis` |
| `src/sharing.rs` | Def 3.12, Lemma 3.13 | `sample_secret`, `fix_parity`, `share` |
| `src/syndrome.rs` | Def 3.14 | `SyndromeInstance<A: Matrix>` |
| `src/reduction.rs` | Def 3.15, Lemma 3.16 | `Reduction`, `Decode`, `SyndromeDecoding` (identity) |
| `src/circuit.rs` | Def 3.2 | `Circuit`, `Gate`, `TruthTable`, `CircuitBuilder` |
| `src/gadget.rs` | (ours) | `CircuitSat`, the circuit-SAT → SD reduction |
| `src/gap/` | Lemma 3.16, App. A; Song §§3–7 | `GapReduction`, `QuadraticGapReduction`, `GapParams` (`params.rs`), `ind`/`lift` (`index.rs`), `Form`/`QuadraticSystem` (`quadratic.rs`), Tseitin + Lemma 3.2 (`front_end.rs`), fields, BM and roots (`field.rs`), the seven families (`system.rs`), `GapMatrix`: per-`(s, λ)` patterns in one arena, word-level and parallel `Aᵀu`, `to_sparse` (`matrix.rs`), A.2 (`decode.rs`), the independent checker (`checker.rs`, tests only) |
| `src/we.rs` | Constr 4.2 | `WitnessEncryption`, `Ciphertext`, coins and encryption internals |
| `src/extract.rs` | §4.5 | `extract`, `Adversary`, `LazyOracle`, `Extraction` |
| `src/theorem.rs` | Lemma 3.16, §§4.1–4.4 | `GapThresholds`, `Theorem41`, `Epsilon`, `choose_r`, `choose_b`, exact `Pow2Multiple` |
| `tests/lemma_3_11.rs` | App. B | Claim B.3 checked exactly by enumeration, plus tightness |
| `tests/extractor.rs` | §4.5 | the extractor against scripted adversaries |
| `tests/round_trip.rs` | §4.3 | proptests: round trips, parsing, specialized oracle paths |
| `tests/lean_correspondence.rs` | — | Lean golden data (gadget matrices, Theorem 4.1 parameters, gap parameters, lifts, front end), the transcribed `Mem`, theorem inventory, escape-hatch scan |
| `tests/theorem_4_1.rs` | §§4.2–4.4 | the Lean-proven parameter inequalities, checked exactly on samples |
| `tests/gap.rs` | Lemma 3.16 | the gap reduction through the public API: toy parameters, thresholds vs `GapThresholds`, reduction contracts, witness encryption end to end, size guards, ciphertext known answers (G-CT) |
| `benches/scheme.rs` | — | Criterion benchmarks |
| `docs/performance.md` | — | two phases of 20 optimization cycles (the scheme, then the gap reduction): hypothesis, change, measurement, decision |
| `docs/mutations.md` | Lemma 3.16 | the 28 hand-made builder mutations and the tests that caught each |
| `examples/` | §1.2 | `factoring`, `syndrome_decoding`, `one_bit_argument`, `theorem_4_1`, `gap` |
| `proofs/` | — | Lean 4 + Mathlib (v4.29.1) formalization (`MerkleWE/*.lean`; Lemma 3.16 in its own section `MerkleWE/Lemma316/`) |
| `.github/workflows/ci.yml` | — | CI: the commands below, plus `lake build` and a check that the golden files are current |
| `notes/`, `videos/`, `*.pdf` | — | local only and git-ignored: private notes (including the planning record), the explainer video's pipeline and renders, copies of the papers |

## Commands

```sh
cargo test                                   # default features
cargo test --features parallel               # rayon code paths
cargo clippy --all-targets -- -D warnings
cargo clippy --all-targets --features parallel -- -D warnings
cargo fmt --check
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --features parallel
cargo bench --bench scheme                   # add `-- <filter>` for one group
cargo run --release --example factoring
(cd proofs && lake build)                    # Lean; must stay sorry-free
(cd proofs && lake env lean MerkleWE/Export.lean > golden/gadget.txt)
(cd proofs && lake env lean MerkleWE/ExportTheorem41.lean > golden/theorem41.txt)
(cd proofs && lake env lean MerkleWE/Lemma316/ExportParams.lean > golden/gap.txt)
(cd proofs && lake env lean MerkleWE/Lemma316/ExportLift.lean > golden/gap_lift.txt)
(cd proofs && lake env lean MerkleWE/Lemma316/ExportFrontEnd.lean > golden/gap_frontend.txt)
cargo +1.88 check --all-features             # MSRV (install the toolchain first)
```

Run the tests, clippy (both feature sets) and `fmt` before calling a change
done. Run `lake build` when you touch `proofs/`.

## Conventions

- **Follow the paper.** Doc comments name the definition, lemma or section
  they implement. Test names start with `paper_<item>_` where a test checks a
  paper claim. Record deviations in the crate docs (`src/lib.rs`, "Deviations
  from the paper").
- **One oracle.** Hash only through `RandomOracle`. Security is counted in
  oracle queries.
  - `find_key` and `generate` are overridable for speed. An override must be
    observationally identical: same key, same tags. `tests/round_trip.rs`
    proptests both against the provided methods.
  - `Counting` must not forward them.
- **Correctness first.**
  - Every optimization keeps the outputs bit-identical. Ciphertexts are a
    deterministic function of the RNG stream, whether `parallel` is enabled
    or not.
  - The parallel key search keeps the least-key rule of `Puz.Solve`.
  - `oracle::DOMAIN` and `oracle::STATEMENT_DOMAIN` keep the crate's original
    name, `merk-puzzle-encryption`. Don't rename them: every oracle answer,
    ciphertext and known answer depends on them, and `DOMAIN` must stay
    exactly 32 bytes so that `DOMAIN ‖ σ` fills one SHA-256 block.
- **Lean ↔ Rust.** The gadget's column and row numbering is fixed in
  `proofs/MerkleWE/RustLayout.lean`. If you change `src/gadget.rs`'s
  `Layout`, change the Lean side too, regenerate `golden/gadget.txt`, and keep
  `tests/lean_correspondence.rs` green. Also add any Lean theorem a new test
  relies on to its `CORRESPONDENCE` table.
- **The gap reduction's conventions are shared with Lean.** The front-end encoding (Tseitin
  clause order, preprocessing, padding with copies of literal 0, occurrence
  coordinates, form and tie order), `lift`/representatives and the parameter
  formulas are defined once in `proofs/MerkleWE/Lemma316/` and checked against
  `src/gap/` through `golden/gap*.txt`. Change both sides together and
  regenerate the golden files. Field choices (`K`'s modulus, `h`, `ζ`, the
  `y` order) and the row layout are Rust-only; the Lean theorems hold for any
  of them.
- **The gap matrix is pinned.** The `guard_*` tests (`src/gap/tests.rs`,
  `tests/gap.rs`) fix every column of the gap fixtures and fixed-seed
  ciphertexts to digests captured from the original explicit builder. They
  must stay green, with and without `parallel`; a change that needs new
  digests is a change of construction, not an optimization. `checker.rs`
  shares only the field arithmetic, the forms and the `Family` names with
  the builder. Keep it that way: it must never use `system.rs`'s patterns
  or `matrix.rs`'s fast paths.
- **No `unsafe`.** `unsafe_code` is forbidden crate-wide.
- **Dependencies.**
  - Runtime: `sha2`, `rand_core`, `zeroize`, and optional `rayon` behind
    `parallel`. Justify any new one.
  - The crate is `no_std` + `alloc`.
  - MSRV is 1.88 (`sha2` 0.11 needs it).
- **Secrets.** The encryption coins (`u`, keys) and the shares are zeroized
  after use.
- **Commits.** Use the repository's configured git identity, with no AI
  co-author or attribution trailers. Don't commit unless asked.
- **License.** MIT OR Apache-2.0 (`LICENSE-MIT`, `LICENSE-APACHE`), as in
  RustCrypto. `publish = false`: the crate is not on crates.io.

## Reference libraries

The API follows the RustCrypto conventions of `sha2` 0.11, `digest` 0.11,
`crypto-common` 0.2, `rand_core` 0.10, `zeroize` 1.9 and `getrandom` 0.4,
checked against their sources:

- **Randomness:**
  - `encrypt` takes `&mut G` with `G: TryCryptoRng + ?Sized` (the
    crypto-common style), so `getrandom::SysRng` works directly and failures
    become `Error::Rng`;
  - `rand_core` and `zeroize` are re-exported, since their traits appear in
    our API.
- **Secrets:** encryption coins, shares and the key stream are `Zeroizing`.
  `LazyOracle`'s `Debug` hides its RNG.
- **Hazmat:** `encrypt_with`, `decrypt_with`, `puzzle`, `sharing` and
  `extract` are documented as low-level and proof hooks. `encrypt_with`
  wraps the ciphertext's real oracle rather than replacing it, so a custom
  oracle can't produce an undecryptable or unsalted ciphertext.
- **Serialization:** canonical, length-checked, versioned (`MPWE` v2, tied by
  a test to the oracle's `v2` domain), plus `TryFrom<&[u8]>`.
- **Lints:** RustCrypto's set (`missing_debug_implementations`,
  `unused_qualifications`, `trivial_casts`, `trivial_numeric_casts`,
  `unused_lifetimes`, `clippy::unwrap_used` in the library), on top of
  clippy pedantic.
- **Not adopted, deliberately:**
  - `subtle`: the compared tags are public values.
  - A `getrandom` feature: it saves one line and costs a dependency.
  - `doc_auto_cfg`: removed in Rust 1.92, and `parallel` gates no public items.

## Deviations from the paper (all proof-preserving)

| Paper | Code | Why it is fine |
|---|---|---|
| One fresh oracle `H` per experiment | `H_{σ,x} = SHA-256(DOMAIN ‖ σ ‖ δ(x) ‖ enc(q))` with a fresh 256-bit salt `σ` per ciphertext | Without it, one table of `H(0,i,z,0)` breaks every ciphertext. With it, each ciphertext has an independent oracle unless salts collide. |
| λ-bit mask `c` | Only `lsb(c)` is stored | It is a public function of the paper's puzzle, with the same queries and the same solved set. |
| Indices `i ∈ [M]`, `z ∈ [D]`, `j ∈ [h]` | 0-based | Pinned by known-answer tests. |
| `ct` contains `C` | Statement passed to `decrypt`; the oracle input includes its digest `δ(x)` | Restores the paper's binding: under another statement the puzzles don't open (`UnsolvablePuzzle`) instead of yielding a random bit. |
| `u ← {u : ⟨u,s⟩ = b}` | Uniform `u`, then flip the pivot of `s` if needed | Exactly uniform on the hyperplane (Lean `sampler_fiber_card`). |
| Keys with `log D` bits each | Packed from a `d`-bit stream | Same distribution and the paper's `M log D` budget. |

## Notation map

| Paper | Code | Notes |
|---|---|---|
| `D` | `Params::keys()`, `2^log2_keys` | keys per puzzle |
| `h` | `Params::hashes()` | check hashes per puzzle (default 1) |
| `λ` | `Params::tag_bits()` | tag length (default 128) |
| `M`, `ℓ` | `SyndromeInstance::columns()`, `rows()` | |
| `k`, `K` | `Reduction::completeness_bound`, `soundness_bound` | |
| `(A, s)` | `SyndromeInstance` (`matrix()`, `target()`) | |
| `y = Aᵀu` | `sharing::share` | |
| `P_i = (t_1..t_h, c)` | `Ciphertext::puzzle(i)` | |
| `ε` | `theorem::Epsilon` | a rational `num/den` |
| `n`, `v`, `r`, `B`, `a`, `w` | `theorem::Theorem41Inputs` | `a` is Lemma 3.16's unspecified constant, so it is an input |
| `d`, `q`, `M`, `k`, `K` (Lemma 3.16) | `theorem::GapThresholds` | exact `c·2^e` values |
| `T`, `h`, `τ`, `D`, `η`, `⌊KD/16⌋` | `theorem::Theorem41` | `h = ⌈⌈log(n+2)⌉²/λ⌉`, rounding the log up so the result is an integer |

## Performance

`docs/performance.md` documents two phases of 20 measured optimization
cycles: the scheme, then the gap reduction. For each cycle it gives the
hypothesis, the change, how it was checked and measured, the result, and
whether it was kept or reverted.

Hardware: Apple M1 Pro. SHA-256 runs in hardware at about 20.5 ns per
compression, and puzzle solving is at that limit (one compression per key).

**Caveat on the numbers:** the host ran other heavy jobs throughout (load
average 40–140 on 10 cores). Keep/revert decisions therefore used a min-of-N
probe and explicit rayon pools rather than Criterion means.

**After phase 2** (the review fixes and statement binding):

- The specialized SHA-256 `generate` had become slower than two plain
  queries, because its per-byte tag extraction dominated once the query
  block moved behind the statement digest. Word-wise serialization fixed it:
  67.7 → 43.5 ns per puzzle.
- The circuit digest now uses 9-byte gate records: 12.9 → 5.8 µs for 1024
  gates.
- Net: encrypt (1024 gates) 351 µs, against 332 µs before binding. The
  difference is the statement digest. Puzzle solving is unchanged.

Final, min-of-N, sequential unless noted:

- encrypt, 1024-gate circuit: **758 → 332 µs**;
- decrypt, 64-gate circuit at D=2^12: **10.7 → 6.24 ms**, and **1.62 ms** with `parallel`;
- puzzle solving: **20.4 ns/key**, the SHA-256 hardware limit;
- dense `Aᵀu`: 4.7× faster;
- gadget reduction: 1.8× faster.

**Gap reduction** (second phase; toy / gap toy, min-of-N, sequential unless
noted). The explicit CSC builder became `GapMatrix`, which stores the
patterns of each `(s, λ)` once:

- `reduce`: 10.3 ms → 195 µs (53×) / 44.9 ms → 869 µs (52×);
- `Aᵀu`: 7.06 ms → 96 µs (74×) / 31.1 ms → 302 µs (103×);
- encrypt: 17.8 ms → 613 µs (29×) / 76.8 ms → 1.62 ms (47×); 331 / 817 µs
  on 4 threads;
- peak memory: 63 → 1.9 MB / 271 → 2.9 MB;
- decrypt is unchanged (SHA-256 only); `cargo test` 3.9 → 2.4 s.
