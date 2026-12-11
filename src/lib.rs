//! Witness encryption for NP from Merkle puzzles, in the random oracle model.
//!
//! This crate implements Ziyi Guan and Eylon Yogev, *Witness Encryption from
//! Merkle Puzzles*, IACR ePrint 2026/3124. It is the first witness encryption
//! scheme for NP built from a random oracle alone.
//!
//! **This is research code. It is not audited and must not protect real
//! data.** See [Security](#security) for what the guarantees do and do not
//! cover.
//!
//! # Witness encryption
//!
//! A sender encrypts a bit under an NP *statement*, for example "this circuit
//! is satisfiable". Anyone holding a *witness*, such as a satisfying input,
//! can decrypt. If the statement is false, the bit stays hidden.
//!
//! ```
//! use merkle_witness_encryption::{Params, WitnessEncryption};
//! use merkle_witness_encryption::circuit::CircuitBuilder;
//! use merkle_witness_encryption::gadget::CircuitSat;
//! # use rand_chacha::ChaCha20Rng;
//! # use rand_core::SeedableRng;
//! # let mut rng = ChaCha20Rng::seed_from_u64(7);
//!
//! // Statement: "I know x0, x1 with x0 ∧ ¬x1".
//! let mut b = CircuitBuilder::new(2);
//! let (x0, x1) = (b.input(0), b.input(1));
//! let not_x1 = b.not(x1);
//! let out = b.and(x0, not_x1);
//! let circuit = b.build(out)?;
//!
//! // D = 2^10 keys per puzzle.
//! let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(10)?);
//! let ciphertext = we.encrypt(&circuit, true, &mut rng)?;
//! assert_eq!(we.decrypt(&circuit, &ciphertext, &[true, false])?, true);
//! # Ok::<(), merkle_witness_encryption::Error>(())
//! ```
//!
//! Randomness comes from any [`rand_core::TryCryptoRng`], including every
//! [`rand_core::CryptoRng`]. The operating system's generator
//! `getrandom::SysRng` works directly, and its failures surface as
//! [`Error::Rng`].
//!
//! # How it works (Construction 4.2)
//!
//! 1. A [`reduction`] maps the statement to a syndrome decoding instance
//!    `(A, s)` ([`syndrome`]). A witness identifies a set of at most `k`
//!    columns of `A` summing to `s`. If the statement is false, every such
//!    set has at least `K` columns.
//! 2. The bit is secret-shared with a random linear function `u` satisfying
//!    `⟨u, s⟩ = b`. The share of column `a_i` is `⟨u, a_i⟩` ([`sharing`]).
//! 3. Each share is hidden in a Merkle puzzle that takes `D` oracle queries to
//!    open ([`puzzle`], [`oracle`]).
//!
//! A decryptor opens at most `k` puzzles, which is about `kD/2` hash
//! evaluations. On a false statement, the shares of fewer than `K` puzzles
//! are independent of the bit (Lemma 3.13), and opening `K` puzzles takes
//! about `KD` queries (Lemma 3.11).
//!
//! # Paper to code
//!
//! | Paper | Code |
//! |---|---|
//! | Definition 3.9, Merkle puzzle | [`puzzle::generate`], [`puzzle::solve`] |
//! | Lemma 3.10, puzzle correctness | [`Params::puzzle_error_bits`] |
//! | Lemma 3.11, puzzles hide unsolved bits | [`Params::max_queries`], `tests/lemma_3_11.rs` |
//! | Definition 3.12, linear secret sharing | [`sharing::share`] |
//! | Definition 3.14, syndrome decoding | [`syndrome::SyndromeInstance`] |
//! | Definition 3.15, reduction to syndrome decoding | [`reduction::Reduction`] |
//! | Lemma 3.16, decoding | [`reduction::Decode`] |
//! | Construction 4.2 | [`WitnessEncryption`] |
//! | Section 4.5, extractor | [`extract::extract`] |
//! | Lemma 3.16, thresholds of the gap reduction (Song's construction) | [`theorem::GapThresholds`] |
//! | Lemma 3.16, the gap reduction, App. A.1 | [`gap::GapReduction`], [`gap::QuadraticGapReduction`], [`gap::GapParams`] |
//! | App. A.1 front end: Tseitin, Song §3.3 and Lemma 3.2 | [`gap::front_end::Encoding`] |
//! | Lemma 3.16, decoding (App. A.2) | [`gap::GapReduction`]'s [`reduction::Decode`] |
//! | Theorem 4.1, Sections 4.1–4.4, parameters | [`theorem::Theorem41`], [`theorem::choose_r`], [`theorem::choose_b`] |
//!
//! The Lean 4 project in `proofs/` machine-checks the paper's argument:
//!
//! * Lemma 3.13 and Lemma 3.10's union bound;
//! * Claims B.2 and B.3, and so Lemma 3.11 in the random-oracle model, for
//!   every oracle adversary;
//! * correctness, privacy and extraction for Construction 4.2;
//! * Theorem 4.1's parameter choices, and its security in the random-oracle
//!   model (`theorem_4_1_security_rom`) for any instance whose solutions
//!   all have at least `K` columns (the hypothesis `hsound`);
//! * Lemma 3.16 itself, in `proofs/MerkleWE/Lemma316/`: the front end
//!   (Tseitin, Song's preprocessing and Lemma 3.2), the gap system with the
//!   change of App. A.1, completeness (Lemma 3.13), soundness (Lemmas
//!   4.1–6.2), the correctness of App. A.2's decoder, and the parameter
//!   arithmetic of Song's Theorem 7.1. This discharges `hsound`:
//!   `MerkleWE.Lemma316.theorem_4_1_security_rom_gap` proves Theorem 4.1's
//!   security for the gap reduction's instance of any unsatisfiable circuit,
//!   and `theorem_4_1_security_rom_gap_canonical` does so for the canonical
//!   fields and an instance that represents the system;
//! * completeness, soundness and decoding for [`gadget::CircuitSat`], with
//!   exactly the matrix layout this crate builds.
//!
//! Not formalized: the decoder's Berlekamp–Massey and root-finding steps as
//! algorithms (`decode_spec` characterizes what they must output: the least
//! monic annihilator of the moment window and its roots) and the running
//! times. The Lean theorems quantify over every `(A, s)` that represents
//! the gap system. The matrix [`gap`] builds is tied to that system by an
//! independent field-level checker of the seven families and by golden data
//! exported from the Lean definitions (parameters, bounded lifts and the
//! front end), not by a Lean proof about this crate's code.
//!
//! `tests/lean_correspondence.rs` checks the crate against those proofs
//! through generated values and a theorem inventory.
//!
//! # Deviations from the paper
//!
//! Each deviation keeps the paper's proofs intact. The module documentation
//! of [`oracle`] and [`puzzle`] gives the arguments.
//!
//! * **Salted oracle.** Every ciphertext draws a fresh 256-bit salt `σ`, and
//!   the oracle is `H_{σ,x} = SHA-256(DOMAIN ‖ σ ‖ δ(x) ‖ ·)`. In the paper, each
//!   security experiment has a fresh oracle. Without a salt, one table of
//!   puzzle hashes would break every ciphertext at once.
//! * **One mask bit.** A puzzle stores `lsb(c)` instead of the `λ`-bit `c`,
//!   because only the low bit carries the share. Oracle answers have 256
//!   bits: check hashes take the first `λ` bits and the mask takes the last
//!   bit. Tag and mask points are disjoint inputs, so this is the paper's
//!   oracle.
//! * **0-based indices.** Puzzle indices, keys and hash numbers start at 0.
//! * **The statement is not in the ciphertext.** It is passed to
//!   [`WitnessEncryption::decrypt`] instead, and the ciphertext's oracle is
//!   bound to the statement's digest. A ciphertext then opens only under the
//!   statement it was created for, as in the paper.
//! * **The gap reduction's matrix is stored by its patterns.** App. A.1
//!   represents this matrix by an XOR circuit; [`gap`] stores the
//!   coefficient patterns its columns share ([`gap::GapMatrix`], with the
//!   explicit sparse form available), which is practical only at toy
//!   sizes, omits the identically zero consistency rows, and fixes the
//!   choices Song leaves open. The [`gap`] module documentation lists every
//!   difference.
//!
//! # Reductions
//!
//! The paper instantiates step 1 with the gap reduction (Song's construction
//! of Lemma 3.16), which gives the near-quadratic gap of Theorem 4.1 but has
//! astronomically many columns even for tiny circuits (see [`reduction`]).
//! This crate provides:
//!
//! * [`reduction::SyndromeDecoding`]: statements are syndrome decoding
//!   instances themselves. Security is governed by the minimum solution
//!   weight, which is large for random instances.
//! * [`gadget::CircuitSat`]: an exact, machine-checked reduction from circuit
//!   satisfiability with `K = k + 2`. It is complete, sound and extractable,
//!   but its gap gives **no meaningful fine-grained security**.
//!
//! * [`gap::GapReduction`]: the gap reduction (Lemma 3.16), exactly as
//!   App. A.1 specifies it, and [`gap::QuadraticGapReduction`], the same
//!   system for quadratic systems given directly. They are complete, sound
//!   below `R₀` and decodable, but only toy instances (6,400 columns, for
//!   gate-free circuits) can be built; the instances of Lemma 3.16 itself
//!   have billions of columns.
//!
//! Further reductions plug in through the [`reduction::Reduction`] trait.
//! All of Theorem 4.1's quantitative content is in [`theorem`]: its
//! thresholds, the parameter choices of Sections 4.1–4.4, and a certificate
//! for `T^{2−ε} ≤ KD/16`, all cross-checked against Lean.
//!
//! # Security
//!
//! * The guarantee is *fine-grained*. On a false statement whose solutions all
//!   have at least `K` columns, every adversary making at most `⌊KD/16⌋`
//!   oracle queries has advantage below `2^{−K}`, even with unbounded
//!   computation. Adversaries with more queries are not covered.
//! * Security rests on SHA-256 behaving as a random oracle.
//! * Decryption's timing and memory accesses depend on the witness.
//! * Secrets sampled during encryption are zeroized after use.
//!
//! # Crate features
//!
//! The crate is `no_std` and needs `alloc`.
//!
//! * `parallel` (off by default): uses [rayon](https://docs.rs/rayon) to
//!   solve the puzzles of a decryption concurrently, to split large key
//!   searches, to generate puzzles, and to compute large products `Aᵀu`.
//!   Results are bit-identical to the sequential code. Ciphertexts depend only
//!   on the RNG stream, and the key search still returns the least matching
//!   key.
//!
//! # Performance
//!
//! Solving a puzzle costs one SHA-256 compression per key tried, about 20 ns
//! on an Apple M1, which is the hardware's SHA-256 throughput. Encryption
//! makes `M(h + 1)` compressions. Syndrome decoding matrices are abstracted
//! by [`gf2::Matrix`]. The gadget uses the sparse [`gf2::SparseMatrix`], so
//! its memory and time are linear in the circuit size. The gap reduction's
//! [`gap::GapMatrix`] stores only the coefficient patterns its columns
//! share, so its toy instances build in under a millisecond. `benches/scheme.rs` has
//! Criterion benchmarks for every layer.

#![no_std]
#![warn(clippy::unwrap_used)]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod circuit;
mod error;
pub mod extract;
pub mod gadget;
pub mod gap;
pub mod gf2;
pub mod oracle;
mod params;
pub mod puzzle;
pub mod reduction;
pub mod sharing;
pub mod syndrome;
pub mod theorem;
mod we;

pub use error::Error;
pub use params::Params;
pub use we::{Ciphertext, WitnessEncryption};

/// The `rand_core` version whose traits appear in this crate's API.
pub use rand_core;
/// The `zeroize` version whose traits appear in this crate's API.
pub use zeroize;

/// The code blocks of `README.md`, compiled and run as doc tests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
