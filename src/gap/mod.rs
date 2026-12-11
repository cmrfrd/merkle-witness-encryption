//! The gap reduction — Song's construction of Lemma 3.16 (paper
//! Appendix A).
//!
//! Theorem 4.1 instantiates Construction 4.2 with this reduction from
//! satisfiability to binary syndrome decoding (Song, *Hardness of Euclidean
//! Closest Vector within n^{1/2−ε} and Binary Nearest Codeword within
//! n^{1−ε}*, ePrint 2026/1655, §3 and Theorem 7.1), with the one change of
//! paper App. A.1. A witness gives a solution with at most `R₁ = k` columns
//! (Song Lemma 3.13). If the circuit is unsatisfiable, every solution has
//! at least `R₀ ≥ K` columns (Song Lemma 6.2), and a solution lighter than
//! `R₀` decodes to a witness (paper App. A.2).
//!
//! # The construction
//!
//! 1. **Front end** ([`front_end`]): the circuit becomes a 3-CNF by
//!    Tseitin's transformation, Song's preprocessing (§3.3) gives every
//!    clause three literals, and Song's Lemma 3.2 encodes it as homogeneous
//!    quadratic forms with at most five monomials in `z = (z_0, …, z_{4m})`
//!    for `m` clauses. The `n − 4m` remaining coordinates are padding,
//!    zero in the honest assignment.
//! 2. **Fields**: `K = 𝔽_q` with `q = 2^a`, `E = K[T]/(h)` of degree `c`
//!    with `ac ≥ n`, `ζ = T mod h`, and `y_1, …, y_n` the first members of
//!    the product basis, so `enc(x) = Σ x_i y_i` is injective (§3.4).
//! 3. **The table**: one bit `T_{i,j,ℓ,s}` for `0 ≤ i, j ≤ n`, each label
//!    `ℓ ∈ L = K^r` and each sample `s ∈ S = K`, so `M = (n+1)² q^{r+1}`
//!    columns (Song (2)). The honest table of `x` puts `z zᵀ`, `z = (1, x)`,
//!    at the label `ℓ_x(s) = (P_{x,0}(s), …, P_{x,r−1}(s))` of every sample,
//!    where `P_{x,h}(ζ) = enc(x)^{d^h}` (Lemmas 3.3, 3.4 and 3.13).
//! 4. **The seven families** of Definitions 3.8, 3.10 and 3.11, expanded
//!    over `𝔽₂` (Lemma 3.12), are the rows of `A`: degree, consistency,
//!    Frobenius, linear combination, forms, symmetry and normalization. The
//!    target is 1 on the normalization rows. The source of `system.rs`
//!    documents the row layout and every coefficient.
//!
//! Two reductions share the construction. [`QuadraticGapReduction`] takes a
//! [`QuadraticSystem`] directly; [`GapReduction`] takes a [`Circuit`] and applies
//! the front end first. Song's soundness (Lemma 6.2) holds for any system
//! of forms with at most five monomials, so the quadratic layer is a
//! reduction in its own right. It is also the only way to build small
//! unsatisfiable instances, or instances with several roots, since every
//! circuit with a gate needs at least 12 variables (see below).
//!
//! # Notation
//!
//! | Song | Meaning | Paper | Code |
//! |---|---|---|---|
//! | `n` | quadratic variables | `v` (Lemma 3.16) | [`GapParams::vars`] |
//! | `H`, `b` | the affine system `Hθ = b` | `A`, `s` | [`SyndromeInstance`] |
//! | `K = 𝔽_q` | the base field | `K` is the soundness threshold | — |
//! | `L` | the label set `K^r`, and the number of forms | — | [`GapParams::labels`], [`QuadraticSystem::forms`] |
//! | `d`, `r`, `κ = d^r` | radix, axes, moment threshold | same | [`GapParams::radix`], [`GapParams::axes`], [`GapParams::kappa`] |
//! | `R₁`, `R₀` | completeness, soundness thresholds | `k`, a bound `≥ K` | [`GapParams::completeness_bound`], [`GapParams::soundness_bound`] |
//!
//! # Sizes
//!
//! | Instance | `(n, q, c, d, r)` | `M` | `R₁` | `R₀` | Rows | Nonzeros |
//! |---|---|---|---|---|---|---|
//! | [`GapParams::toy`], identity circuit | `(4, 16, 1, 8, 1)` | 6,400 | 400 | 128 | 137,416 | 15,296,542 |
//! | [`GapParams::toy_with_gap`], identity circuit | `(4, 16, 1, 32, 1)` | 6,400 | 400 | 512 | 594,184 | 67,085,998 |
//! | `(4, 256, 2, 8, 1)`, the smallest Song-valid `c = 2` | | 1,638,400 | 6,400 | 1,376 | ≈ 3.6·10⁶ | ≈ 2·10¹¹, refused |
//! | [`GapParams::lemma_3_16`]`(4, 1, 3)` | `(4, 2^14, 1, 64, 1)` | ≈ 6.7·10⁹ | 409,600 | 1,048,576 | ≈ 4.3·10⁹, refused | |
//!
//! Song's hypotheses `n ≥ 4` and `κ ≥ n + 1` force `d ≥ 8` at `r = 1`, and
//! `c = 1` needs `q ≥ 16`. With `c = 1`, `ζ = 0`, so only the sample `s = 0`
//! reaches the moments, and with `r = 1` the consistency rows vanish.
//! Every circuit needs at least four coordinates per clause: the identity
//! circuit has one clause, a gate reading one wire twice gives 12
//! coordinates, a gate with two distinct inputs 20, and `x₀ ∧ ¬x₁` 28. The
//! smallest Song-valid instance for a circuit with a gate has
//! `M ≈ 1.8·10⁸` columns, so only gate-free circuits fit the toys.
//!
//! The matrix is a [`GapMatrix`]: the coefficient patterns of each
//! `(s, λ)`, stored once (Lemma 3.12's columns differ only in where the
//! patterns go). The toys take 240 KB and 1 MB, against 61 MB and 268 MB
//! for their explicit sparse forms, and on an Apple M1 Pro they reduce in
//! about 0.2 ms and 0.9 ms, with `Aᵀu` in 0.1 ms and 0.3 ms
//! (`docs/performance.md`).
//!
//! # Example
//!
//! ```
//! use merkle_witness_encryption::circuit::CircuitBuilder;
//! use merkle_witness_encryption::reduction::{Decode, Reduction};
//! use merkle_witness_encryption::gap::{GapReduction, GapParams};
//!
//! // The identity circuit: one clause, z = (z_0, …, z_4).
//! let b = CircuitBuilder::new(1);
//! let x = b.input(0);
//! let circuit = b.build(x)?;
//!
//! let gap = GapReduction::new(GapParams::toy())?;
//! assert_eq!(gap.columns(&circuit), 6_400);
//! // The honest table: z = (1, 1, 1, 1, 0) at each of the 16 samples.
//! let support = gap.support(&circuit, &[true]).unwrap();
//! assert_eq!(support.len(), 16 * 4 * 4);
//! assert_eq!(gap.decode(&circuit, &support), Some(vec![true]));
//! assert_eq!(gap.support(&circuit, &[false]), None);
//! # Ok::<(), merkle_witness_encryption::Error>(())
//! ```
//!
//! # Lean
//!
//! `proofs/MerkleWE/Lemma316/` formalizes this construction: the front end,
//! the system with App. A.1's change, completeness (Lemma 3.13), soundness
//! (Lemmas 4.1–6.2), the decoder's correctness (App. A.2) and the
//! parameters of Lemma 3.16. It proves Theorem 4.1's security for the gap
//! reduction's instance of any unsatisfiable circuit with no soundness
//! hypothesis (`MerkleWE.Lemma316.theorem_4_1_security_rom_gap`). The Lean
//! theorems quantify over every `(A, s)` that represents the system; this
//! module's matrix is tied to it by an independent field-level checker (the
//! unit tests) and by golden data exported from the Lean definitions
//! (`tests/lean_correspondence.rs`). Soundness there needs only `d ≥ 1`, an
//! injective `enc` and forms of at most `n + 2` monomials, so it covers the
//! relaxed parameter sets the tests use; Berlekamp–Massey and root finding
//! are characterized by their output (`decode_spec`), not formalized as
//! algorithms.
//!
//! # Deviations from the paper
//!
//! * **Coefficient patterns, not a circuit.** App. A.1 represents `A` by an
//!   XOR circuit that computes `e ↦ Ae`. Here `A` is a [`GapMatrix`], which
//!   stores the coefficient patterns of the columns of each `(s, λ)` once
//!   and computes `Aᵀu`, columns and sums of columns from them; the matrix
//!   is the same, entry for entry, and [`GapMatrix::to_sparse`] gives it as
//!   an explicit [`SparseMatrix`](crate::gf2::SparseMatrix). Its size is
//!   `q^{r+1}` times the patterns of one `(s, λ)`, so it is still practical
//!   only at toy sizes. [`Reduction::reduce`] refuses instances with more
//!   than `u32::MAX` rows or possibly more than `2^30` nonzero entries
//!   before allocating anything; `2^30` entries (about 4 GiB) is the limit
//!   of the explicit form, which `to_sparse` must always be able to build.
//! * **Trivial consistency rows are omitted.** App. A.1 compares every
//!   `p ∈ 𝒫` with the representative `p(ind p)`. For `p = p(ind p)` the
//!   condition is identically zero, so it has no row. The solution set is
//!   the same.
//! * **Open choices are fixed.** Song leaves these open; this module fixes
//!   them: the modulus of `K` (the least irreducible with an odd constant
//!   term), `h` (the least monic irreducible of degree `c`, so `h = T` and
//!   `ζ = 0` when `c = 1`), the order of the `y_i` (`ω^l ζ^j` at bit
//!   `ja + l`), the representatives `p(k) = lift_{2W_syn}(k)`
//!   (Definition 3.9), clause padding (copies of the first literal), the
//!   order of the ties (by occurrence coordinate), and the order of `𝒫`.
//! * **Decoding** tries every root of the annihilator in increasing order
//!   and returns the first that decodes to a witness. It does not check the
//!   solution's weight or the system's other rows, so it also decodes heavy
//!   solutions such as honest tables.
//! * **Fixed `v`.** The paper chooses `v = Θ(n)` from the circuit. Here
//!   `v = n` is a parameter, and a circuit needing more than `n`
//!   coordinates is an [`Error::InvalidStatement`].
//! * **Implementation limits**: `a ≤ 16` and `c ≤ 3`; decoding needs
//!   `κ ≤ 2^20`.

pub mod front_end;

mod decode;
mod field;
mod index;
mod matrix;
mod params;
mod quadratic;
mod system;

#[cfg(test)]
mod checker;
#[cfg(test)]
mod tests;

use alloc::borrow::Cow;
use alloc::vec::Vec;

use crate::Error;
use crate::circuit::Circuit;
use crate::gadget::absorb_circuit;
use crate::oracle::{StatementDigest, StatementHasher};
use crate::reduction::{Decode, Reduction};
use crate::syndrome::SyndromeInstance;

use field::{Ext, Gf2a};
use front_end::Encoding;
use system::System;

pub use index::{ind, lift};
pub use matrix::GapMatrix;
pub use params::GapParams;
pub use quadratic::{Form, MAX_MONOMIALS, QuadraticSystem};

/// Absorbs `(n, a, c, b, r)`.
fn absorb_params(hasher: &mut StatementHasher, params: &GapParams) {
    hasher
        .u64(params.vars() as u64)
        .u64(u64::from(params.log2_q()))
        .u64(u64::from(params.ext_degree()))
        .u64(u64::from(params.log2_radix()))
        .u64(params.axes() as u64);
}

/// The gap reduction for a [`QuadraticSystem`] given directly: the system of
/// Song's Definitions 3.5–3.11 with paper App. A.1's change.
///
/// Statements are systems in [`GapParams::vars`] variables, and witnesses
/// are roots `x ∈ 𝔽₂^n` with `z = (1, x)`. See the module documentation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QuadraticGapReduction {
    params: GapParams,
    field: Ext,
}

impl QuadraticGapReduction {
    /// The reduction with the given parameters. This constructs the fields
    /// `K` and `E` (Song, proof of Theorem 7.1) but no tables.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] beyond the implementation
    /// limits, `q ≤ 2^16` and `c ≤ 3`.
    pub fn new(params: GapParams) -> Result<Self, Error> {
        let k = Gf2a::new(params.log2_q()).ok_or(Error::InvalidParameters)?;
        let field = Ext::new(k, params.ext_degree()).ok_or(Error::InvalidParameters)?;
        Ok(Self { params, field })
    }

    /// The parameters.
    #[must_use]
    pub const fn params(&self) -> GapParams {
        self.params
    }

    /// The system of a statement, before it is built.
    fn system(&self, statement: &QuadraticSystem) -> Result<System, Error> {
        System::new(&self.params, self.field, statement)
    }
}

impl Reduction for QuadraticGapReduction {
    type Statement = QuadraticSystem;
    type Witness = [bool];
    type Matrix = GapMatrix;

    /// `Reduce`: the seven families over `𝔽₂` (Lemma 3.12).
    ///
    /// # Errors
    ///
    /// * [`Error::InvalidStatement`] if the system does not have
    ///   [`GapParams::vars`] variables.
    /// * [`Error::InvalidParameters`] if the matrix would have more than
    ///   `u32::MAX` rows or could have more than `2^30` nonzero entries. The
    ///   checks run before anything large is allocated, so the instances of
    ///   Lemma 3.16 fail fast instead of exhausting memory.
    fn reduce<'x>(
        &self,
        statement: &'x QuadraticSystem,
    ) -> Result<Cow<'x, SyndromeInstance<GapMatrix>>, Error> {
        self.system(statement)?.build().map(Cow::Owned)
    }

    /// `M`, which does not depend on the statement.
    fn columns(&self, _statement: &QuadraticSystem) -> usize {
        self.params.columns()
    }

    /// Encodes `(n, a, c, b, r)`, then the number of variables, the number
    /// of forms, and each form as its number of monomials followed by the
    /// monomials `(i, j)`, all as `le64`s, under the label
    /// `gap-quadratic/v1`.
    fn digest(&self, statement: &QuadraticSystem) -> StatementDigest {
        let mut hasher = StatementHasher::new(b"gap-quadratic/v1");
        absorb_params(&mut hasher, &self.params);
        hasher
            .u64(statement.vars() as u64)
            .u64(statement.forms().len() as u64);
        for form in statement.forms() {
            hasher.u64(form.monomials().len() as u64);
            for &(i, j) in form.monomials() {
                hasher.u64(i as u64).u64(j as u64);
            }
        }
        hasher.finish()
    }

    /// `Support`: the honest table of `x` (Song Lemma 3.13), of weight
    /// `q·wt(z)² ≤ R₁`. Returns `None` if `x` does not have `n` entries or
    /// `z = (1, x)` is not a root of every form.
    fn support(&self, statement: &QuadraticSystem, x: &[bool]) -> Option<Vec<usize>> {
        (statement.vars() == self.params.vars() && statement.is_root(x))
            .then(|| system::honest_columns(&self.params, self.field, x))
    }

    /// `R₁ = q(n + 1)²`.
    fn completeness_bound(&self, _statement: &QuadraticSystem) -> usize {
        self.params.completeness_bound()
    }

    /// `R₀ = κ(q − W_deg)`.
    fn soundness_bound(&self, _statement: &QuadraticSystem) -> usize {
        self.params.soundness_bound()
    }
}

impl Decode for QuadraticGapReduction {
    /// The decoder of paper App. A.2: Berlekamp–Massey on the moments
    /// `u_{0,0,j}`, `j ≤ 2κ − 3`, the roots of the annihilator in `E`, and
    /// `enc⁻¹`. Returns the first root, in increasing order, that is the
    /// encoding of a root of every form, so every returned witness is valid.
    fn decode(&self, statement: &QuadraticSystem, solution: &[usize]) -> Option<Vec<bool>> {
        if statement.vars() != self.params.vars() {
            return None;
        }
        decode::assignments(&self.params, self.field, solution)?.find(|x| statement.is_root(x))
    }
}

/// The gap reduction from circuit satisfiability (Lemma 3.16, paper
/// App. A.1): the [`front_end`] and then [`QuadraticGapReduction`]'s system.
///
/// Statements are [`Circuit`]s whose encoding needs at most
/// [`GapParams::vars`] coordinates, and witnesses are input assignments.
/// See the module documentation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GapReduction {
    inner: QuadraticGapReduction,
}

impl GapReduction {
    /// The reduction with the given parameters.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] beyond the implementation
    /// limits, `q ≤ 2^16` and `c ≤ 3`.
    pub fn new(params: GapParams) -> Result<Self, Error> {
        QuadraticGapReduction::new(params).map(|inner| Self { inner })
    }

    /// The parameters.
    #[must_use]
    pub const fn params(&self) -> GapParams {
        self.inner.params
    }

    /// The encoding of a circuit, if it fits `n` variables.
    fn encoding(&self, circuit: &Circuit) -> Option<Encoding> {
        let encoding = Encoding::new(circuit);
        (encoding.coordinates() <= self.inner.params.vars()).then_some(encoding)
    }
}

impl Reduction for GapReduction {
    type Statement = Circuit;
    type Witness = [bool];
    type Matrix = GapMatrix;

    /// `Reduce(C)`: [`QuadraticGapReduction`]'s system for the encoding
    /// forms of `C`.
    ///
    /// # Errors
    ///
    /// * [`Error::InvalidStatement`] if the encoding of `C` needs more than
    ///   `n` coordinates, that is, if Tseitin and preprocessing leave more
    ///   than `n/4` clauses.
    /// * [`Error::InvalidParameters`] as for [`QuadraticGapReduction`].
    fn reduce<'x>(
        &self,
        circuit: &'x Circuit,
    ) -> Result<Cow<'x, SyndromeInstance<GapMatrix>>, Error> {
        let system = Encoding::new(circuit).system(self.inner.params.vars())?;
        self.inner.system(&system)?.build().map(Cow::Owned)
    }

    /// `M`, which does not depend on the circuit.
    fn columns(&self, _circuit: &Circuit) -> usize {
        self.inner.params.columns()
    }

    /// Encodes `(n, a, c, b, r)` as `le64`s, then the circuit exactly as
    /// [`crate::gadget::CircuitSat`] does, under the label `gap/v1`.
    fn digest(&self, circuit: &Circuit) -> StatementDigest {
        let mut hasher = StatementHasher::new(b"gap/v1");
        absorb_params(&mut hasher, &self.inner.params);
        absorb_circuit(&mut hasher, circuit);
        hasher.finish()
    }

    /// `Support(C, x)`: the honest table of the honest assignment of `x`
    /// (Song Lemmas 3.2 and 3.13), padded with zeros to `n` variables.
    /// Returns `None` if `C(x) ≠ 1` or the circuit does not fit.
    fn support(&self, circuit: &Circuit, input: &[bool]) -> Option<Vec<usize>> {
        if circuit.eval(input) != Ok(true) {
            return None;
        }
        let mut z = self.encoding(circuit)?.assignment(input)?;
        z.resize(self.inner.params.vars() + 1, false);
        Some(system::honest_columns(
            &self.inner.params,
            self.inner.field,
            &z[1..],
        ))
    }

    /// `R₁ = q(n + 1)²`.
    fn completeness_bound(&self, _circuit: &Circuit) -> usize {
        self.inner.params.completeness_bound()
    }

    /// `R₀ = κ(q − W_deg)`.
    fn soundness_bound(&self, _circuit: &Circuit) -> usize {
        self.inner.params.soundness_bound()
    }
}

impl Decode for GapReduction {
    /// The decoder of paper App. A.2, then the circuit's input read back
    /// from each candidate `x`: each input wire is the bit at its first
    /// occurrence, or `false` if it does not occur. Returns the first input
    /// that satisfies the circuit, so every returned witness is valid.
    fn decode(&self, circuit: &Circuit, solution: &[usize]) -> Option<Vec<bool>> {
        let encoding = self.encoding(circuit)?;
        decode::assignments(&self.inner.params, self.inner.field, solution)?
            .filter_map(|x| {
                let z: Vec<bool> = core::iter::once(true).chain(x).collect();
                encoding.readback(&z)
            })
            .find(|input| circuit.eval(input) == Ok(true))
    }
}
