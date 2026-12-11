//! Reductions to syndrome decoding (Definition 3.15).
//!
//! The witness encryption scheme of Construction 4.2 works for any NP relation
//! with a reduction to syndrome decoding that has a gap:
//!
//! * **Completeness.** A valid witness gives a solution with at most `k`
//!   columns ([`Reduction::support`]).
//! * **Soundness.** If the statement is false, every solution has at least
//!   `K` columns.
//!
//! A decryptor solves at most `k` puzzles. An adversary facing a false
//! statement must solve `K` puzzles to learn anything, and by Lemma 3.11 that
//! takes about `KD` queries. The ratio `K/k` is the fine-grained security gap.
//!
//! # Provided reductions
//!
//! * [`SyndromeDecoding`]: the identity reduction for the syndrome decoding
//!   relation itself. A statement is `(A, s, k)` and a witness is a solution
//!   with at most `k` columns. Here `K = k + 1`. The real security of a
//!   statement grows with its *minimum* solution weight: if every solution of
//!   `(A, s)` has at least `K' > k` columns, Lemma 3.11 holds with `K'`.
//! * [`crate::gadget::CircuitSat`]: a simple, exactly analyzed reduction from
//!   circuit satisfiability, with `K = k + 2`. It is complete, sound and
//!   extractable, but its gap is tiny, so it shows the construction works end
//!   to end and does not give fine-grained security.
//!
//! # The gap reduction and Theorem 4.1
//!
//! The near-quadratic gap of Theorem 4.1 comes from the gap reduction —
//! Song's construction of Lemma 3.16.
//!
//! **What is here.** Its thresholds and every parameter of Theorem 4.1 are in
//! [`crate::theorem`]:
//!
//! * `M`, `k`, `K` ([`crate::theorem::GapThresholds`]);
//! * `T`, `h`, `τ`, `D` and the query budget `⌊KD/16⌋`
//!   ([`crate::theorem::Theorem41`]);
//! * the choice of `r` and `B` from `ε` ([`crate::theorem::choose_r`],
//!   [`crate::theorem::choose_b`]);
//! * an integer certificate of `T^{2−ε} ≤ KD/16`.
//!
//! All of these are cross-checked against the Lean definitions. Lean also
//! proves the security statement of Theorem 4.1 in the random-oracle model,
//! for every oracle adversary (`MerkleWE.theorem_4_1_security_rom`, built on
//! Claims B.2 and B.3), and formalizes Lemma 3.16 itself, which discharges
//! that theorem's soundness hypothesis for the gap reduction's instance of
//! any unsatisfiable circuit (`MerkleWE.Lemma316.theorem_4_1_security_rom_gap`).
//!
//! **The construction.** [`crate::gap`] implements Song's construction
//! (Song, ePrint 2026/1655, §3 and Theorem 7.1) exactly as Appendix A.1
//! specifies it: the Tseitin front end, Song's sparse quadratic encoding
//! (Lemma 3.2), the seven families of Definitions 3.8–3.11 with A.1's
//! change to the consistency conditions, `Support` from Lemma 3.13, and the
//! decoder of Appendix A.2. [`crate::gap::GapReduction`] takes circuits and
//! [`crate::gap::QuadraticGapReduction`] takes quadratic systems. With
//! [`crate::gap::GapParams::lemma_3_16`], the column count and the
//! completeness bound equal `M` and `k` of `GapThresholds` exactly, and the
//! soundness bound `R₀ = κ(q − W_deg)` is at least `K`. Only toy instances,
//! with 6,400 columns, can be built, for gate-free circuits or small
//! quadratic systems (see [`crate::gap`] for the sizes).
//!
//! **Why it is a feasibility result.** Even `v = 4` variables with `r = 1` and
//! `B = 3` give `M ≈ 6.7 · 10⁹` columns, about 110 GB of ciphertext, with a gap
//! of only `K/k ≈ 1.92`. At `v = 2`, `K < k`. Section 4.4's recipe for `ε = ½`
//! gives `(r, B) = (3, 19)`, so `T` has degree 107 in `v`, and the
//! certificate first holds at `v = 2^16`. The introduction's "degree at least
//! 72" is the minimum over all valid `(r, B)`, reached at `(5, 8)` and `(8, 5)`.

use alloc::borrow::{Cow, ToOwned};
use alloc::vec::Vec;

use crate::Error;
use crate::gf2::{BitMatrix, Matrix};
use crate::oracle::{StatementDigest, StatementHasher};
use crate::syndrome::SyndromeInstance;

/// A reduction `(Reduce, Support)` from an NP relation to syndrome decoding,
/// with thresholds `k` and `K` (Definition 3.15).
///
/// Implementations must be deterministic, and must satisfy for every
/// statement `x`, with `(A, s) = reduce(x)`:
///
/// * `columns(x) == A.cols()`;
/// * **completeness**: if `support(x, w)` is `Some(S)`, then `S` is a
///   solution of `(A, s)` (sorted, distinct indices) with
///   `|S| <= completeness_bound(x)`, and it is `Some` for every valid
///   witness;
/// * **soundness**: if `x` has no witness, every solution of `(A, s)` has at
///   least `soundness_bound(x)` columns.
pub trait Reduction {
    /// Statements (the instance `x`).
    type Statement: ?Sized;
    /// Witnesses (the string `w`).
    type Witness: ?Sized + ToOwned;
    /// The representation of the matrix `A` produced by [`reduce`](Self::reduce).
    type Matrix: Matrix + Clone;

    /// `Reduce(x)`: the syndrome decoding instance `(A, s)`, with `s ≠ 0`.
    ///
    /// A reduction whose statements already contain the instance can return
    /// it borrowed, as [`SyndromeDecoding`] does.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] if `x` is malformed.
    fn reduce<'x>(
        &self,
        statement: &'x Self::Statement,
    ) -> Result<Cow<'x, SyndromeInstance<Self::Matrix>>, Error>;

    /// `M`, the number of columns of `reduce(x)`, computed without building
    /// the matrix. Decryption uses it to check that a ciphertext fits the
    /// statement.
    fn columns(&self, statement: &Self::Statement) -> usize;

    /// `δ(x)`: a digest of an unambiguous encoding of the statement, computed
    /// with a [`StatementHasher`] labelled with the reduction's name.
    ///
    /// Ciphertexts are bound to it (see [`crate::oracle`]): the paper's
    /// ciphertext contains the statement, and this crate's ciphertexts
    /// commit to it instead. Distinct statements must have distinct
    /// encodings.
    fn digest(&self, statement: &Self::Statement) -> StatementDigest;

    /// `Support(x, w)`: a solution with at most `k` columns, or `None` (`⊥`)
    /// if `w` is not a witness for `x`.
    fn support(&self, statement: &Self::Statement, witness: &Self::Witness) -> Option<Vec<usize>>;

    /// `k`: the completeness threshold.
    fn completeness_bound(&self, statement: &Self::Statement) -> usize;

    /// `K`: the soundness threshold.
    fn soundness_bound(&self, statement: &Self::Statement) -> usize;
}

/// The decoding property of Lemma 3.16, which makes the scheme extractable
/// (Section 4.5): a solution smaller than `K` can be turned into a witness.
pub trait Decode: Reduction {
    /// Turns a solution `S` of `reduce(x)` with `|S| < K`, given as sorted
    /// distinct column indices, into a witness for `x`.
    ///
    /// **Contract.** For every solution with fewer than `K` columns, this
    /// returns `Some`. Every returned witness is valid: `support(x, w)` is
    /// `Some`. On other inputs it returns `None` or a valid witness. An
    /// implementation may succeed on more inputs than the lemma requires,
    /// since validity is all the extractor (Section 4.5) relies on. For
    /// example, [`crate::gap::GapReduction`] decodes every solution whose
    /// moments satisfy a linear recurrence shorter than `κ` with a root that
    /// encodes a witness, which includes heavy honest tables.
    fn decode(
        &self,
        statement: &Self::Statement,
        solution: &[usize],
    ) -> Option<<Self::Witness as ToOwned>::Owned>;
}

/// A statement for the [`SyndromeDecoding`] relation: "`(A, s)` has a solution
/// with at most `max_weight` columns".
///
/// Its digest `δ(x)` is computed once, at construction, since it hashes the
/// whole matrix.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SdStatement {
    instance: SyndromeInstance,
    max_weight: usize,
    digest: StatementDigest,
}

impl SdStatement {
    /// The statement "`instance` has a solution with at most `max_weight`
    /// columns".
    #[must_use]
    pub fn new(instance: SyndromeInstance, max_weight: usize) -> Self {
        let mut hasher = StatementHasher::new(b"syndrome-decoding/v1");
        hasher
            .u64(instance.rows() as u64)
            .u64(instance.columns() as u64)
            .u64(max_weight as u64)
            .words(instance.matrix().as_words())
            .words(instance.target().as_words());
        Self {
            instance,
            max_weight,
            digest: hasher.finish(),
        }
    }

    /// The instance `(A, s)`.
    #[must_use]
    pub fn instance(&self) -> &SyndromeInstance {
        &self.instance
    }

    /// The weight bound `k`.
    #[must_use]
    pub fn max_weight(&self) -> usize {
        self.max_weight
    }
}

/// The identity reduction for the syndrome decoding relation
/// `{((A, s, k), S) : Σ_{i∈S} a_i = s, |S| <= k}`.
///
/// A witness is the sorted list of the solution's columns. The thresholds are
/// `k = max_weight` and `K = max_weight + 1`: a false statement has no
/// solution with `k` or fewer columns.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SyndromeDecoding;

impl Reduction for SyndromeDecoding {
    type Statement = SdStatement;
    type Witness = [usize];
    type Matrix = BitMatrix;

    fn reduce<'x>(&self, statement: &'x SdStatement) -> Result<Cow<'x, SyndromeInstance>, Error> {
        Ok(Cow::Borrowed(&statement.instance))
    }

    fn columns(&self, statement: &SdStatement) -> usize {
        statement.instance.columns()
    }

    fn digest(&self, statement: &SdStatement) -> StatementDigest {
        statement.digest
    }

    fn support(&self, statement: &SdStatement, witness: &[usize]) -> Option<Vec<usize>> {
        (witness.len() <= statement.max_weight && statement.instance.is_solution(witness))
            .then(|| witness.to_vec())
    }

    fn completeness_bound(&self, statement: &SdStatement) -> usize {
        statement.max_weight
    }

    fn soundness_bound(&self, statement: &SdStatement) -> usize {
        statement.max_weight.saturating_add(1)
    }
}

impl Decode for SyndromeDecoding {
    fn decode(&self, statement: &SdStatement, solution: &[usize]) -> Option<Vec<usize>> {
        self.support(statement, solution)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf2::BitVec;
    use alloc::vec;

    fn statement(max_weight: usize) -> SdStatement {
        let columns = [
            BitVec::from_indices(3, [0]),
            BitVec::from_indices(3, [1]),
            BitVec::from_indices(3, [0, 1]),
            BitVec::from_indices(3, [2]),
        ];
        let instance = SyndromeInstance::new(
            BitMatrix::from_columns(3, &columns),
            BitVec::from_indices(3, [0, 1, 2]),
        )
        .unwrap();
        SdStatement::new(instance, max_weight)
    }

    #[test]
    fn support_checks_weight_and_solution() {
        let x = statement(2);
        assert_eq!(SyndromeDecoding.support(&x, &[2, 3]), Some(vec![2, 3]));
        assert_eq!(SyndromeDecoding.support(&x, &[0, 1, 3]), None, "too heavy");
        assert_eq!(
            SyndromeDecoding.support(&x, &[0, 3]),
            None,
            "not a solution"
        );
        assert_eq!(SyndromeDecoding.columns(&x), 4);
        assert_eq!(SyndromeDecoding.completeness_bound(&x), 2);
        assert_eq!(SyndromeDecoding.soundness_bound(&x), 3);
    }

    #[test]
    fn decode_returns_valid_witnesses_only() {
        let x = statement(2);
        assert_eq!(SyndromeDecoding.decode(&x, &[2, 3]), Some(vec![2, 3]));
        assert_eq!(SyndromeDecoding.decode(&x, &[0, 1, 3]), None);
    }
}
