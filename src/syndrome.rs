//! The syndrome decoding problem (Definitions 3.14 and 3.15).
//!
//! An instance is a matrix `A ∈ 𝔽₂^{ℓ×M}` with columns `a_1, …, a_M` and a
//! nonzero target `s ∈ 𝔽₂^ℓ`. A *solution* is a set `S ⊆ [M]` of columns with
//! `Σ_{i∈S} a_i = s`. Its size is the Hamming weight of the indicator vector
//! `e`, which satisfies `A e = s`.

use alloc::vec::Vec;

use crate::Error;
use crate::gf2::{BitMatrix, BitVec, Matrix, XorBasis};

/// A syndrome decoding instance `(A, s)` with `s ≠ 0`, over any [`Matrix`]
/// representation of `A` (dense by default).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SyndromeInstance<A = BitMatrix> {
    matrix: A,
    target: BitVec,
}

impl<A: Matrix> SyndromeInstance<A> {
    /// Builds the instance `(A, s)`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] if `s` is zero or its length is not
    /// the number of rows of `A`. Definition 3.15 requires `s ≠ 0`.
    pub fn new(matrix: A, target: BitVec) -> Result<Self, Error> {
        if target.len() != matrix.rows() || target.is_zero() {
            return Err(Error::InvalidStatement);
        }
        Ok(Self { matrix, target })
    }

    /// The matrix `A`.
    #[must_use]
    pub fn matrix(&self) -> &A {
        &self.matrix
    }

    /// The target `s`.
    #[must_use]
    pub fn target(&self) -> &BitVec {
        &self.target
    }

    /// The number of columns `M`, which is also the number of shares and of
    /// puzzles in a ciphertext.
    #[must_use]
    pub fn columns(&self) -> usize {
        self.matrix.cols()
    }

    /// The number of rows `ℓ`.
    #[must_use]
    pub fn rows(&self) -> usize {
        self.matrix.rows()
    }

    /// Returns `true` if `support` lists distinct in-range columns, in
    /// increasing order, that sum to `s`.
    #[must_use]
    pub fn is_solution(&self, support: &[usize]) -> bool {
        is_strictly_increasing(support)
            && support.last().is_none_or(|&last| last < self.columns())
            && self.matrix.sum_columns(support) == self.target
    }

    /// A subset of `candidates` whose columns sum to `s`, sorted increasingly,
    /// or `None` if `s ∉ span{a_i : i ∈ candidates}`. This uses Gaussian
    /// elimination, the third step of the extractor in Section 4.5.
    ///
    /// # Panics
    ///
    /// Panics if a candidate is out of range.
    #[must_use]
    pub fn solve_within(&self, candidates: &[usize]) -> Option<Vec<usize>> {
        // A repeated candidate would make the result a multiset, so work on
        // the distinct candidates.
        let mut distinct = candidates.to_vec();
        distinct.sort_unstable();
        distinct.dedup();
        let mut basis = XorBasis::new(self.rows());
        for &c in &distinct {
            basis.insert(&self.matrix.column(c));
        }
        let support: Vec<usize> = basis
            .representation(&self.target)?
            .into_iter()
            .map(|j| distinct[j])
            .collect();
        // The representation is exact by construction. The check is cheap,
        // and it means the extractor never hands `Decode` a non-solution.
        self.is_solution(&support).then_some(support)
    }
}

pub(crate) fn is_strictly_increasing(indices: &[usize]) -> bool {
    indices.windows(2).all(|w| w[0] < w[1])
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use rand_chacha::ChaCha8Rng;
    use rand_core::SeedableRng;

    fn instance() -> SyndromeInstance {
        // Columns: e0, e1, e0+e1, e2.
        let columns = [
            BitVec::from_indices(3, [0]),
            BitVec::from_indices(3, [1]),
            BitVec::from_indices(3, [0, 1]),
            BitVec::from_indices(3, [2]),
        ];
        let target = BitVec::from_indices(3, [0, 1, 2]);
        SyndromeInstance::new(BitMatrix::from_columns(3, &columns), target).unwrap()
    }

    #[test]
    fn rejects_zero_or_mismatched_targets() {
        let a = BitMatrix::zeros(3, 2);
        assert_eq!(
            SyndromeInstance::new(a.clone(), BitVec::zeros(3)),
            Err(Error::InvalidStatement)
        );
        assert_eq!(
            SyndromeInstance::new(a, BitVec::from_indices(4, [0])),
            Err(Error::InvalidStatement)
        );
    }

    #[test]
    fn checks_solutions() {
        let inst = instance();
        assert!(inst.is_solution(&[0, 1, 3]));
        assert!(inst.is_solution(&[2, 3]));
        assert!(!inst.is_solution(&[3, 2]), "unsorted");
        assert!(!inst.is_solution(&[2, 2, 3]), "repeated");
        assert!(!inst.is_solution(&[0, 1, 4]), "out of range");
        assert!(!inst.is_solution(&[0, 3]));
    }

    #[test]
    fn solves_within_candidates() {
        let inst = instance();
        assert_eq!(inst.solve_within(&[3, 2]), Some(vec![2, 3]));
        assert_eq!(inst.solve_within(&[0, 1, 2]), None);
        let mut rng = ChaCha8Rng::seed_from_u64(1);
        for _ in 0..50 {
            let a = BitMatrix::random(6, 9, &mut rng);
            let s = BitVec::random(6, &mut rng);
            if s.is_zero() {
                continue;
            }
            let inst = SyndromeInstance::new(a, s).unwrap();
            let all: Vec<usize> = (0..inst.columns()).collect();
            if let Some(support) = inst.solve_within(&all) {
                assert!(inst.is_solution(&support));
            }
        }
    }
}
