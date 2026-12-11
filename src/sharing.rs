//! Linear secret sharing of one bit (Definition 3.12, Lemma 3.13).
//!
//! `Share(A, s, b)` samples a uniform `u ∈ 𝔽₂^ℓ` subject to `⟨u, s⟩ = b` and
//! outputs the shares `y = Aᵀu`, one per column. Then:
//!
//! * the shares of any solution `S` XOR to `b`, because
//!   `⊕_{i∈S} ⟨u, a_i⟩ = ⟨u, Σ_{i∈S} a_i⟩ = ⟨u, s⟩`; and
//! * if `s ∉ span{a_i : i ∈ U}`, the shares on `U` are distributed identically
//!   for `b = 0` and `b = 1`.
//!
//! Both facts are machine-checked in `proofs/MerkleWE/Sharing.lean`
//! (`share_sum_of_solution`, `card_shares_eq`, `share_distribution_indep`).

use zeroize::Zeroizing;

use crate::gf2::{BitVec, Matrix};
use crate::syndrome::SyndromeInstance;

/// Samples `u` uniformly from the hyperplane `{u : ⟨u, s⟩ = b}`.
///
/// It draws a uniform `u` and, if `⟨u, s⟩ ≠ b`, flips coordinate `p` of `u`,
/// where `p` is the first nonzero coordinate of `s`. Each point of the
/// hyperplane has exactly two preimages, `v` and `v + e_p`, so the result is
/// uniform on the hyperplane (`sampler_fiber_card` in `Sharing.lean`). The
/// flip is branch-free ([`BitVec::xor_bit`]), with no rejection loop.
///
/// This and [`share`] are the reference forms of Definition 3.12.
/// Encryption runs the same steps from pre-sampled coins (`we::Coins`), so
/// that a fallible RNG can be used and the extractor can replay them.
///
/// # Panics
///
/// Panics if `target` is zero.
#[must_use]
pub fn sample_secret<R>(target: &BitVec, bit: bool, rng: &mut R) -> Zeroizing<BitVec>
where
    R: rand_core::CryptoRng + ?Sized,
{
    let mut u = Zeroizing::new(BitVec::random(target.len(), rng));
    fix_parity(&mut u, target, bit);
    u
}

/// The sampler's deterministic step: flips coordinate `p = first_one(s)` of
/// `u` if `⟨u, s⟩ ≠ b`, so that afterwards `⟨u, s⟩ = b`. This is `sampler` in
/// `Sharing.lean`.
///
/// # Panics
///
/// Panics if `target` is zero or the lengths differ.
pub fn fix_parity(u: &mut BitVec, target: &BitVec, bit: bool) {
    let pivot = target
        .first_one()
        .expect("syndrome decoding target must be nonzero");
    let wrong = u.dot(target) != bit;
    u.xor_bit(pivot, wrong);
}

/// `Share(A, s, b)`: the `M` shares `y = Aᵀu` of the bit `b`.
///
/// The shares determine `b` (given a solution), so they are returned
/// zeroize-on-drop, as is `u`.
#[must_use]
pub fn share<A, R>(instance: &SyndromeInstance<A>, bit: bool, rng: &mut R) -> Zeroizing<BitVec>
where
    A: Matrix,
    R: rand_core::CryptoRng + ?Sized,
{
    let u = sample_secret(instance.target(), bit, rng);
    Zeroizing::new(instance.matrix().transpose_mul_vec(&u))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf2::BitMatrix;
    use alloc::vec::Vec;
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;
    use std::collections::HashMap;

    /// Lemma 3.13, first part: the shares of every solution XOR to the bit.
    #[test]
    fn solutions_reconstruct_the_bit() {
        let mut rng = ChaCha20Rng::seed_from_u64(313);
        for _ in 0..200 {
            let a = BitMatrix::random(5, 8, &mut rng);
            let s = BitVec::random(5, &mut rng);
            let Ok(inst) = SyndromeInstance::new(a, s) else {
                continue;
            };
            for bit in [false, true] {
                let y = share(&inst, bit, &mut rng);
                for mask in 0u32..1 << inst.columns() {
                    let support: Vec<usize> = (0..inst.columns())
                        .filter(|&i| mask >> i & 1 == 1)
                        .collect();
                    if inst.is_solution(&support) {
                        let xor = support.iter().fold(false, |acc, &i| acc ^ y.get(i));
                        assert_eq!(xor, bit);
                    }
                }
            }
        }
    }

    /// Exhaustively computes the distribution of the shares on `U` over all
    /// `u` with `⟨u, s⟩ = b`.
    fn share_distribution(
        inst: &SyndromeInstance<BitMatrix>,
        set: &[usize],
        bit: bool,
    ) -> HashMap<Vec<bool>, u32> {
        let rows = inst.rows();
        let mut counts = HashMap::new();
        for code in 0u32..1 << rows {
            let u = BitVec::from_bits((0..rows).map(|r| code >> r & 1 == 1));
            if u.dot(inst.target()) != bit {
                continue;
            }
            let y = inst.matrix().transpose_mul_vec(&u);
            *counts
                .entry(set.iter().map(|&i| y.get(i)).collect())
                .or_insert(0) += 1;
        }
        counts
    }

    /// Lemma 3.13, second part, by exhaustion: for every set `U` with
    /// `s ∉ span{a_i : i ∈ U}`, the shares on `U` have the same distribution
    /// for both bits. When `s` is in the span, they differ.
    #[test]
    fn unqualified_sets_hide_the_bit() {
        let mut rng = ChaCha20Rng::seed_from_u64(1313);
        for _ in 0..40 {
            let a = BitMatrix::random(4, 6, &mut rng);
            let s = BitVec::random(4, &mut rng);
            let Ok(inst) = SyndromeInstance::new(a, s) else {
                continue;
            };
            for mask in 0u32..1 << inst.columns() {
                let set: Vec<usize> = (0..inst.columns())
                    .filter(|&i| mask >> i & 1 == 1)
                    .collect();
                let hidden = inst.solve_within(&set).is_none();
                let same =
                    share_distribution(&inst, &set, false) == share_distribution(&inst, &set, true);
                assert_eq!(hidden, same, "set {set:?}");
            }
        }
    }

    /// The sampler is exactly uniform on the hyperplane: over all `2^ℓ`
    /// inputs, every output point is hit exactly twice (`sampler_fiber_card`).
    #[test]
    fn sampler_is_two_to_one_onto_the_hyperplane() {
        let rows = 5;
        let target = BitVec::from_indices(rows, [1, 3]);
        let pivot = target.first_one().unwrap();
        assert_eq!(pivot, 1);
        for bit in [false, true] {
            let mut hits: HashMap<BitVec, u32> = HashMap::new();
            for code in 0u32..1 << rows {
                let mut u = BitVec::from_bits((0..rows).map(|r| code >> r & 1 == 1));
                let before = u.clone();
                fix_parity(&mut u, &target, bit);
                assert_eq!(u.dot(&target), bit);
                // Only the pivot coordinate may change.
                let mut diff = u.clone();
                diff ^= &before;
                assert!(diff.iter_ones().all(|i| i == pivot));
                *hits.entry(u).or_insert(0) += 1;
            }
            assert_eq!(hits.len(), 1 << (rows - 1));
            assert!(hits.values().all(|&n| n == 2));
        }
    }

    #[test]
    fn sampled_secrets_lie_on_the_hyperplane() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let target = BitVec::from_indices(100, [5, 70, 99]);
        for bit in [false, true] {
            for _ in 0..100 {
                assert_eq!(sample_secret(&target, bit, &mut rng).dot(&target), bit);
            }
        }
    }
}
