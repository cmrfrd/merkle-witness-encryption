//! Merkle puzzles in the random oracle model (Definition 3.9, Lemma 3.10).
//!
//! A puzzle `P = (t_1, …, t_h, c)` hides a bit `y` under a key `z` drawn
//! uniformly from `[D]`:
//!
//! * `t_j = H(0, i, z, j)`, truncated to `λ` bits, are the check hashes;
//! * `c = y ⊕ lsb(H(1, i, z, 0))` is the masked bit.
//!
//! The ciphertext stores only the low bit of the paper's `λ`-bit `c`, the only
//! bit that carries the share. Since the stored data is a public function of
//! the paper's puzzle, every attack on it is an attack on the paper's puzzle
//! with the same queries, and Lemma 3.11 applies unchanged.
//!
//! Solving tries keys in increasing order and returns the bit under the least
//! key whose check hashes all match. Lemma 3.10 bounds the work and the error:
//!
//! * [`generate_with_key`] makes exactly `h + 1` oracle queries;
//! * [`solve`] makes at most `hD + 1`;
//! * [`solve`] errs with probability at most `(D − 1) · 2^{−hλ}`.

use crate::oracle::{Query, RandomOracle, low_bit};
use crate::params::Params;

/// Samples a uniform key from `[D] = {0, …, D − 1}`. `D` is a power of two, so
/// masking is unbiased.
#[inline]
#[must_use]
pub fn sample_key<R: rand_core::CryptoRng + ?Sized>(params: Params, rng: &mut R) -> u64 {
    rng.next_u64() & (params.keys() - 1)
}

/// `Puz.Gen^H(i, y)` with the key `z` given: writes the `h` check hashes into
/// `tags` and returns the masked bit `c`. Makes `h + 1` oracle queries.
///
/// The puzzle hides `bit` only if `key` is uniform in `[D]` and used once.
///
/// # Panics
///
/// Panics if `tags.len() != params.puzzle_tag_len()`.
pub fn generate_with_key<O>(
    oracle: &mut O,
    params: Params,
    index: u64,
    key: u64,
    bit: bool,
    tags: &mut [u8],
) -> bool
where
    O: RandomOracle + ?Sized,
{
    oracle.generate(params, index, key, bit, tags)
}

/// `Puz.Gen^H(i, y)`: samples a uniform key, writes the check hashes into
/// `tags` and returns the masked bit. Makes `h + 1` oracle queries.
///
/// This is the one-puzzle reference form of Definition 3.9. Encryption
/// samples all its keys up front instead (`we::Coins`, from `d` random bits
/// each) and calls [`generate_with_key`].
///
/// # Panics
///
/// Panics if `tags.len() != params.puzzle_tag_len()`.
pub fn generate<O, R>(
    oracle: &mut O,
    params: Params,
    index: u64,
    bit: bool,
    rng: &mut R,
    tags: &mut [u8],
) -> bool
where
    O: RandomOracle + ?Sized,
    R: rand_core::CryptoRng + ?Sized,
{
    let key = sample_key(params, rng);
    generate_with_key(oracle, params, index, key, bit, tags)
}

/// The first step of `Puz.Solve^H(i, P)`: the least key in `[D]` whose `h`
/// check hashes all match `tags`, or `None`. Makes at most `hD` oracle
/// queries. See [`RandomOracle::find_key`].
///
/// # Panics
///
/// Panics if `tags.len() != params.puzzle_tag_len()`.
pub fn find_key<O>(oracle: &mut O, params: Params, index: u64, tags: &[u8]) -> Option<u64>
where
    O: RandomOracle + ?Sized,
{
    oracle.find_key(params, index, tags)
}

/// `Puz.Solve^H(i, P)`: recovers the hidden bit, or `None` (`⊥`) if no key
/// matches. Makes at most `hD + 1` oracle queries.
///
/// # Panics
///
/// Panics if `tags.len() != params.puzzle_tag_len()`.
pub fn solve<O>(
    oracle: &mut O,
    params: Params,
    index: u64,
    tags: &[u8],
    masked: bool,
) -> Option<bool>
where
    O: RandomOracle + ?Sized,
{
    let key = find_key(oracle, params, index, tags)?;
    Some(masked ^ low_bit(&oracle.query(Query::Mask { index, key })))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::{Counting, Sha256Oracle};
    use alloc::vec;
    use rand_chacha::ChaCha8Rng;
    use rand_core::SeedableRng;

    /// Lemma 3.10, query counts: `Gen` makes exactly `h + 1` queries and
    /// `Solve` at most `hD + 1`, and `Solve` returns the hidden bit.
    #[test]
    fn paper_lemma_3_10_query_counts() {
        let mut rng = ChaCha8Rng::seed_from_u64(310);
        for hashes in [1, 2, 3] {
            let params = Params::new(7, hashes, 16).unwrap();
            let mut oracle = Counting::new(Sha256Oracle::new(&[9; 32], &[0; 32]));
            let mut tags = vec![0; params.puzzle_tag_len()];
            for index in 0..32u64 {
                let bit = index % 3 == 0;
                oracle.queries = 0;
                let masked = generate(&mut oracle, params, index, bit, &mut rng, &mut tags);
                assert_eq!(oracle.queries, u64::from(hashes) + 1);

                oracle.queries = 0;
                assert_eq!(solve(&mut oracle, params, index, &tags, masked), Some(bit));
                assert!(oracle.queries <= u64::from(hashes) * params.keys() + 1);
            }
        }
    }

    /// With 128-bit tags, the planted key is always the one found.
    #[test]
    fn solve_finds_the_planted_key() {
        let params = Params::new(6, 1, 16).unwrap();
        let mut oracle = Sha256Oracle::new(&[3; 32], &[0; 32]);
        let mut tags = [0u8; 16];
        for key in 0..params.keys() {
            generate_with_key(&mut oracle, params, 17, key, true, &mut tags);
            assert_eq!(find_key(&mut oracle, params, 17, &tags), Some(key));
        }
    }

    /// Lemma 3.10, error bound, measured. With `λ = 8`, `h = 1` and `D = 16`,
    /// wrong keys collide often. The error rate must not exceed
    /// `(D − 1) 2^{−hλ} = 15/256` beyond sampling noise. With `h = 2`, the
    /// bound drops to `15/65536`.
    #[test]
    fn paper_lemma_3_10_error_rate() {
        let mut rng = ChaCha8Rng::seed_from_u64(3100);
        let trials = 20_000u32;
        for (hashes, bound) in [(1u8, 15.0 / 256.0), (2, 15.0 / 65_536.0)] {
            let params = Params::new(4, hashes, 1).unwrap();
            let mut tags = vec![0; params.puzzle_tag_len()];
            let mut errors = 0u32;
            for trial in 0..trials {
                // A fresh oracle per trial, as in the lemma.
                let mut salt = [0u8; 32];
                salt[..4].copy_from_slice(&trial.to_le_bytes());
                salt[4] = hashes;
                let mut oracle = Sha256Oracle::new(&salt, &[0; 32]);
                let bit = trial % 2 == 0;
                let masked = generate(&mut oracle, params, 0, bit, &mut rng, &mut tags);
                if solve(&mut oracle, params, 0, &tags, masked) != Some(bit) {
                    errors += 1;
                }
            }
            let rate = f64::from(errors) / f64::from(trials);
            let sigma = (bound * (1.0 - bound) / f64::from(trials)).sqrt();
            assert!(
                rate <= bound + 5.0 * sigma,
                "h = {hashes}: rate {rate} > bound {bound}"
            );
        }
    }

    /// Puzzle-level known answer, pinning the λ-bit tag truncation and the
    /// mask-bit convention together (the oracle tests pin whole digests).
    /// Computed independently with Python's `hashlib` for σ = `[0x11; 32]`,
    /// δ = `[0x22; 32]`, i = 3, z = 5, h = 2, λ = 128 and hidden bit 1: the
    /// tags are the first 16 bytes of `H(0,3,5,0)` and `H(0,3,5,1)`, and the
    /// masked bit is `1 ⊕ (last byte of H(1,3,5,0) & 1)`.
    #[test]
    fn puzzle_known_answer() {
        let params = Params::new(6, 2, 16).unwrap();
        let mut oracle = Sha256Oracle::new(&[0x11; 32], &[0x22; 32]);
        let mut tags = [0u8; 32];
        let masked = generate_with_key(&mut oracle, params, 3, 5, true, &mut tags);
        let hex: alloc::string::String =
            tags.iter().fold(alloc::string::String::new(), |mut s, b| {
                use core::fmt::Write;
                write!(s, "{b:02x}").unwrap();
                s
            });
        assert_eq!(
            hex,
            "6efd6977980f9d455ef086a150bdc33265054be541dc8c5e00405f0d87543acc"
        );
        assert!(masked);
        assert_eq!(solve(&mut oracle, params, 3, &tags, masked), Some(true));
    }

    #[test]
    fn unsolvable_puzzles_are_reported() {
        let params = Params::new(4, 1, 16).unwrap();
        let mut oracle = Sha256Oracle::new(&[0; 32], &[0; 32]);
        assert_eq!(solve(&mut oracle, params, 0, &[0; 16], false), None);
    }

    /// The index separates puzzles: a puzzle does not open under another
    /// index (except with probability `D · 2^{−128}`).
    #[test]
    fn puzzles_are_bound_to_their_index() {
        let params = Params::new(6, 1, 16).unwrap();
        let mut oracle = Sha256Oracle::new(&[5; 32], &[0; 32]);
        let mut tags = [0u8; 16];
        generate_with_key(&mut oracle, params, 1, 7, false, &mut tags);
        assert_eq!(find_key(&mut oracle, params, 2, &tags), None);
    }
}
