//! Scheme parameters (Section 4.1) and the concrete bounds they give.

use crate::Error;

/// Parameters of the Merkle puzzles (Definition 3.9).
///
/// * `D = 2^d`: the number of keys per puzzle, which is also the work to solve
///   one puzzle (`D/2` oracle queries on average, `D` at most).
/// * `h`: the number of check hashes per puzzle.
/// * `λ = 8 · tag_bytes`: the length of each check hash in bits. The oracle
///   output is truncated to `λ` bits, which is again a random oracle.
///
/// A wrong key matches all `h` check hashes with probability `2^{−hλ}`, so
/// solving errs with probability at most `(D − 1) · 2^{−hλ}` (Lemma 3.10).
/// The paper chooses `h = ⌈log²(n + 2) / λ⌉`. With `hλ = 128` the error is
/// negligible for every feasible `D`, which is why the default is
/// `h = 1, λ = 128`.
///
/// Security does not depend on `h` or `λ`. Lemma 3.11 is stated in `D` alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Params {
    log2_keys: u8,
    hashes: u8,
    tag_bytes: u8,
}

impl Params {
    /// Largest supported `d = log2(D)`. One puzzle at `D = 2^48` already
    /// takes days to solve.
    pub const MAX_LOG2_KEYS: u8 = 48;
    /// Largest supported number of check hashes `h`.
    pub const MAX_HASHES: u8 = 8;
    /// Largest supported check-hash length in bytes (the SHA-256 output).
    pub const MAX_TAG_BYTES: u8 = 32;

    /// `D = 2^16` keys, `h = 1` check hash of `λ = 128` bits.
    pub const DEFAULT: Self = Self {
        log2_keys: 16,
        hashes: 1,
        tag_bytes: 16,
    };

    /// Validates and builds parameters.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] unless `1 <= log2_keys <= 48`,
    /// `1 <= hashes <= 8` and `1 <= tag_bytes <= 32`. The paper requires
    /// `D >= 2` (Section 4.1).
    pub const fn new(log2_keys: u8, hashes: u8, tag_bytes: u8) -> Result<Self, Error> {
        if log2_keys >= 1
            && log2_keys <= Self::MAX_LOG2_KEYS
            && hashes >= 1
            && hashes <= Self::MAX_HASHES
            && tag_bytes >= 1
            && tag_bytes <= Self::MAX_TAG_BYTES
        {
            Ok(Self {
                log2_keys,
                hashes,
                tag_bytes,
            })
        } else {
            Err(Error::InvalidParameters)
        }
    }

    /// Default `h` and `λ` with `D = 2^log2_keys` keys.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] unless `1 <= log2_keys <= 48`.
    pub const fn with_log2_keys(log2_keys: u8) -> Result<Self, Error> {
        Self::new(log2_keys, Self::DEFAULT.hashes, Self::DEFAULT.tag_bytes)
    }

    /// `d = log2(D)`.
    #[must_use]
    pub const fn log2_keys(&self) -> u8 {
        self.log2_keys
    }

    /// `D`, the number of keys per puzzle.
    #[must_use]
    pub const fn keys(&self) -> u64 {
        1 << self.log2_keys
    }

    /// `h`, the number of check hashes per puzzle.
    #[must_use]
    pub const fn hashes(&self) -> u8 {
        self.hashes
    }

    /// Length of one check hash in bytes, `λ / 8`.
    #[must_use]
    pub const fn tag_bytes(&self) -> u8 {
        self.tag_bytes
    }

    /// `λ`, the length of one check hash in bits.
    #[must_use]
    pub const fn tag_bits(&self) -> u32 {
        8 * self.tag_bytes as u32
    }

    /// Bytes of check hashes per puzzle, `h · λ / 8`.
    #[must_use]
    pub const fn puzzle_tag_len(&self) -> usize {
        self.hashes as usize * self.tag_bytes as usize
    }

    /// A lower bound on `−log2` of the probability that one puzzle is solved
    /// incorrectly. The probability is at most `(D − 1) · 2^{−hλ} < 2^{d − hλ}`
    /// (Lemma 3.10), so this returns `hλ − d`, saturating at zero.
    #[must_use]
    pub const fn puzzle_error_bits(&self) -> u32 {
        (self.hashes as u32 * self.tag_bits()).saturating_sub(self.log2_keys as u32)
    }

    /// A lower bound on `−log2` of the correctness error of decryption with a
    /// witness that opens `k` puzzles: `k (D − 1) 2^{−hλ} ≤ 2^{⌈log2 k⌉ + d − hλ}`
    /// (Section 4.3).
    #[must_use]
    pub const fn correctness_error_bits(&self, k: usize) -> u32 {
        self.puzzle_error_bits().saturating_sub(ceil_log2(k))
    }

    /// The largest query budget `Q = ⌊K · D / 16⌋` that Lemma 3.11 covers.
    ///
    /// On a statement whose solutions all have at least `K` columns, every
    /// adversary making at most this many oracle queries has distinguishing
    /// advantage below `2^{−K}`. That is because `C(Q, K) · D^{−K} < 2^{−K}`
    /// when `16 Q ≤ K D` (Lean: `MerkleWE.lemma_3_11_final`).
    #[must_use]
    pub const fn max_queries(&self, soundness_bound: usize) -> u128 {
        (soundness_bound as u128 * self.keys() as u128) / 16
    }
}

impl Default for Params {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// `⌈log2 x⌉` for `x >= 1`, and `0` for `x = 0`.
const fn ceil_log2(x: usize) -> u32 {
    if x <= 1 {
        0
    } else {
        usize::BITS - (x - 1).leading_zeros()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_ranges() {
        assert!(Params::new(1, 1, 1).is_ok());
        assert!(Params::new(48, 8, 32).is_ok());
        assert_eq!(Params::new(0, 1, 16), Err(Error::InvalidParameters));
        assert_eq!(Params::new(49, 1, 16), Err(Error::InvalidParameters));
        assert_eq!(Params::new(16, 0, 16), Err(Error::InvalidParameters));
        assert_eq!(Params::new(16, 9, 16), Err(Error::InvalidParameters));
        assert_eq!(Params::new(16, 1, 0), Err(Error::InvalidParameters));
        assert_eq!(Params::new(16, 1, 33), Err(Error::InvalidParameters));
    }

    #[test]
    fn bounds() {
        let p = Params::DEFAULT;
        assert_eq!(p.keys(), 1 << 16);
        assert_eq!(p.puzzle_tag_len(), 16);
        assert_eq!(p.puzzle_error_bits(), 128 - 16);
        assert_eq!(p.correctness_error_bits(1), 112);
        assert_eq!(p.correctness_error_bits(1000), 112 - 10);
        assert_eq!(p.max_queries(32), 32 * 65_536 / 16);
        assert_eq!(Params::new(16, 1, 1).unwrap().puzzle_error_bits(), 0);
    }

    #[test]
    fn ceil_log2_values() {
        let expected = [
            (0, 0),
            (1, 0),
            (2, 1),
            (3, 2),
            (4, 2),
            (5, 3),
            (1024, 10),
            (1025, 11),
        ];
        for (x, log) in expected {
            assert_eq!(ceil_log2(x), log, "x = {x}");
        }
    }
}
