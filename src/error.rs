//! Errors.

use core::fmt;

/// Errors returned by this crate.
///
/// Decryption errors correspond to `Dec` outputting `⊥` in Construction 4.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Error {
    /// The statement is malformed, or its reduction produced an invalid
    /// syndrome decoding instance (for example a zero target).
    InvalidStatement,
    /// The witness does not satisfy the statement (`Support` returned `⊥`).
    InvalidWitness,
    /// The ciphertext is malformed, or does not match the statement.
    MalformedCiphertext,
    /// No key opened a puzzle (`Puz.Solve` returned `⊥`). This happens only
    /// if the ciphertext was tampered with or created for another statement.
    UnsolvablePuzzle,
    /// A parameter is out of range.
    InvalidParameters,
    /// The random number generator failed.
    Rng,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidStatement => "invalid statement",
            Self::InvalidWitness => "witness does not satisfy the statement",
            Self::MalformedCiphertext => "malformed ciphertext",
            Self::UnsolvablePuzzle => "a puzzle has no matching key",
            Self::InvalidParameters => "parameter out of range",
            Self::Rng => "random number generator failure",
        })
    }
}

impl core::error::Error for Error {}
