//! The extractor of Section 4.5.
//!
//! The scheme is *extractable*: an efficient adversary that distinguishes
//! encryptions of 0 and 1 under a statement must "know" a witness. The proof
//! is constructive, and [`extract`] implements it:
//!
//! 1. Encrypt 0 under the statement, answering oracle queries with a lazily
//!    sampled random function ([`LazyOracle`]). The extractor thus knows the
//!    key `z_i` of every puzzle.
//! 2. Run the adversary on the ciphertext against the same oracle. Let `U` be
//!    the set of puzzles it *solves*, meaning it queries `H(0, i, z_i, j)` for
//!    some `j < h` or `H(1, i, z_i, 0)`.
//! 3. If `|U| >= K` or `s ∉ span{a_i : i ∈ U}`, give up. Otherwise find a
//!    solution `S ⊆ U` by Gaussian elimination.
//! 4. Decode `S` into a witness ([`Decode`]).
//!
//! By Lemmas 3.11 and 3.13, an adversary with advantage `α` making at most
//! `⌊KD/16⌋` queries makes the extractor succeed with probability at least
//! `α − 2^{−K}`.
//!
//! The extractor is a proof artifact, not something an honest user runs. Its
//! purpose here is to exercise the security argument against concrete
//! adversaries in tests.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;

use crate::Error;
use crate::gf2::BitVec;
use crate::oracle::{Output, Query, RandomOracle};
use crate::reduction::Decode;
use crate::we::{Ciphertext, Coins, WitnessEncryption, encrypt_with_coins};

/// A random oracle sampled lazily: each new query gets a fresh uniform
/// answer, and each repeated query gets its earlier answer.
pub struct LazyOracle<'r, G: ?Sized> {
    rng: &'r mut G,
    answers: BTreeMap<Query, Output>,
}

impl<'r, G: rand_core::CryptoRng + ?Sized> LazyOracle<'r, G> {
    /// An oracle with no answers fixed yet, drawing fresh answers from `rng`.
    #[must_use]
    pub fn new(rng: &'r mut G) -> Self {
        Self {
            rng,
            answers: BTreeMap::new(),
        }
    }

    /// The number of distinct queries answered so far.
    #[must_use]
    pub fn distinct_queries(&self) -> usize {
        self.answers.len()
    }
}

impl<G: ?Sized> core::fmt::Debug for LazyOracle<'_, G> {
    /// Shows how many answers are fixed, but not the answers or the RNG.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LazyOracle")
            .field("distinct_queries", &self.answers.len())
            .finish_non_exhaustive()
    }
}

impl<G: rand_core::CryptoRng + ?Sized> RandomOracle for LazyOracle<'_, G> {
    fn query(&mut self, query: Query) -> Output {
        *self.answers.entry(query).or_insert_with(|| {
            let mut answer = [0u8; 32];
            self.rng.fill_bytes(&mut answer);
            answer
        })
    }
}

/// An adversary against the scheme: it receives a ciphertext and oracle
/// access, and outputs a guess for the encrypted bit.
///
/// Closures `FnMut(&Ciphertext, &mut dyn RandomOracle) -> bool` are
/// adversaries.
pub trait Adversary {
    /// Runs the adversary on `ciphertext` with access to `oracle`.
    fn run(&mut self, ciphertext: &Ciphertext, oracle: &mut dyn RandomOracle) -> bool;
}

impl<F> Adversary for F
where
    F: FnMut(&Ciphertext, &mut dyn RandomOracle) -> bool,
{
    fn run(&mut self, ciphertext: &Ciphertext, oracle: &mut dyn RandomOracle) -> bool {
        self(ciphertext, oracle)
    }
}

/// The outcome of [`extract`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Extraction<W> {
    /// A witness for the statement.
    Witness(W),
    /// The adversary solved at least `K` puzzles (the number is given), so
    /// step 3 aborts. Lemma 3.11 bounds the probability of this by
    /// `C(Q, K) · D^{−K}`.
    TooManySolved(usize),
    /// The solved puzzles (the number is given) do not span the target, so
    /// the adversary learned nothing about the bit (Lemma 3.13).
    NotInSpan(usize),
    /// The solution did not decode. This cannot happen for a correct
    /// [`Decode`] implementation.
    DecodeFailed,
}

/// Wraps the extractor's oracle and records which puzzles get solved.
struct Watch<'a, O: ?Sized> {
    inner: &'a mut O,
    keys: &'a [u64],
    hashes: u32,
    solved: BitVec,
}

impl<O: RandomOracle + ?Sized> RandomOracle for Watch<'_, O> {
    fn query(&mut self, query: Query) -> Output {
        let relevant = match query {
            Query::Tag { j, .. } => j < self.hashes,
            Query::Mask { .. } => true,
        };
        if let Ok(i) = usize::try_from(query.index())
            && relevant
            && self.keys.get(i) == Some(&query.key())
        {
            self.solved.set(i, true);
        }
        self.inner.query(query)
    }
}

/// The extractor `E_A(1^λ, x)` of Section 4.5 for the adversary `adversary`.
///
/// # Errors
///
/// Returns [`Error::InvalidStatement`] if the statement cannot be reduced.
pub fn extract<R, A, G>(
    scheme: &WitnessEncryption<R>,
    statement: &R::Statement,
    adversary: &mut A,
    rng: &mut G,
) -> Result<Extraction<<R::Witness as ToOwned>::Owned>, Error>
where
    R: Decode,
    A: Adversary + ?Sized,
    G: rand_core::CryptoRng + ?Sized,
{
    let reduction = scheme.reduction();
    let params = scheme.params();
    let instance = reduction.reduce(statement)?;

    // Step 1: encrypt 0 with respect to a lazily sampled oracle.
    let coins = Coins::sample(&instance, params, rng)?;
    let mut oracle = LazyOracle::new(rng);
    let ciphertext = encrypt_with_coins(&mut oracle, params, &instance, false, &coins);

    // Step 2: run the adversary against the same oracle and record U.
    let mut watch = Watch {
        inner: &mut oracle,
        keys: &coins.keys,
        hashes: u32::from(params.hashes()),
        solved: BitVec::zeros(instance.columns()),
    };
    adversary.run(&ciphertext, &mut watch);
    let solved: alloc::vec::Vec<usize> = watch.solved.iter_ones().collect();

    // Step 3: give up if U is too large or does not span s.
    if solved.len() >= reduction.soundness_bound(statement) {
        return Ok(Extraction::TooManySolved(solved.len()));
    }
    let Some(solution) = instance.solve_within(&solved) else {
        return Ok(Extraction::NotInSpan(solved.len()));
    };

    // Step 4: decode the small solution.
    Ok(reduction
        .decode(statement, &solution)
        .map_or(Extraction::DecodeFailed, Extraction::Witness))
}
