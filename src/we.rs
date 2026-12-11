//! Witness encryption from Merkle puzzles (Construction 4.2).
//!
//! **Encryption** of a bit `b` under a statement `x`:
//!
//! 1. `(A, s) := Reduce(x)`, a syndrome decoding instance with `M` columns.
//! 2. `y := Share(A, s, b)`, one share per column (Definition 3.12).
//! 3. Hide each share in a Merkle puzzle: `P_i := Puz.Gen^H(i, y_i)`.
//!
//! **Decryption** with a witness `w`:
//!
//! 1. `S := Support(x, w)`, a solution with at most `k` columns.
//! 2. Solve the puzzles in `S` and XOR the recovered shares. This gives `b`
//!    by Lemma 3.13.
//!
//! Decryption makes at most `k(hD + 1)` oracle queries. On a false statement,
//! every solution has at least `K` columns, and an adversary must solve `K`
//! puzzles before it learns anything about `b`. That takes about `KD` queries
//! (Lemma 3.11).
//!
//! # Security caveats
//!
//! * The security guarantee is fine-grained: it holds against adversaries
//!   making at most `⌊KD/16⌋` oracle queries ([`Params::max_queries`]), where
//!   `K` is the soundness threshold of the reduction. The provided reductions
//!   have small gaps. See [`crate::reduction`].
//! * Decryption is not constant-time. The key search stops at the hidden key,
//!   and only the puzzles of the support are read. An observer of timing or
//!   memory accesses can therefore learn the keys of the solved puzzles, and
//!   from them **the plaintext bit**, as well as information about the
//!   witness. Decrypt only where such side channels are not a concern.
//! * A ciphertext encrypts one bit.

use alloc::vec;
use alloc::vec::Vec;

use zeroize::Zeroizing;

use crate::Error;
use crate::gf2::{BitVec, Matrix};
use crate::oracle::{RandomOracle, SALT_LEN, Salt, Sha256Oracle, StatementDigest};
use crate::params::Params;
use crate::puzzle;
use crate::reduction::Reduction;
use crate::sharing;
use crate::syndrome::{SyndromeInstance, is_strictly_increasing};

/// A witness encryption scheme for the relation of a [`Reduction`].
///
/// ```
/// use merkle_witness_encryption::{Params, WitnessEncryption};
/// use merkle_witness_encryption::circuit::CircuitBuilder;
/// use merkle_witness_encryption::gadget::CircuitSat;
/// # use rand_chacha::ChaCha20Rng;
/// # use rand_core::SeedableRng;
///
/// // Statement: "I know x with x0 ⊕ x1 = 1".
/// let mut b = CircuitBuilder::new(2);
/// let (x0, x1) = (b.input(0), b.input(1));
/// let out = b.xor(x0, x1);
/// let circuit = b.build(out)?;
///
/// let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(8)?);
/// # let mut rng = ChaCha20Rng::seed_from_u64(1);
/// let ciphertext = we.encrypt(&circuit, true, &mut rng)?;
/// assert!(we.decrypt(&circuit, &ciphertext, &[true, false])?);
/// # Ok::<(), merkle_witness_encryption::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WitnessEncryption<R> {
    reduction: R,
    params: Params,
}

impl<R: Reduction> WitnessEncryption<R> {
    /// The scheme of Construction 4.2 for `reduction`, with puzzle parameters
    /// `params`.
    #[must_use]
    pub const fn new(reduction: R, params: Params) -> Self {
        Self { reduction, params }
    }

    /// The reduction to syndrome decoding.
    #[must_use]
    pub const fn reduction(&self) -> &R {
        &self.reduction
    }

    /// The puzzle parameters.
    #[must_use]
    pub const fn params(&self) -> Params {
        self.params
    }

    /// `Enc^H(x, b)`: encrypts `bit` under `statement`.
    ///
    /// Encryption makes `M(h + 1)` oracle queries, where `M` is the number of
    /// columns of `Reduce(x)`. With the `parallel` feature, the puzzles are
    /// generated concurrently, and the ciphertext is the same.
    ///
    /// # Errors
    ///
    /// * [`Error::InvalidStatement`] if the statement cannot be reduced.
    /// * [`Error::Rng`] if the random number generator fails.
    pub fn encrypt<G>(
        &self,
        statement: &R::Statement,
        bit: bool,
        rng: &mut G,
    ) -> Result<Ciphertext, Error>
    where
        G: rand_core::TryCryptoRng + ?Sized,
    {
        let instance = self.reduction.reduce(statement)?;
        let coins = Coins::sample(&instance, self.params, rng)?;
        let oracle = Sha256Oracle::new(&coins.salt, &self.reduction.digest(statement));
        #[cfg(feature = "parallel")]
        let ciphertext = encrypt_with_coins_parallel(oracle, self.params, &instance, bit, &coins);
        #[cfg(not(feature = "parallel"))]
        let ciphertext = encrypt_with_coins(&mut { oracle }, self.params, &instance, bit, &coins);
        Ok(ciphertext)
    }

    /// `Dec^H(ct, w)`: decrypts `ciphertext` using `witness` for `statement`.
    ///
    /// Decryption makes at most `k(hD + 1)` oracle queries. With the
    /// `parallel` feature, the puzzles of the support are solved concurrently.
    ///
    /// # Errors
    ///
    /// * [`Error::InvalidWitness`] if `witness` is not a witness for
    ///   `statement`.
    /// * [`Error::MalformedCiphertext`] if the ciphertext's parameters differ
    ///   from this scheme's, or its size does not fit the statement.
    /// * [`Error::UnsolvablePuzzle`] if a puzzle has no matching key. This
    ///   happens when the ciphertext was created for a different statement, or
    ///   was tampered with.
    pub fn decrypt(
        &self,
        statement: &R::Statement,
        ciphertext: &Ciphertext,
        witness: &R::Witness,
    ) -> Result<bool, Error> {
        let support = self.checked_support(statement, ciphertext, witness)?;
        let oracle = self.oracle(statement, ciphertext);
        let params = self.params;
        let solve = |&i: &usize| {
            let (tags, masked) = ciphertext.puzzle_unchecked(i);
            puzzle::solve(&mut { oracle }, params, i as u64, tags, masked)
                .ok_or(Error::UnsolvablePuzzle)
        };
        #[cfg(feature = "parallel")]
        {
            use rayon::prelude::*;
            support
                .par_iter()
                .map(solve)
                .try_reduce(|| false, |a, b| Ok(a ^ b))
        }
        #[cfg(not(feature = "parallel"))]
        support
            .iter()
            .map(solve)
            .try_fold(false, |acc, share| Ok(acc ^ share?))
    }

    /// The oracle `H_{σ,x}` of a ciphertext: salted with its `σ` and bound to
    /// the statement's digest `δ(x)`.
    #[must_use]
    pub fn oracle(&self, statement: &R::Statement, ciphertext: &Ciphertext) -> Sha256Oracle {
        Sha256Oracle::new(&ciphertext.salt, &self.digest(statement))
    }

    /// The statement digest `δ(x)` (see [`Reduction::digest`]).
    #[must_use]
    pub fn digest(&self, statement: &R::Statement) -> StatementDigest {
        self.reduction.digest(statement)
    }

    /// Hazmat: [`encrypt`](Self::encrypt), with the ciphertext's oracle
    /// `H_{σ,x}` passed through `wrap` before use.
    ///
    /// This is an instrumentation hook, for example to count queries with
    /// [`crate::oracle::Counting`]. The ciphertext is the one
    /// [`encrypt`](Self::encrypt) would produce, and it decrypts normally.
    /// The wrapped oracle is returned for inspection.
    ///
    /// # Errors
    ///
    /// As for [`encrypt`](Self::encrypt).
    pub fn encrypt_with<O, F, G>(
        &self,
        wrap: F,
        statement: &R::Statement,
        bit: bool,
        rng: &mut G,
    ) -> Result<(Ciphertext, O), Error>
    where
        O: RandomOracle,
        F: FnOnce(Sha256Oracle) -> O,
        G: rand_core::TryCryptoRng + ?Sized,
    {
        let instance = self.reduction.reduce(statement)?;
        let coins = Coins::sample(&instance, self.params, rng)?;
        let mut oracle = wrap(Sha256Oracle::new(&coins.salt, &self.digest(statement)));
        let ciphertext = encrypt_with_coins(&mut oracle, self.params, &instance, bit, &coins);
        Ok((ciphertext, oracle))
    }

    /// Hazmat: [`decrypt`](Self::decrypt) against an arbitrary oracle.
    ///
    /// With the ciphertext's own oracle ([`oracle`](Self::oracle)), possibly
    /// wrapped for instrumentation, this is decryption. With another oracle,
    /// it is the decryption algorithm run in a simulated world, as an
    /// adversary does against the extractor of Section 4.5.
    ///
    /// # Errors
    ///
    /// As for [`decrypt`](Self::decrypt).
    pub fn decrypt_with<O>(
        &self,
        oracle: &mut O,
        statement: &R::Statement,
        ciphertext: &Ciphertext,
        witness: &R::Witness,
    ) -> Result<bool, Error>
    where
        O: RandomOracle + ?Sized,
    {
        let support = self.checked_support(statement, ciphertext, witness)?;
        support.iter().try_fold(false, |acc, &i| {
            let (tags, masked) = ciphertext.puzzle_unchecked(i);
            let share = puzzle::solve(oracle, self.params, i as u64, tags, masked)
                .ok_or(Error::UnsolvablePuzzle)?;
            Ok(acc ^ share)
        })
    }

    /// `Support(x, w)`, after checking that the ciphertext fits the scheme
    /// and the statement. The returned indices are distinct and in range, so
    /// solving can only fail with [`Error::UnsolvablePuzzle`].
    fn checked_support(
        &self,
        statement: &R::Statement,
        ciphertext: &Ciphertext,
        witness: &R::Witness,
    ) -> Result<Vec<usize>, Error> {
        if ciphertext.params != self.params || ciphertext.len() != self.reduction.columns(statement)
        {
            return Err(Error::MalformedCiphertext);
        }
        let support = self
            .reduction
            .support(statement, witness)
            .ok_or(Error::InvalidWitness)?;
        // A repeated index would cancel its own share; `Support` must return
        // a set (Definition 3.15).
        if !is_strictly_increasing(&support)
            || support.last().is_some_and(|&i| i >= ciphertext.len())
        {
            return Err(Error::MalformedCiphertext);
        }
        Ok(support)
    }
}

/// The encryption randomness: the salt `σ`, a uniform `u ∈ 𝔽₂^ℓ` (before its
/// parity is fixed to the message), and one uniform key per puzzle.
///
/// Sampling all coins up front, in a fixed order, makes encryption a
/// deterministic function of the coins. The extractor (Section 4.5) needs this
/// to know the keys, and it keeps the RNG out of the hashing loop. The secret
/// parts are zeroized on drop.
pub(crate) struct Coins {
    pub(crate) salt: Salt,
    pub(crate) secret: Zeroizing<BitVec>,
    pub(crate) keys: Zeroizing<Vec<u64>>,
}

impl Coins {
    /// Samples the coins, drawing `256 + ℓ + M·d` random bits: the salt, `u`
    /// and the keys, in that order.
    pub(crate) fn sample<A, G>(
        instance: &SyndromeInstance<A>,
        params: Params,
        rng: &mut G,
    ) -> Result<Self, Error>
    where
        A: Matrix,
        G: rand_core::TryCryptoRng + ?Sized,
    {
        let mut salt = [0u8; SALT_LEN];
        rng.try_fill_bytes(&mut salt).map_err(|_| Error::Rng)?;
        let secret = Zeroizing::new(random_bits(instance.rows(), rng)?);
        let keys = sample_keys(instance.columns(), params, rng)?;
        Ok(Self { salt, secret, keys })
    }
}

/// A uniformly random vector of `len` bits.
fn random_bits<G>(len: usize, rng: &mut G) -> Result<BitVec, Error>
where
    G: rand_core::TryCryptoRng + ?Sized,
{
    let mut bytes = Zeroizing::new(vec![0u8; len.div_ceil(64) * 8]);
    rng.try_fill_bytes(&mut bytes).map_err(|_| Error::Rng)?;
    let mut words: Vec<u64> = bytes
        .chunks_exact(8)
        .map(|chunk| u64::from_le_bytes(chunk.try_into().expect("8-byte chunk")))
        .collect();
    if !len.is_multiple_of(64)
        && let Some(last) = words.last_mut()
    {
        *last &= (1 << (len % 64)) - 1;
    }
    Ok(BitVec::from_words(len, words).expect("tail bits cleared"))
}

/// Samples `count` independent uniform keys from `[D]`, drawing exactly
/// `d = log2(D)` random bits per key, the paper's budget of `M log D` bits
/// (Section 4.2). Key `i` is bits `i·d .. (i+1)·d` of the random stream, read
/// little-endian.
fn sample_keys<G>(count: usize, params: Params, rng: &mut G) -> Result<Zeroizing<Vec<u64>>, Error>
where
    G: rand_core::TryCryptoRng + ?Sized,
{
    let bits = usize::from(params.log2_keys());
    let used = (count * bits).div_ceil(8);
    // Eight zero bytes of slack let every key be read as one unaligned word.
    let mut stream = Zeroizing::new(vec![0u8; used + 8]);
    rng.try_fill_bytes(&mut stream[..used])
        .map_err(|_| Error::Rng)?;
    let mask = params.keys() - 1;
    let keys = (0..count)
        .map(|i| {
            let start = i * bits;
            let word: [u8; 8] = stream[start / 8..start / 8 + 8].try_into().expect("slack");
            (u64::from_le_bytes(word) >> (start % 8)) & mask
        })
        .collect();
    Ok(Zeroizing::new(keys))
}

/// Construction 4.2, encryption steps 2–4, as a deterministic function of the
/// coins.
pub(crate) fn encrypt_with_coins<O, A>(
    oracle: &mut O,
    params: Params,
    instance: &SyndromeInstance<A>,
    bit: bool,
    coins: &Coins,
) -> Ciphertext
where
    O: RandomOracle + ?Sized,
    A: Matrix,
{
    let shares = shares(instance, bit, coins);
    let mut tags = vec![0u8; instance.columns() * params.puzzle_tag_len()];
    let words = tags
        .chunks_mut(PUZZLES_PER_WORD * params.puzzle_tag_len())
        .enumerate()
        .map(|(chunk, tags)| generate_word(oracle, params, chunk, tags, &coins.keys, &shares))
        .collect();
    ciphertext(params, coins, tags, words)
}

/// [`encrypt_with_coins`] for the salted SHA-256 oracle, generating puzzles
/// on all cores. The result is identical to the sequential one.
#[cfg(feature = "parallel")]
fn encrypt_with_coins_parallel<A: Matrix>(
    oracle: Sha256Oracle,
    params: Params,
    instance: &SyndromeInstance<A>,
    bit: bool,
    coins: &Coins,
) -> Ciphertext {
    use rayon::prelude::*;
    let shares = shares(instance, bit, coins);
    let mut tags = vec![0u8; instance.columns() * params.puzzle_tag_len()];
    let words = tags
        .par_chunks_mut(PUZZLES_PER_WORD * params.puzzle_tag_len())
        .enumerate()
        .map(|(chunk, tags)| {
            generate_word(&mut { oracle }, params, chunk, tags, &coins.keys, &shares)
        })
        .collect();
    ciphertext(params, coins, tags, words)
}

/// Puzzles whose masked bits share one word of the mask vector.
const PUZZLES_PER_WORD: usize = 64;

/// Steps 1–2: the shares `y = Aᵀu` for `u` on the hyperplane `⟨u, s⟩ = b`.
fn shares<A: Matrix>(
    instance: &SyndromeInstance<A>,
    bit: bool,
    coins: &Coins,
) -> Zeroizing<BitVec> {
    let mut secret = coins.secret.clone();
    sharing::fix_parity(&mut secret, instance.target(), bit);
    Zeroizing::new(instance.matrix().transpose_mul_vec(&secret))
}

/// Step 3 for puzzles `64·chunk ..`: writes their check hashes into `tags` and
/// returns their masked bits as one word.
fn generate_word<O>(
    oracle: &mut O,
    params: Params,
    chunk: usize,
    tags: &mut [u8],
    keys: &[u64],
    shares: &BitVec,
) -> u64
where
    O: RandomOracle + ?Sized,
{
    let first = chunk * PUZZLES_PER_WORD;
    tags.chunks_exact_mut(params.puzzle_tag_len())
        .enumerate()
        .fold(0, |word, (j, tag)| {
            let i = first + j;
            let masked =
                puzzle::generate_with_key(oracle, params, i as u64, keys[i], shares.get(i), tag);
            word | (u64::from(masked) << j)
        })
}

fn ciphertext(params: Params, coins: &Coins, tags: Vec<u8>, words: Vec<u64>) -> Ciphertext {
    let masks = BitVec::from_words(coins.keys.len(), words).expect("one word per 64 puzzles");
    Ciphertext {
        params,
        salt: coins.salt,
        tags,
        masks,
    }
}

/// A ciphertext: a salt and one Merkle puzzle per column of the reduced
/// instance.
///
/// The paper's ciphertext also contains the statement. Here the statement is
/// passed to [`WitnessEncryption::decrypt`] separately. The puzzles are bound
/// to its digest through the oracle, so they open only under that statement.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ciphertext {
    params: Params,
    salt: Salt,
    /// Puzzle-major: the `h` check hashes of puzzle `i` are at
    /// `i · hλ/8 .. (i + 1) · hλ/8`.
    tags: Vec<u8>,
    /// The masked bit of every puzzle.
    masks: BitVec,
}

/// Serialized ciphertext header: magic, version, three parameters, salt and
/// puzzle count.
const HEADER_LEN: usize = 4 + 1 + 3 + SALT_LEN + 8;
const MAGIC: [u8; 4] = *b"MPWE";
/// The format version. It matches the `v2` of [`crate::oracle::DOMAIN`].
const VERSION: u8 = 2;

impl Ciphertext {
    /// The puzzle parameters the ciphertext was created with.
    #[must_use]
    pub fn params(&self) -> Params {
        self.params
    }

    /// The salt `σ` of the ciphertext's oracle.
    #[must_use]
    pub fn salt(&self) -> &Salt {
        &self.salt
    }

    /// The number of puzzles `M`.
    #[must_use]
    pub fn len(&self) -> usize {
        self.masks.len()
    }

    /// Returns `true` if the ciphertext holds no puzzles.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.masks.is_empty()
    }

    /// Puzzle `i`: its check hashes and its masked bit.
    #[must_use]
    pub fn puzzle(&self, i: usize) -> Option<(&[u8], bool)> {
        (i < self.len()).then(|| self.puzzle_unchecked(i))
    }

    /// Puzzle `i`, for `i < len()`.
    fn puzzle_unchecked(&self, i: usize) -> (&[u8], bool) {
        let tag_len = self.params.puzzle_tag_len();
        (
            &self.tags[i * tag_len..(i + 1) * tag_len],
            self.masks.get(i),
        )
    }

    /// The length of [`to_bytes`](Self::to_bytes).
    #[must_use]
    pub fn encoded_len(&self) -> usize {
        HEADER_LEN + self.tags.len() + self.len().div_ceil(8)
    }

    /// Serializes the ciphertext.
    ///
    /// The format is `"MPWE" ‖ version ‖ d ‖ h ‖ λ/8 ‖ σ ‖ le64(M) ‖ tags ‖
    /// masks`. The tags are puzzle-major. The masks are packed eight per byte,
    /// least significant bit first, with zero padding.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_len());
        out.extend_from_slice(&MAGIC);
        out.push(VERSION);
        out.extend_from_slice(&[
            self.params.log2_keys(),
            self.params.hashes(),
            self.params.tag_bytes(),
        ]);
        out.extend_from_slice(&self.salt);
        out.extend_from_slice(&(self.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.tags);
        let mask_bytes = self.len().div_ceil(8);
        out.extend(
            self.masks
                .as_words()
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .take(mask_bytes),
        );
        out
    }

    /// Parses a ciphertext produced by [`to_bytes`](Self::to_bytes).
    ///
    /// The encoding is canonical. Trailing bytes and nonzero padding bits are
    /// rejected.
    ///
    /// # Errors
    ///
    /// Returns [`Error::MalformedCiphertext`] if `bytes` is not a valid
    /// encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let malformed = Error::MalformedCiphertext;
        let header = bytes.get(..HEADER_LEN).ok_or(malformed)?;
        if header[..4] != MAGIC || header[4] != VERSION {
            return Err(malformed);
        }
        let params = Params::new(header[5], header[6], header[7]).map_err(|_| malformed)?;
        let salt: Salt = header[8..8 + SALT_LEN].try_into().map_err(|_| malformed)?;
        let count = u64::from_le_bytes(header[8 + SALT_LEN..].try_into().map_err(|_| malformed)?);
        let count = usize::try_from(count).map_err(|_| malformed)?;

        let tags_len = count
            .checked_mul(params.puzzle_tag_len())
            .ok_or(malformed)?;
        let mask_len = count.div_ceil(8);
        let expected = HEADER_LEN
            .checked_add(tags_len)
            .and_then(|n| n.checked_add(mask_len))
            .ok_or(malformed)?;
        if bytes.len() != expected {
            return Err(malformed);
        }
        let tags = bytes[HEADER_LEN..HEADER_LEN + tags_len].to_vec();
        let words = bytes[HEADER_LEN + tags_len..]
            .chunks(8)
            .map(|chunk| {
                let mut word = [0u8; 8];
                word[..chunk.len()].copy_from_slice(chunk);
                u64::from_le_bytes(word)
            })
            .collect();
        let masks = BitVec::from_words(count, words).ok_or(malformed)?;
        Ok(Self {
            params,
            salt,
            tags,
            masks,
        })
    }
}

impl TryFrom<&[u8]> for Ciphertext {
    type Error = Error;

    /// See [`Ciphertext::from_bytes`].
    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_bytes(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Circuit, CircuitBuilder};
    use crate::gadget::CircuitSat;
    use crate::gf2::BitMatrix;
    use crate::oracle::Counting;
    use crate::reduction::{SdStatement, SyndromeDecoding};
    use rand_chacha::ChaCha20Rng;
    use rand_core::{Rng, SeedableRng};

    fn rng() -> ChaCha20Rng {
        ChaCha20Rng::seed_from_u64(42)
    }

    fn small_params() -> Params {
        Params::with_log2_keys(6).unwrap()
    }

    /// `(x0 ∧ x1) ⊕ x2`.
    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new(3);
        let (x0, x1, x2) = (b.input(0), b.input(1), b.input(2));
        let t = b.and(x0, x1);
        let out = b.xor(t, x2);
        b.build(out).unwrap()
    }

    /// Construction 4.2 is correct for every satisfying input and both bits.
    /// Lean: `MerkleWE.dec_correct`.
    #[test]
    fn paper_section_4_3_correctness_circuit() {
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let c = circuit();
        let mut rng = rng();
        for bits in 0..8u8 {
            let w = [bits & 1 == 1, bits & 2 == 2, bits & 4 == 4];
            for bit in [false, true] {
                let ct = we.encrypt(&c, bit, &mut rng).unwrap();
                if c.eval(&w).unwrap() {
                    assert_eq!(we.decrypt(&c, &ct, &w), Ok(bit));
                } else {
                    assert_eq!(we.decrypt(&c, &ct, &w), Err(Error::InvalidWitness));
                }
            }
        }
    }

    #[test]
    fn paper_section_4_3_correctness_syndrome_decoding() {
        let mut rng = rng();
        let we = WitnessEncryption::new(SyndromeDecoding, small_params());
        for _ in 0..20 {
            let a = BitMatrix::random(32, 64, &mut rng);
            let planted = [3usize, 17, 40, 63];
            let s = a.sum_columns(&planted);
            let Ok(instance) = SyndromeInstance::new(a, s) else {
                continue;
            };
            let x = SdStatement::new(instance, 4);
            let bit = rng.next_u32() & 1 == 1;
            let ct = we.encrypt(&x, bit, &mut rng).unwrap();
            assert_eq!(we.decrypt(&x, &ct, &planted), Ok(bit));
            assert_eq!(we.decrypt(&x, &ct, &[3, 17]), Err(Error::InvalidWitness));
        }
    }

    /// Section 4.2: encryption makes `M(h + 1)` queries and decryption at
    /// most `k(hD + 1)`.
    #[test]
    fn paper_section_4_2_query_counts() {
        let c = circuit();
        for hashes in [1, 2] {
            let params = Params::new(5, hashes, 16).unwrap();
            let we = WitnessEncryption::new(CircuitSat, params);
            let (ct, counted) = we
                .encrypt_with(Counting::new, &c, true, &mut rng())
                .unwrap();
            let m = CircuitSat.columns(&c) as u64;
            assert_eq!(counted.queries, m * (u64::from(hashes) + 1));
            // The instrumented ciphertext is an ordinary one.
            assert_eq!(we.decrypt(&c, &ct, &[true, true, false]), Ok(true));

            let mut oracle = Counting::new(we.oracle(&c, &ct));
            assert_eq!(
                we.decrypt_with(&mut oracle, &c, &ct, &[true, true, false]),
                Ok(true)
            );
            let k = CircuitSat.completeness_bound(&c) as u64;
            assert!(oracle.queries <= k * (u64::from(hashes) * params.keys() + 1));
        }
    }

    /// Encryption is a deterministic function of the RNG output, whether or
    /// not puzzles are generated in parallel.
    #[test]
    fn encryption_is_deterministic_given_the_rng() {
        let c = circuit();
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let a = we.encrypt(&c, true, &mut rng()).unwrap();
        let b = we.encrypt(&c, true, &mut rng()).unwrap();
        assert_eq!(a, b);
        // The generic path with the same oracle produces the same ciphertext.
        let mut rng = rng();
        let instance = CircuitSat.reduce(&c).unwrap();
        let coins = Coins::sample(&instance, small_params(), &mut rng).unwrap();
        let mut oracle = Sha256Oracle::new(&coins.salt, &CircuitSat.digest(&c));
        assert_eq!(
            encrypt_with_coins(&mut oracle, small_params(), &instance, true, &coins),
            a
        );
    }

    /// Keys are uniform in `[D]`: with `d = 3`, each of the 8 values appears
    /// about equally often, at every position (no bias from the packing).
    #[test]
    fn keys_are_uniform_and_in_range() {
        let params = Params::with_log2_keys(3).unwrap();
        let mut rng = rng();
        let mut counts = [[0u32; 8]; 11];
        for _ in 0..4000 {
            let keys = sample_keys(11, params, &mut rng).unwrap();
            for (position, &key) in keys.iter().enumerate() {
                counts[position][usize::try_from(key).unwrap()] += 1;
            }
        }
        // Expected 500 per cell; 5σ ≈ 5 · √(500 · 7/8) ≈ 105.
        for row in counts {
            assert!(row.iter().all(|&n| n.abs_diff(500) < 105), "{row:?}");
        }
        let wide = Params::with_log2_keys(48).unwrap();
        assert!(
            sample_keys(100, wide, &mut rng)
                .unwrap()
                .iter()
                .all(|&k| k < wide.keys())
        );
    }

    /// The ciphertext is bound to its statement, as the paper's ciphertext
    /// contains `C`. Under another statement of the same size, decryption
    /// fails instead of returning an unrelated bit.
    #[test]
    fn ciphertexts_are_bound_to_their_statement() {
        // (x0 ∧ x1) ⊕ x2 and (x0 ∨ x1) ⊕ x2 have the same shape.
        let mut b = CircuitBuilder::new(3);
        let (x0, x1, x2) = (b.input(0), b.input(1), b.input(2));
        let t = b.or(x0, x1);
        let out = b.xor(t, x2);
        let other = b.build(out).unwrap();
        let c = circuit();
        assert_eq!(CircuitSat.columns(&c), CircuitSat.columns(&other));
        assert_ne!(CircuitSat.digest(&c), CircuitSat.digest(&other));

        let we = WitnessEncryption::new(CircuitSat, small_params());
        let mut rng = rng();
        for _ in 0..20 {
            let ct = we.encrypt(&c, true, &mut rng).unwrap();
            // [1, 1, 0] satisfies both circuits.
            assert_eq!(we.decrypt(&c, &ct, &[true, true, false]), Ok(true));
            assert_eq!(
                we.decrypt(&other, &ct, &[true, true, false]),
                Err(Error::UnsolvablePuzzle)
            );
        }
    }

    /// A reduction whose `Support` repeats an index is rejected: the repeated
    /// share would cancel itself.
    #[test]
    fn supports_must_be_sets() {
        #[derive(Debug)]
        struct Repeating;
        impl Reduction for Repeating {
            type Statement = Circuit;
            type Witness = [bool];
            type Matrix = crate::gf2::SparseMatrix;
            fn reduce<'x>(
                &self,
                c: &'x Circuit,
            ) -> Result<alloc::borrow::Cow<'x, SyndromeInstance<Self::Matrix>>, Error> {
                CircuitSat.reduce(c)
            }
            fn columns(&self, c: &Circuit) -> usize {
                CircuitSat.columns(c)
            }
            fn digest(&self, c: &Circuit) -> StatementDigest {
                CircuitSat.digest(c)
            }
            fn support(&self, c: &Circuit, w: &[bool]) -> Option<Vec<usize>> {
                let mut s = CircuitSat.support(c, w)?;
                s.push(*s.last()?);
                Some(s)
            }
            fn completeness_bound(&self, c: &Circuit) -> usize {
                CircuitSat.completeness_bound(c) + 1
            }
            fn soundness_bound(&self, c: &Circuit) -> usize {
                CircuitSat.soundness_bound(c)
            }
        }
        let c = circuit();
        let we = WitnessEncryption::new(Repeating, small_params());
        let ct = we.encrypt(&c, true, &mut rng()).unwrap();
        assert_eq!(
            we.decrypt(&c, &ct, &[true, true, false]),
            Err(Error::MalformedCiphertext)
        );
    }

    /// The format version and the oracle's domain string move together.
    #[test]
    fn version_matches_oracle_domain() {
        let tag = alloc::format!("/v{VERSION}/");
        assert!(
            crate::oracle::DOMAIN
                .windows(tag.len())
                .any(|w| w == tag.as_bytes())
        );
        assert!(
            crate::oracle::STATEMENT_DOMAIN
                .windows(tag.len())
                .any(|w| w == tag.as_bytes())
        );
    }

    /// RNG failures surface as errors.
    #[test]
    fn rng_failures_are_errors() {
        // A generator that always fails.
        #[derive(Debug)]
        struct Failing;
        #[derive(Debug)]
        struct Failure;
        impl core::fmt::Display for Failure {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.write_str("entropy source unavailable")
            }
        }
        impl core::error::Error for Failure {}
        impl rand_core::TryRng for Failing {
            type Error = Failure;
            fn try_next_u32(&mut self) -> Result<u32, Failure> {
                Err(Failure)
            }
            fn try_next_u64(&mut self) -> Result<u64, Failure> {
                Err(Failure)
            }
            fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), Failure> {
                Err(Failure)
            }
        }
        impl rand_core::TryCryptoRng for Failing {}
        let we = WitnessEncryption::new(CircuitSat, small_params());
        assert_eq!(we.encrypt(&circuit(), true, &mut Failing), Err(Error::Rng));
    }

    #[test]
    fn rejects_mismatched_ciphertexts() {
        let c = circuit();
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let ct = we.encrypt(&c, true, &mut rng()).unwrap();

        let other = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(7).unwrap());
        assert_eq!(
            other.decrypt(&c, &ct, &[true, true, false]),
            Err(Error::MalformedCiphertext)
        );

        let b = CircuitBuilder::new(1);
        let out = b.input(0);
        let smaller = b.build(out).unwrap();
        assert_eq!(
            we.decrypt(&smaller, &ct, &[true]),
            Err(Error::MalformedCiphertext)
        );
    }

    #[test]
    fn tampered_tags_are_detected() {
        let c = circuit();
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let mut ct = we.encrypt(&c, false, &mut rng()).unwrap();
        for tag in &mut ct.tags {
            *tag ^= 0xff;
        }
        assert_eq!(
            we.decrypt(&c, &ct, &[true, true, false]),
            Err(Error::UnsolvablePuzzle)
        );
    }

    #[test]
    fn serialization_round_trips() {
        let c = circuit();
        let mut rng = rng();
        for params in [small_params(), Params::new(3, 2, 5).unwrap()] {
            let we = WitnessEncryption::new(CircuitSat, params);
            let ct = we.encrypt(&c, true, &mut rng).unwrap();
            let bytes = ct.to_bytes();
            assert_eq!(bytes.len(), ct.encoded_len());
            let parsed = Ciphertext::from_bytes(&bytes).unwrap();
            assert_eq!(parsed, ct);
            assert_eq!(we.decrypt(&c, &parsed, &[false, false, true]), Ok(true));
        }
    }

    #[test]
    fn deserialization_rejects_malformed_input() {
        let c = circuit();
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let bytes = we.encrypt(&c, true, &mut rng()).unwrap().to_bytes();
        let reject =
            |b: &[u8]| assert_eq!(Ciphertext::from_bytes(b), Err(Error::MalformedCiphertext));

        reject(&bytes[..bytes.len() - 1]);
        reject(&[bytes.as_slice(), &[0]].concat());
        reject(&bytes[..10]);
        let mut bad = bytes.clone();
        bad[0] ^= 1;
        reject(&bad);
        let mut bad = bytes.clone();
        bad[4] = 1; // The previous format version.
        reject(&bad);
        let mut bad = bytes.clone();
        bad[5] = 0;
        reject(&bad);
        // A puzzle count that does not match the length.
        let mut bad = bytes.clone();
        bad[HEADER_LEN - 8] = 0xff;
        reject(&bad);
        // Random bytes never panic.
        let mut rng = rng();
        for len in 0..200 {
            let mut junk = vec![0u8; len];
            rng.fill_bytes(&mut junk);
            let _ = Ciphertext::from_bytes(&junk);
        }
    }

    #[test]
    fn nonzero_padding_bits_are_rejected() {
        // One input wire as output: M = 2 puzzles, so the mask byte has six
        // padding bits.
        let b = CircuitBuilder::new(1);
        let out = b.input(0);
        let c = b.build(out).unwrap();
        let we = WitnessEncryption::new(CircuitSat, small_params());
        let mut bytes = we.encrypt(&c, true, &mut rng()).unwrap().to_bytes();
        assert!(Ciphertext::from_bytes(&bytes).is_ok());
        *bytes.last_mut().unwrap() |= 0x80;
        assert_eq!(
            Ciphertext::from_bytes(&bytes),
            Err(Error::MalformedCiphertext)
        );
    }
}
