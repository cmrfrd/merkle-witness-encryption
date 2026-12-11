//! The random oracle.
//!
//! The scheme is proven secure in the random oracle model, and the oracle is
//! its only cryptographic primitive. The security bound counts oracle queries,
//! so every hash evaluation in the crate goes through [`RandomOracle`].
//!
//! # Queries
//!
//! Definition 3.9 queries the oracle at two kinds of points, which are
//! [`Query::Tag`] for `H(0, i, z, j)` and [`Query::Mask`] for `H(1, i, z, 0)`.
//! Indices, keys and hash numbers are 0-based here.
//!
//! # Instantiation
//!
//! [`Sha256Oracle`] instantiates the oracle with SHA-256, salted per
//! ciphertext and bound to the statement:
//!
//! ```text
//! H_{σ,x}(q) = SHA-256( DOMAIN ‖ σ ‖ δ(x) ‖ kind ‖ le64(i) ‖ le64(z) ‖ le32(j) )
//! ```
//!
//! * `DOMAIN` is the 32-byte string `merk-puzzle-encryption/v2/oracle`.
//! * `σ` is a uniformly random 32-byte salt chosen at encryption time.
//! * `δ(x)` is the 32-byte [`StatementDigest`] of the statement.
//! * `kind` is `0` for tags and `1` for masks, with `j = 0` for masks.
//!
//! `DOMAIN` and [`STATEMENT_DOMAIN`] keep the crate's original name,
//! `merk-puzzle-encryption`. They are protocol constants: changing them would
//! change every oracle answer, ciphertext and known-answer test.
//!
//! The encoding has a fixed width of 117 bytes, so it is injective. `DOMAIN ‖ σ`
//! fills exactly one SHA-256 block. Its compression is computed once per
//! ciphertext, and each query then costs one compression.
//!
//! The paper's ciphertext contains the statement `C`, and `Dec` uses that `C`.
//! Here the statement is passed to decryption separately, and `δ(x)` restores
//! the binding. Under a different statement, the puzzles open under no key, so
//! decryption fails instead of returning an unrelated bit.
//!
//! The salt is not in the paper. There a fresh oracle is sampled per security
//! experiment. A deployed hash function is shared by every ciphertext.
//! Without a salt, one table of `H(0, i, z, 0)` over all `(i, z)`, computed
//! once, would solve the puzzles of every ciphertext. With a fresh 256-bit
//! salt, `H_{σ,x}` is an independent random oracle for each ciphertext unless two
//! salts collide, so the single-ciphertext analysis applies to each of them.

use sha2::block_api::compress256;

use crate::params::Params;

/// Domain-separation prefix: the first 32 bytes of every oracle input.
pub const DOMAIN: [u8; 32] = *b"merk-puzzle-encryption/v2/oracle";

/// Domain-separation prefix of statement digests.
pub const STATEMENT_DOMAIN: &[u8] = b"merk-puzzle-encryption/v2/statement";

/// A collision-resistant digest `δ(x)` of a statement, which binds a
/// ciphertext's oracle to the statement it was created for.
pub type StatementDigest = [u8; 32];

/// Length of a ciphertext salt in bytes.
pub const SALT_LEN: usize = 32;

/// A per-ciphertext salt `σ`.
pub type Salt = [u8; SALT_LEN];

/// An oracle answer: 256 bits.
pub type Output = [u8; 32];

/// A point at which the scheme queries the random oracle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Query {
    /// `H(0, i, z, j)`: check hash `j` of puzzle `index` under key `key`.
    Tag {
        /// Puzzle index `i`.
        index: u64,
        /// Key `z`.
        key: u64,
        /// Check-hash number `j`, in `0..h`.
        j: u32,
    },
    /// `H(1, i, z, 0)`: the mask of puzzle `index` under key `key`.
    Mask {
        /// Puzzle index `i`.
        index: u64,
        /// Key `z`.
        key: u64,
    },
}

impl Query {
    /// The puzzle index `i` of the query.
    #[must_use]
    pub const fn index(&self) -> u64 {
        match *self {
            Self::Tag { index, .. } | Self::Mask { index, .. } => index,
        }
    }

    /// The key `z` of the query.
    #[must_use]
    pub const fn key(&self) -> u64 {
        match *self {
            Self::Tag { key, .. } | Self::Mask { key, .. } => key,
        }
    }

    /// The fixed-width encoding `kind ‖ le64(i) ‖ le64(z) ‖ le32(j)`.
    #[must_use]
    pub fn encode(&self) -> [u8; 21] {
        let (kind, index, key, j) = match *self {
            Self::Tag { index, key, j } => (0u8, index, key, j),
            Self::Mask { index, key } => (1u8, index, key, 0),
        };
        let mut out = [0u8; 21];
        out[0] = kind;
        out[1..9].copy_from_slice(&index.to_le_bytes());
        out[9..17].copy_from_slice(&key.to_le_bytes());
        out[17..21].copy_from_slice(&j.to_le_bytes());
        out
    }
}

/// The low bit of an oracle answer, read as a big-endian integer.
///
/// The mask is `c = H(1, i, z, 0) ⊕ pad(y)`, where `pad` puts `y` in the low
/// bit, so only this bit of the answer carries the share.
///
/// Answers are 256 bits. Check hashes use their first `λ` bits, and the mask
/// uses their last bit. Tag and mask points are disjoint oracle inputs, so the
/// two conventions never read the same answer.
#[inline]
#[must_use]
pub fn low_bit(output: &Output) -> bool {
    output[31] & 1 == 1
}

/// A random oracle `H`.
///
/// Implementations must be functions: repeating a query returns the same
/// answer. The real instantiation is [`Sha256Oracle`]. The extractor of
/// Section 4.5 uses the lazily sampled [`crate::extract::LazyOracle`], and
/// [`Counting`] instruments any oracle.
pub trait RandomOracle {
    /// Answers `query`.
    fn query(&mut self, query: Query) -> Output;

    /// The search step of `Puz.Solve` (Definition 3.9): the least key
    /// `z ∈ [D]` such that the first `λ/8` bytes of `H(0, index, z, j)` equal
    /// `tags[j·λ/8 ..][..λ/8]` for every `j < h`, or `None`.
    ///
    /// The provided implementation scans keys in increasing order and makes
    /// at most `hD` queries. Hash `j > 0` is queried only when hashes `0..j`
    /// match. An implementation may override it with a faster search, but it
    /// must return the same key.
    ///
    /// # Panics
    ///
    /// Panics if `tags.len() != params.puzzle_tag_len()`.
    fn find_key(&mut self, params: Params, index: u64, tags: &[u8]) -> Option<u64> {
        assert_eq!(
            tags.len(),
            params.puzzle_tag_len(),
            "tag buffer has the wrong length"
        );
        let tag_bytes = usize::from(params.tag_bytes());
        (0..params.keys()).find(|&key| {
            (0u32..)
                .zip(tags.chunks_exact(tag_bytes))
                .all(|(j, tag)| self.query(Query::Tag { index, key, j })[..tag_bytes] == *tag)
        })
    }

    /// `Puz.Gen` with the key given (Definition 3.9): writes the `h` check
    /// hashes `H(0, index, key, j)`, truncated to `λ/8` bytes, into `tags`,
    /// and returns the masked bit `bit ⊕ lsb(H(1, index, key, 0))`.
    ///
    /// The provided implementation makes `h + 1` queries. An implementation
    /// may override it with a faster computation of the same values.
    ///
    /// # Panics
    ///
    /// Panics if `tags.len() != params.puzzle_tag_len()`.
    fn generate(
        &mut self,
        params: Params,
        index: u64,
        key: u64,
        bit: bool,
        tags: &mut [u8],
    ) -> bool {
        assert_eq!(
            tags.len(),
            params.puzzle_tag_len(),
            "tag buffer has the wrong length"
        );
        let tag_bytes = usize::from(params.tag_bytes());
        for (j, tag) in (0u32..).zip(tags.chunks_exact_mut(tag_bytes)) {
            tag.copy_from_slice(&self.query(Query::Tag { index, key, j })[..tag_bytes]);
        }
        bit ^ low_bit(&self.query(Query::Mask { index, key }))
    }
}

impl<O: RandomOracle + ?Sized> RandomOracle for &mut O {
    #[inline]
    fn query(&mut self, query: Query) -> Output {
        (**self).query(query)
    }

    #[inline]
    fn find_key(&mut self, params: Params, index: u64, tags: &[u8]) -> Option<u64> {
        (**self).find_key(params, index, tags)
    }

    #[inline]
    fn generate(
        &mut self,
        params: Params,
        index: u64,
        key: u64,
        bit: bool,
        tags: &mut [u8],
    ) -> bool {
        (**self).generate(params, index, key, bit, tags)
    }
}

/// SHA-256 initial hash value (FIPS 180-4, Section 5.3.3).
const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// Message length in bits: 64 bytes of prefix, 32 of statement digest and 21
/// of query.
const MESSAGE_BITS: u64 = 117 * 8;

/// Offset of the encoded query inside the final block, after `δ(x)`.
const QUERY_OFFSET: usize = 32;

/// The random oracle `H_{σ,x}`, instantiated with salted SHA-256 and bound to
/// a statement.
///
/// Construction costs one SHA-256 compression, and each
/// [`query`](RandomOracle::query) one more.
#[derive(Clone, Copy, Debug)]
pub struct Sha256Oracle {
    /// Chaining value after compressing `DOMAIN ‖ σ`.
    midstate: [u32; 8],
    /// The final block with `δ(x)` and the padding filled in, and the query
    /// bytes zero.
    template: [u8; 64],
}

impl Sha256Oracle {
    /// Builds the oracle `H_{σ,x}` for the salt `σ` and the statement digest
    /// `δ(x)`.
    #[must_use]
    pub fn new(salt: &Salt, statement: &StatementDigest) -> Self {
        let mut block = [0u8; 64];
        block[..32].copy_from_slice(&DOMAIN);
        block[32..].copy_from_slice(salt);
        let mut midstate = SHA256_IV;
        compress256(&mut midstate, &[block]);

        let mut template = [0u8; 64];
        template[..QUERY_OFFSET].copy_from_slice(statement);
        template[QUERY_OFFSET + 21] = 0x80;
        template[56..].copy_from_slice(&MESSAGE_BITS.to_be_bytes());
        Self { midstate, template }
    }

    /// The padded final block holding `δ(x)` and the encoded query.
    #[inline]
    fn final_block(&self, query: &Query) -> [u8; 64] {
        let mut block = self.template;
        block[QUERY_OFFSET..QUERY_OFFSET + 21].copy_from_slice(&query.encode());
        block
    }

    /// `H_{σ,x}(query)`. The oracle has no mutable state, so this takes `&self`.
    #[inline]
    #[must_use]
    pub fn hash(&self, query: Query) -> Output {
        let mut state = self.midstate;
        compress256(&mut state, &[self.final_block(&query)]);
        digest_bytes(&state)
    }

    /// The least key in `keys` whose check hashes all match `tags`.
    ///
    /// It rewrites only the key bytes of a pre-padded block, and it rejects a
    /// key by comparing the first state word against the tag's first four
    /// bytes before serializing anything.
    fn scan(
        &self,
        params: Params,
        index: u64,
        tags: &[u8],
        keys: core::ops::Range<u64>,
    ) -> Option<u64> {
        let tag_bytes = usize::from(params.tag_bytes());
        let first_tag = &tags[..tag_bytes];
        // The first tag's leading bytes as a big-endian word, and a mask
        // selecting the bytes that exist when `λ/8 < 4`.
        let mut prefix = [0u8; 4];
        let prefix_len = tag_bytes.min(4);
        prefix[..prefix_len].copy_from_slice(&first_tag[..prefix_len]);
        let expected = u32::from_be_bytes(prefix);
        let mask = u32::MAX << (8 * (4 - prefix_len));

        let mut block = self.final_block(&Query::Tag {
            index,
            key: 0,
            j: 0,
        });
        for key in keys {
            block[KEY_BYTES].copy_from_slice(&key.to_le_bytes());
            let mut state = self.midstate;
            compress256(&mut state, core::slice::from_ref(&block));
            if (state[0] ^ expected) & mask != 0 || digest_bytes(&state)[..tag_bytes] != *first_tag
            {
                continue;
            }
            let rest_match = (1u32..)
                .zip(tags.chunks_exact(tag_bytes).skip(1))
                .all(|(j, tag)| self.hash(Query::Tag { index, key, j })[..tag_bytes] == *tag);
            if rest_match {
                return Some(key);
            }
        }
        None
    }
}

/// Byte offset of `kind` inside the final block.
const KIND_BYTE: usize = QUERY_OFFSET;

/// Byte range of the key `z` inside the final block (after `kind ‖ le64(i)`).
const KEY_BYTES: core::ops::Range<usize> = QUERY_OFFSET + 9..QUERY_OFFSET + 17;

/// Byte range of the hash number `j` inside the final block.
const J_BYTES: core::ops::Range<usize> = QUERY_OFFSET + 17..QUERY_OFFSET + 21;

/// Keys per parallel work item: about 80 µs of hashing.
#[cfg(feature = "parallel")]
const PARALLEL_CHUNK: u64 = 1 << 12;

/// Serializes a SHA-256 chaining value as the digest (big-endian words).
#[inline]
fn digest_bytes(state: &[u32; 8]) -> Output {
    let mut out = [0u8; 32];
    for (chunk, word) in out.chunks_exact_mut(4).zip(state) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
    out
}

impl RandomOracle for Sha256Oracle {
    #[inline]
    fn query(&mut self, query: Query) -> Output {
        self.hash(query)
    }

    /// The search step of `Puz.Solve`, specialized for SHA-256. It returns the
    /// same key as the provided method.
    ///
    /// With the `parallel` feature, the key space is split into chunks
    /// searched on the rayon thread pool. The leftmost chunk containing a
    /// match wins, so the result is still the least matching key.
    fn find_key(&mut self, params: Params, index: u64, tags: &[u8]) -> Option<u64> {
        assert_eq!(
            tags.len(),
            params.puzzle_tag_len(),
            "tag buffer has the wrong length"
        );
        #[cfg(feature = "parallel")]
        if params.keys() > PARALLEL_CHUNK {
            use rayon::prelude::*;
            let this = *self;
            let keys = params.keys();
            return (0..keys.div_ceil(PARALLEL_CHUNK))
                .into_par_iter()
                .find_map_first(|chunk| {
                    let start = chunk * PARALLEL_CHUNK;
                    this.scan(params, index, tags, start..keys.min(start + PARALLEL_CHUNK))
                });
        }
        self.scan(params, index, tags, 0..params.keys())
    }

    /// `Puz.Gen` specialized for SHA-256. It makes the same `h + 1` queries
    /// as the provided method from one padded block, and it reads the tags
    /// and the mask bit directly off the chaining value.
    ///
    /// The secret key passes through stack blocks that are not zeroized.
    /// Erasure is best effort here: the keys themselves live in zeroizing
    /// buffers in the encryption coins.
    fn generate(
        &mut self,
        params: Params,
        index: u64,
        key: u64,
        bit: bool,
        tags: &mut [u8],
    ) -> bool {
        assert_eq!(
            tags.len(),
            params.puzzle_tag_len(),
            "tag buffer has the wrong length"
        );
        let tag_bytes = usize::from(params.tag_bytes());
        let mut block = self.final_block(&Query::Tag { index, key, j: 0 });
        for (j, tag) in (0u32..).zip(tags.chunks_exact_mut(tag_bytes)) {
            block[J_BYTES].copy_from_slice(&j.to_le_bytes());
            let mut state = self.midstate;
            compress256(&mut state, core::slice::from_ref(&block));
            tag.copy_from_slice(&digest_bytes(&state)[..tag_bytes]);
        }
        // The mask query `H(1, i, z, 0)`; its low bit is the low bit of the
        // last state word.
        block[KIND_BYTE] = 1;
        block[J_BYTES].fill(0);
        let mut state = self.midstate;
        compress256(&mut state, core::slice::from_ref(&block));
        bit ^ (state[7] & 1 == 1)
    }
}

/// Computes a [`StatementDigest`]:
/// `SHA-256(STATEMENT_DOMAIN ‖ len ‖ label ‖ encoding)`.
///
/// A reduction defines its statements' encoding with the length-prefixed
/// methods below, so that distinct statements have distinct encodings. The
/// label separates the statement types of different reductions.
#[derive(Clone, Debug)]
pub struct StatementHasher {
    inner: sha2::Sha256,
}

impl StatementHasher {
    /// Starts a digest for statements of the reduction named `label`.
    #[must_use]
    pub fn new(label: &[u8]) -> Self {
        let mut hasher = Self {
            inner: <sha2::Sha256 as sha2::Digest>::new(),
        };
        sha2::Digest::update(&mut hasher.inner, STATEMENT_DOMAIN);
        hasher.bytes(label);
        hasher
    }

    /// Absorbs one integer.
    pub fn u64(&mut self, x: u64) -> &mut Self {
        sha2::Digest::update(&mut self.inner, x.to_le_bytes());
        self
    }

    /// Absorbs a byte string, prefixed with its length.
    pub fn bytes(&mut self, bytes: &[u8]) -> &mut Self {
        self.u64(bytes.len() as u64);
        sha2::Digest::update(&mut self.inner, bytes);
        self
    }

    /// Absorbs a word string, little-endian, prefixed with its length in
    /// words.
    pub fn words(&mut self, words: &[u64]) -> &mut Self {
        self.u64(words.len() as u64);
        let mut buffer = [0u8; 512];
        for chunk in words.chunks(buffer.len() / 8) {
            for (bytes, word) in buffer.chunks_exact_mut(8).zip(chunk) {
                bytes.copy_from_slice(&word.to_le_bytes());
            }
            sha2::Digest::update(&mut self.inner, &buffer[..8 * chunk.len()]);
        }
        self
    }

    /// The digest.
    #[must_use]
    pub fn finish(self) -> StatementDigest {
        sha2::Digest::finalize(self.inner).into()
    }
}

/// Wraps an oracle and counts the queries made through it.
///
/// Lemma 3.10 and Section 4.2 state exact query counts. This wrapper lets
/// tests and benchmarks check them. It does not forward
/// [`RandomOracle::find_key`] or [`RandomOracle::generate`], so they are
/// counted query by query.
#[derive(Clone, Debug, Default)]
pub struct Counting<O> {
    /// The wrapped oracle.
    pub inner: O,
    /// Number of queries answered so far.
    pub queries: u64,
}

impl<O> Counting<O> {
    /// Wraps `inner` with a zero count.
    #[must_use]
    pub const fn new(inner: O) -> Self {
        Self { inner, queries: 0 }
    }
}

impl<O: RandomOracle> RandomOracle for Counting<O> {
    fn query(&mut self, query: Query) -> Output {
        self.queries += 1;
        self.inner.query(query)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    use sha2::{Digest, Sha256};

    fn reference(salt: &Salt, statement: &StatementDigest, query: &Query) -> Output {
        let mut input = Vec::from(DOMAIN);
        input.extend_from_slice(salt);
        input.extend_from_slice(statement);
        input.extend_from_slice(&query.encode());
        assert_eq!(input.len(), 117);
        Sha256::digest(&input).into()
    }

    /// The midstate path agrees with hashing the full input.
    #[test]
    fn matches_reference_sha256() {
        let queries = [
            Query::Tag {
                index: 0,
                key: 0,
                j: 0,
            },
            Query::Tag {
                index: 3,
                key: 5,
                j: 7,
            },
            Query::Mask {
                index: u64::MAX,
                key: 12_345,
            },
        ];
        for salt in [[0u8; 32], [7; 32], [0xff; 32]] {
            for statement in [[0u8; 32], [0x5a; 32]] {
                let mut oracle = Sha256Oracle::new(&salt, &statement);
                for q in &queries {
                    assert_eq!(oracle.query(*q), reference(&salt, &statement, q));
                }
            }
        }
    }

    /// Known-answer tests pinning the encoding, so that ciphertexts stay
    /// decryptable across versions. The digests were computed independently
    /// with Python's `hashlib.sha256` over the 117-byte inputs
    /// `DOMAIN ‖ [0x42; 32] ‖ [0x24; 32] ‖ query`.
    #[test]
    fn known_answers() {
        let mut oracle = Sha256Oracle::new(&[0x42; 32], &[0x24; 32]);
        let tag = oracle.query(Query::Tag {
            index: 3,
            key: 5,
            j: 1,
        });
        let mask = oracle.query(Query::Mask { index: 3, key: 5 });
        assert_eq!(hex(&tag), KAT_TAG);
        assert_eq!(hex(&mask), KAT_MASK);
    }

    const KAT_TAG: &str = "d95d4d46b41c19717b08947cc0b2ed6a49226294033b5e8ac13486ac1090df1b";
    const KAT_MASK: &str = "d5f13a34225f22d1ea03fe18a080148fe5ec5a91314bdca6de4f8c35c131618d";

    /// `StatementHasher` known answer, computed independently in Python:
    /// `SHA-256(STATEMENT_DOMAIN ‖ le64(4) ‖ "test" ‖ le64(7) ‖ le64(2) ‖ "ab"
    /// ‖ le64(2) ‖ le64(1) ‖ le64(2^64 − 1))`.
    #[test]
    fn statement_hasher_known_answer() {
        let mut hasher = StatementHasher::new(b"test");
        hasher.u64(7).bytes(b"ab").words(&[1, u64::MAX]);
        assert_eq!(
            hex(&hasher.finish()),
            "be12237f70e50cc2fd5fce1cd8841c12dde9b6705340a67df15b81f976a95d2b"
        );
    }

    /// Word strings are absorbed identically however long they are (the
    /// internal buffering is invisible).
    #[test]
    fn statement_hasher_buffers_transparently() {
        let words: Vec<u64> = (0..1000).map(|i| i * 0x9e37_79b9).collect();
        let mut buffered = StatementHasher::new(b"w");
        buffered.words(&words);
        let mut bytes = Vec::new();
        for w in &words {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        let mut manual = Sha256::new();
        manual.update(STATEMENT_DOMAIN);
        manual.update(1u64.to_le_bytes());
        manual.update(b"w");
        manual.update(1000u64.to_le_bytes());
        manual.update(&bytes);
        assert_eq!(buffered.finish(), <[u8; 32]>::from(manual.finalize()));
    }

    fn hex(bytes: &[u8]) -> alloc::string::String {
        use core::fmt::Write;
        bytes.iter().fold(alloc::string::String::new(), |mut s, b| {
            write!(s, "{b:02x}").unwrap();
            s
        })
    }

    #[test]
    fn encodings_are_distinct() {
        let a = Query::Tag {
            index: 1,
            key: 0,
            j: 0,
        }
        .encode();
        let b = Query::Mask { index: 1, key: 0 }.encode();
        let c = Query::Tag {
            index: 0,
            key: 1,
            j: 0,
        }
        .encode();
        assert_ne!(a, b);
        assert_ne!(a, c);
    }

    #[test]
    fn counting_counts() {
        let mut oracle = Counting::new(Sha256Oracle::new(&[1; 32], &[2; 32]));
        oracle.query(Query::Mask { index: 0, key: 0 });
        oracle.query(Query::Mask { index: 0, key: 0 });
        assert_eq!(oracle.queries, 2);
    }
}
