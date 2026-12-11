//! Linear algebra over GF(2): vectors, dense and sparse matrices, and
//! incremental Gaussian elimination.
//!
//! [`BitVec`] is a packed bit vector. The [`Matrix`] trait is what the scheme
//! needs from the syndrome decoding matrix `A`: shares are the inner products
//! `⟨a_i, u⟩` with its columns, that is `Aᵀu` (Definition 3.12), and
//! solutions are sums of columns (Definition 3.14). [`BitMatrix`] is a dense,
//! column-major implementation suited to random instances. [`SparseMatrix`]
//! is a compressed-sparse-column implementation suited to structured instances
//! such as the circuit gadget, whose size it keeps linear in the circuit.
//!
//! [`XorBasis`] performs incremental Gaussian elimination. The extractor of
//! Section 4.5 uses it to find a subset of solved columns that sums to the
//! target.

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::ops::BitXorAssign;

const WORD_BITS: usize = u64::BITS as usize;

/// Matrix size, in words or nonzero entries, from which `Aᵀu` is computed on
/// all cores (with the `parallel` feature).
#[cfg(feature = "parallel")]
const PARALLEL_WORDS: usize = 1 << 16;

#[inline]
const fn words_for(bits: usize) -> usize {
    bits.div_ceil(WORD_BITS)
}

/// Parity of the inner product of two equally long word slices.
#[inline]
pub(crate) fn dot_words(a: &[u64], b: &[u64]) -> bool {
    debug_assert_eq!(a.len(), b.len());
    let acc = a.iter().zip(b).fold(0u64, |acc, (x, y)| acc ^ (x & y));
    acc.count_ones() & 1 == 1
}

/// A fixed-length vector over GF(2), packed 64 bits per word.
///
/// Bits past [`len`](Self::len) in the last word are always zero, so equality
/// and hashing compare only the logical bits.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub struct BitVec {
    len: usize,
    words: Vec<u64>,
}

impl BitVec {
    /// Returns the all-zero vector of length `len`.
    #[must_use]
    pub fn zeros(len: usize) -> Self {
        Self {
            len,
            words: vec![0; words_for(len)],
        }
    }

    /// Returns the vector of length `len` whose support is `indices`.
    ///
    /// Repeated indices cancel, as in any sum over GF(2).
    ///
    /// # Panics
    ///
    /// Panics if an index is `>= len`.
    #[must_use]
    pub fn from_indices(len: usize, indices: impl IntoIterator<Item = usize>) -> Self {
        let mut v = Self::zeros(len);
        for i in indices {
            v.flip(i);
        }
        v
    }

    /// Builds a vector from booleans.
    #[must_use]
    pub fn from_bits(bits: impl IntoIterator<Item = bool>) -> Self {
        let mut words = Vec::new();
        let mut len = 0;
        for bit in bits {
            if len % WORD_BITS == 0 {
                words.push(0);
            }
            if bit {
                words[len / WORD_BITS] |= 1 << (len % WORD_BITS);
            }
            len += 1;
        }
        Self { len, words }
    }

    /// Builds a vector of length `len` from packed little-endian words.
    ///
    /// Returns `None` if `words` has the wrong number of words or has bits
    /// set past `len`.
    #[must_use]
    pub fn from_words(len: usize, words: Vec<u64>) -> Option<Self> {
        let v = Self { len, words };
        (v.words.len() == words_for(len) && v.tail_is_clear()).then_some(v)
    }

    /// Samples a uniformly random vector of length `len`.
    pub fn random<R: rand_core::Rng + ?Sized>(len: usize, rng: &mut R) -> Self {
        let mut words: Vec<u64> = (0..words_for(len)).map(|_| rng.next_u64()).collect();
        if let Some(last) = words.last_mut() {
            *last &= tail_mask(len);
        }
        Self { len, words }
    }

    /// Number of coordinates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the vector has no coordinates.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns coordinate `i`.
    ///
    /// # Panics
    ///
    /// Panics if `i >= len`.
    #[must_use]
    #[inline]
    pub fn get(&self, i: usize) -> bool {
        assert!(
            i < self.len,
            "bit index {i} out of range for length {}",
            self.len
        );
        (self.words[i / WORD_BITS] >> (i % WORD_BITS)) & 1 == 1
    }

    /// Sets coordinate `i` to `bit`.
    ///
    /// # Panics
    ///
    /// Panics if `i >= len`.
    #[inline]
    pub fn set(&mut self, i: usize, bit: bool) {
        assert!(
            i < self.len,
            "bit index {i} out of range for length {}",
            self.len
        );
        let mask = 1 << (i % WORD_BITS);
        let word = &mut self.words[i / WORD_BITS];
        if bit {
            *word |= mask;
        } else {
            *word &= !mask;
        }
    }

    /// Adds `bit` to coordinate `i` without branching on `bit`.
    ///
    /// # Panics
    ///
    /// Panics if `i >= len`.
    #[inline]
    pub fn xor_bit(&mut self, i: usize, bit: bool) {
        assert!(
            i < self.len,
            "bit index {i} out of range for length {}",
            self.len
        );
        self.words[i / WORD_BITS] ^= u64::from(bit) << (i % WORD_BITS);
    }

    /// Flips coordinate `i`.
    ///
    /// # Panics
    ///
    /// Panics if `i >= len`.
    #[inline]
    pub fn flip(&mut self, i: usize) {
        assert!(
            i < self.len,
            "bit index {i} out of range for length {}",
            self.len
        );
        self.words[i / WORD_BITS] ^= 1 << (i % WORD_BITS);
    }

    /// Hamming weight: the number of nonzero coordinates.
    #[must_use]
    pub fn weight(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Returns `true` if every coordinate is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Inner product `⟨self, other⟩` over GF(2).
    ///
    /// # Panics
    ///
    /// Panics if the lengths differ.
    #[must_use]
    pub fn dot(&self, other: &Self) -> bool {
        assert_eq!(self.len, other.len, "length mismatch in inner product");
        dot_words(&self.words, &other.words)
    }

    /// Index of the lowest nonzero coordinate, if any.
    #[must_use]
    pub fn first_one(&self) -> Option<usize> {
        self.words
            .iter()
            .position(|&w| w != 0)
            .map(|k| k * WORD_BITS + self.words[k].trailing_zeros() as usize)
    }

    /// Iterates over the indices of the nonzero coordinates, in increasing
    /// order.
    pub fn iter_ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.words.iter().enumerate().flat_map(|(k, &w)| {
            let mut w = w;
            core::iter::from_fn(move || {
                (w != 0).then(|| {
                    let bit = w.trailing_zeros() as usize;
                    w &= w - 1;
                    k * WORD_BITS + bit
                })
            })
        })
    }

    /// Iterates over the coordinates as booleans.
    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = bool> + '_ {
        (0..self.len).map(|i| self.get(i))
    }

    /// The packed words, least significant bit first.
    #[must_use]
    pub fn as_words(&self) -> &[u64] {
        &self.words
    }

    fn tail_is_clear(&self) -> bool {
        self.words
            .last()
            .is_none_or(|&w| w & !tail_mask(self.len) == 0)
    }
}

/// Mask of the valid bits in the last word of a `len`-bit vector.
#[inline]
const fn tail_mask(len: usize) -> u64 {
    match len % WORD_BITS {
        0 => u64::MAX,
        r => (1 << r) - 1,
    }
}

impl zeroize::Zeroize for BitVec {
    /// Overwrites the words with zeros and empties the vector.
    fn zeroize(&mut self) {
        self.words.zeroize();
        self.len = 0;
    }
}

impl BitXorAssign<&BitVec> for BitVec {
    /// Coordinate-wise addition over GF(2).
    ///
    /// # Panics
    ///
    /// Panics if the lengths differ.
    fn bitxor_assign(&mut self, rhs: &BitVec) {
        assert_eq!(self.len, rhs.len, "length mismatch in vector addition");
        for (a, b) in self.words.iter_mut().zip(&rhs.words) {
            *a ^= b;
        }
    }
}

impl fmt::Debug for BitVec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BitVec(")?;
        for bit in self.iter() {
            f.write_str(if bit { "1" } else { "0" })?;
        }
        f.write_str(")")
    }
}

/// A dense `rows × cols` matrix over GF(2), stored column by column.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct BitMatrix {
    rows: usize,
    cols: usize,
    /// Words per column.
    stride: usize,
    data: Vec<u64>,
}

impl BitMatrix {
    /// Returns the all-zero `rows × cols` matrix.
    #[must_use]
    pub fn zeros(rows: usize, cols: usize) -> Self {
        let stride = words_for(rows);
        Self {
            rows,
            cols,
            stride,
            data: vec![0; stride * cols],
        }
    }

    /// Builds a matrix from its columns.
    ///
    /// # Panics
    ///
    /// Panics if a column's length differs from `rows`.
    #[must_use]
    pub fn from_columns<'a>(rows: usize, columns: impl IntoIterator<Item = &'a BitVec>) -> Self {
        let stride = words_for(rows);
        let mut data = Vec::new();
        let mut cols = 0;
        for column in columns {
            assert_eq!(column.len(), rows, "column {cols} has the wrong length");
            data.extend_from_slice(column.as_words());
            cols += 1;
        }
        Self {
            rows,
            cols,
            stride,
            data,
        }
    }

    /// Samples a uniformly random `rows × cols` matrix.
    pub fn random<R: rand_core::Rng + ?Sized>(rows: usize, cols: usize, rng: &mut R) -> Self {
        let columns: Vec<BitVec> = (0..cols).map(|_| BitVec::random(rows, rng)).collect();
        Self::from_columns(rows, &columns)
    }

    /// Number of rows, `ℓ` in the paper.
    #[must_use]
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Number of columns, `M` in the paper.
    #[must_use]
    pub fn cols(&self) -> usize {
        self.cols
    }

    /// Returns entry `(r, c)`.
    ///
    /// # Panics
    ///
    /// Panics if `r` or `c` is out of range.
    #[must_use]
    pub fn get(&self, r: usize, c: usize) -> bool {
        assert!(r < self.rows, "row {r} out of range");
        (self.column_words(c)[r / WORD_BITS] >> (r % WORD_BITS)) & 1 == 1
    }

    /// Sets entry `(r, c)` to `bit`.
    ///
    /// # Panics
    ///
    /// Panics if `r` or `c` is out of range.
    pub fn set(&mut self, r: usize, c: usize, bit: bool) {
        assert!(r < self.rows, "row {r} out of range");
        assert!(c < self.cols, "column {c} out of range");
        let mask = 1 << (r % WORD_BITS);
        let word = &mut self.data[c * self.stride + r / WORD_BITS];
        if bit {
            *word |= mask;
        } else {
            *word &= !mask;
        }
    }

    /// Column `c` as a vector.
    ///
    /// # Panics
    ///
    /// Panics if `c` is out of range.
    #[must_use]
    pub fn column(&self, c: usize) -> BitVec {
        BitVec {
            len: self.rows,
            words: self.column_words(c).to_vec(),
        }
    }

    /// The packed entries, column by column. Each column occupies
    /// `⌈rows / 64⌉` words, least significant bit first, with zero padding.
    #[must_use]
    pub fn as_words(&self) -> &[u64] {
        &self.data
    }

    /// Column `c` as packed words.
    ///
    /// # Panics
    ///
    /// Panics if `c` is out of range.
    #[must_use]
    #[inline]
    pub fn column_words(&self, c: usize) -> &[u64] {
        assert!(c < self.cols, "column {c} out of range");
        &self.data[c * self.stride..(c + 1) * self.stride]
    }

    /// The product `A e`: the sum of the columns in the support of `e`.
    ///
    /// # Panics
    ///
    /// Panics if `e.len() != cols`.
    #[must_use]
    pub fn mul_vec(&self, e: &BitVec) -> BitVec {
        assert_eq!(
            e.len(),
            self.cols,
            "length mismatch in matrix-vector product"
        );
        self.sum_column_iter(e.iter_ones())
    }

    /// The sum of the given columns. Repeated indices cancel.
    ///
    /// # Panics
    ///
    /// Panics if an index is out of range.
    #[must_use]
    pub fn sum_columns(&self, columns: &[usize]) -> BitVec {
        self.sum_column_iter(columns.iter().copied())
    }

    fn sum_column_iter(&self, columns: impl IntoIterator<Item = usize>) -> BitVec {
        let mut acc = BitVec::zeros(self.rows);
        for c in columns {
            for (a, b) in acc.words.iter_mut().zip(self.column_words(c)) {
                *a ^= b;
            }
        }
        acc
    }

    /// The product `Aᵀ u`: coordinate `i` is `⟨a_i, u⟩`.
    ///
    /// # Panics
    ///
    /// Panics if `u.len() != rows`.
    #[must_use]
    pub fn transpose_mul_vec(&self, u: &BitVec) -> BitVec {
        assert_eq!(u.len(), self.rows, "length mismatch in transposed product");
        let mut out = BitVec::zeros(self.cols);
        if self.stride == 0 {
            return out;
        }
        // Output word `k` holds the shares of columns `64k .. 64k + 64`.
        let word = |k: usize| {
            self.data[k * WORD_BITS * self.stride..]
                .chunks_exact(self.stride)
                .take(WORD_BITS)
                .enumerate()
                .fold(0u64, |acc, (j, column)| {
                    acc | (u64::from(dot_words(column, &u.words)) << j)
                })
        };
        #[cfg(feature = "parallel")]
        if self.data.len() >= PARALLEL_WORDS {
            use rayon::prelude::*;
            out.words
                .par_iter_mut()
                .enumerate()
                .for_each(|(k, w)| *w = word(k));
            return out;
        }
        for (k, w) in out.words.iter_mut().enumerate() {
            *w = word(k);
        }
        out
    }
}

/// A matrix over GF(2), accessed by columns.
///
/// These are the operations Construction 4.2 and its extractor perform on the
/// syndrome decoding matrix `A`. Implementations may represent `A`
/// implicitly. Appendix A.1, for instance, describes the gap reduction's `A`
/// by an XOR circuit and computes `Aᵀu` in one reverse pass over it;
/// [`crate::gap::GapMatrix`] stores it by the coefficient patterns its
/// columns share.
pub trait Matrix {
    /// The number of rows, `ℓ` in the paper.
    fn rows(&self) -> usize;

    /// The number of columns, `M` in the paper.
    fn cols(&self) -> usize;

    /// Column `c`.
    ///
    /// # Panics
    ///
    /// Panics if `c >= cols()`.
    fn column(&self, c: usize) -> BitVec;

    /// The product `Aᵀ u`: coordinate `i` is `⟨a_i, u⟩`.
    ///
    /// # Panics
    ///
    /// Panics if `u.len() != rows()`.
    fn transpose_mul_vec(&self, u: &BitVec) -> BitVec;

    /// The sum of the given columns. Repeated indices cancel.
    ///
    /// # Panics
    ///
    /// Panics if an index is out of range.
    fn sum_columns(&self, columns: &[usize]) -> BitVec {
        let mut acc = BitVec::zeros(self.rows());
        for &c in columns {
            acc ^= &self.column(c);
        }
        acc
    }
}

impl Matrix for BitMatrix {
    fn rows(&self) -> usize {
        self.rows
    }

    fn cols(&self) -> usize {
        self.cols
    }

    fn column(&self, c: usize) -> BitVec {
        BitMatrix::column(self, c)
    }

    fn transpose_mul_vec(&self, u: &BitVec) -> BitVec {
        BitMatrix::transpose_mul_vec(self, u)
    }

    fn sum_columns(&self, columns: &[usize]) -> BitVec {
        BitMatrix::sum_columns(self, columns)
    }
}

/// A sparse `rows × cols` matrix over GF(2) in compressed sparse column
/// form: each column is the sorted list of its nonzero rows.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SparseMatrix {
    rows: usize,
    /// Column `c` occupies `entries[starts[c]..starts[c + 1]]`.
    starts: Vec<usize>,
    entries: Vec<u32>,
}

impl SparseMatrix {
    /// Builds a matrix from its columns, each given by the indices of its
    /// nonzero rows in any order. A row listed twice in one column is a
    /// single nonzero entry, as with [`BitMatrix::set`]. This differs from
    /// [`BitVec::from_indices`], where repeated indices cancel, because those
    /// are sums.
    ///
    /// # Panics
    ///
    /// Panics if a row index is `>= rows` or `rows` exceeds `u32::MAX`.
    #[must_use]
    pub fn from_columns<C>(rows: usize, columns: impl IntoIterator<Item = C>) -> Self
    where
        C: IntoIterator<Item = usize>,
    {
        let mut builder = SparseBuilder::new(rows);
        for column in columns {
            for r in column {
                assert!(r < rows, "row {r} out of range");
                builder.push(r);
            }
            builder.end_column();
        }
        builder.build()
    }

    /// The number of nonzero entries.
    #[must_use]
    pub fn nonzeros(&self) -> usize {
        self.entries.len()
    }

    /// The nonzero rows of column `c`, in increasing order.
    ///
    /// # Panics
    ///
    /// Panics if `c` is out of range.
    #[must_use]
    pub fn column_rows(&self, c: usize) -> &[u32] {
        &self.entries[self.starts[c]..self.starts[c + 1]]
    }

    /// Returns entry `(r, c)`.
    ///
    /// # Panics
    ///
    /// Panics if `r` or `c` is out of range.
    #[must_use]
    pub fn get(&self, r: usize, c: usize) -> bool {
        assert!(r < self.rows, "row {r} out of range");
        u32::try_from(r).is_ok_and(|r| self.column_rows(c).binary_search(&r).is_ok())
    }
}

/// Builds a [`SparseMatrix`] column by column without per-column
/// allocations.
#[derive(Debug)]
pub(crate) struct SparseBuilder {
    rows: usize,
    starts: Vec<usize>,
    entries: Vec<u32>,
}

impl SparseBuilder {
    pub(crate) fn new(rows: usize) -> Self {
        assert!(
            u32::try_from(rows).is_ok(),
            "too many rows for a sparse matrix"
        );
        Self {
            rows,
            starts: vec![0],
            entries: Vec::new(),
        }
    }

    pub(crate) fn with_capacity(rows: usize, cols: usize, nonzeros: usize) -> Self {
        let mut builder = Self::new(rows);
        builder.starts.reserve(cols);
        builder.entries.reserve(nonzeros);
        builder
    }

    /// Adds a nonzero entry in row `r` to the current column.
    #[inline]
    pub(crate) fn push(&mut self, r: usize) {
        debug_assert!(r < self.rows, "row {r} out of range");
        // `r < rows <= u32::MAX`, checked in `new` and on every public path.
        #[allow(clippy::cast_possible_truncation)]
        self.entries.push(r as u32);
    }

    /// Adds the entries `base + o` for the row offsets `o`, in order, to the
    /// current column: one bounds check and a vectorizable copy instead of
    /// a [`push`](Self::push) per entry.
    #[inline]
    pub(crate) fn extend_shifted(&mut self, base: usize, offsets: &[u32]) {
        debug_assert!(
            offsets
                .last()
                .is_none_or(|&o| base + (o as usize) < self.rows),
            "row out of range"
        );
        // `base + o < rows <= u32::MAX`, checked in `new`.
        #[allow(clippy::cast_possible_truncation)]
        let base = base as u32;
        self.entries.extend(offsets.iter().map(|&o| base + o));
    }

    /// Finishes a column whose rows were pushed in strictly increasing order.
    ///
    /// Only crate-internal builders call this, and they emit rows in order by
    /// construction. The order is checked in debug builds, so the exhaustive
    /// gadget and gap tests check it. A release-mode check would cost about
    /// as much as building the column.
    #[inline]
    pub(crate) fn end_sorted_column(&mut self) {
        debug_assert!(
            self.entries[*self.starts.last().expect("starts is never empty")..]
                .is_sorted_by(|a, b| a < b),
            "column rows must be strictly increasing"
        );
        self.starts.push(self.entries.len());
    }

    /// Finishes the current column: sorts its rows and drops duplicates.
    pub(crate) fn end_column(&mut self) {
        let start = *self.starts.last().expect("starts is never empty");
        let tail = &mut self.entries[start..];
        if !tail.is_sorted_by(|a, b| a < b) {
            tail.sort_unstable();
            let mut len = 0;
            for k in 0..tail.len() {
                if len == 0 || tail[k] != tail[len - 1] {
                    tail[len] = tail[k];
                    len += 1;
                }
            }
            self.entries.truncate(start + len);
        }
        self.starts.push(self.entries.len());
    }

    pub(crate) fn build(self) -> SparseMatrix {
        SparseMatrix {
            rows: self.rows,
            starts: self.starts,
            entries: self.entries,
        }
    }
}

impl Matrix for SparseMatrix {
    fn rows(&self) -> usize {
        self.rows
    }

    fn cols(&self) -> usize {
        self.starts.len() - 1
    }

    fn column(&self, c: usize) -> BitVec {
        BitVec::from_indices(self.rows, self.column_rows(c).iter().map(|&r| r as usize))
    }

    fn transpose_mul_vec(&self, u: &BitVec) -> BitVec {
        assert_eq!(u.len(), self.rows, "length mismatch in transposed product");
        let cols = self.cols();
        let mut out = BitVec::zeros(cols);
        let bit = |r: u32| u.words[r as usize / WORD_BITS] >> (r as usize % WORD_BITS);
        // The parity of `u` on a column's rows, with four independent
        // accumulators.
        let parity = |rows: &[u32]| {
            let (chunks, remainder) = rows.as_chunks::<4>();
            let mut p = [0u64; 4];
            for chunk in chunks {
                for (acc, &r) in p.iter_mut().zip(chunk) {
                    *acc ^= bit(r);
                }
            }
            let tail = remainder.iter().fold(0, |acc, &r| acc ^ bit(r));
            (p[0] ^ p[1] ^ p[2] ^ p[3] ^ tail) & 1
        };
        // Output word `k` holds the shares of columns `64k .. 64k + 64`.
        let word = |k: usize| {
            (k * WORD_BITS..cols.min((k + 1) * WORD_BITS)).fold(0u64, |acc, c| {
                acc | (parity(self.column_rows(c)) << (c % WORD_BITS))
            })
        };
        #[cfg(feature = "parallel")]
        if self.entries.len() >= PARALLEL_WORDS {
            use rayon::prelude::*;
            out.words
                .par_iter_mut()
                .enumerate()
                .for_each(|(k, w)| *w = word(k));
            return out;
        }
        for (k, w) in out.words.iter_mut().enumerate() {
            *w = word(k);
        }
        out
    }

    fn sum_columns(&self, columns: &[usize]) -> BitVec {
        let mut acc = BitVec::zeros(self.rows);
        for &c in columns {
            for &r in self.column_rows(c) {
                acc.flip(r as usize);
            }
        }
        acc
    }
}

impl fmt::Debug for BitMatrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "BitMatrix({} × {}) [", self.rows, self.cols)?;
        for r in 0..self.rows {
            f.write_str("  ")?;
            for c in 0..self.cols {
                f.write_str(if self.get(r, c) { "1" } else { "0" })?;
            }
            f.write_str("\n")?;
        }
        f.write_str("]")
    }
}

/// An incrementally built basis of a subspace of GF(2)^ℓ, with distinct
/// pivots (each pivot is absent from every later basis vector), that
/// remembers how each basis vector arose from the inserted vectors.
///
/// Inserting vectors `v_0, v_1, …` and then calling
/// [`representation`](Self::representation) on a target `s` returns a set `S`
/// of insertion indices with `Σ_{j∈S} v_j = s`, or `None` if `s` is not in the
/// span. This is the Gaussian elimination step of the extractor (Section 4.5).
#[derive(Clone, Debug)]
pub struct XorBasis {
    dim: usize,
    /// Basis vectors with distinct pivots, each paired with the packed set
    /// of insertion indices that sum to it.
    rows: Vec<(usize, BitVec, Vec<u64>)>,
    inserted: usize,
}

impl XorBasis {
    /// An empty basis of the zero subspace of GF(2)^`dim`.
    #[must_use]
    pub fn new(dim: usize) -> Self {
        Self {
            dim,
            rows: Vec::new(),
            inserted: 0,
        }
    }

    /// Dimension of the spanned subspace.
    #[must_use]
    pub fn rank(&self) -> usize {
        self.rows.len()
    }

    /// Inserts the next vector. Returns `true` if it increased the rank.
    ///
    /// # Panics
    ///
    /// Panics if `v.len()` differs from the ambient dimension.
    pub fn insert(&mut self, v: &BitVec) -> bool {
        assert_eq!(v.len(), self.dim, "length mismatch in basis insertion");
        let index = self.inserted;
        self.inserted += 1;
        let (reduced, mut combination) = self.reduce(v);
        match reduced.first_one() {
            None => false,
            Some(pivot) => {
                combination[index / WORD_BITS] |= 1 << (index % WORD_BITS);
                self.rows.push((pivot, reduced, combination));
                true
            }
        }
    }

    /// Returns `true` if `target` lies in the span of the inserted vectors.
    #[must_use]
    pub fn contains(&self, target: &BitVec) -> bool {
        self.reduce(target).0.is_zero()
    }

    /// Insertion indices of a subset of the inserted vectors that sums to
    /// `target`, sorted increasingly, or `None` if `target` is not in the span.
    ///
    /// # Panics
    ///
    /// Panics if `target.len()` differs from the ambient dimension.
    #[must_use]
    pub fn representation(&self, target: &BitVec) -> Option<Vec<usize>> {
        let (reduced, combination) = self.reduce(target);
        reduced.is_zero().then(|| {
            BitVec {
                len: self.inserted,
                words: combination,
            }
            .iter_ones()
            .collect()
        })
    }

    /// Reduces `v` by the basis. Returns the residue and the packed set of
    /// insertion indices whose sum is `v` minus the residue.
    fn reduce(&self, v: &BitVec) -> (BitVec, Vec<u64>) {
        assert_eq!(v.len(), self.dim, "length mismatch in basis reduction");
        let mut residue = v.clone();
        let mut used = vec![0u64; words_for(self.inserted)];
        // Each row's pivot is absent from every later row, so one pass in
        // insertion order clears every pivot.
        for (pivot, row, combination) in &self.rows {
            if residue.get(*pivot) {
                residue ^= row;
                for (u, c) in used.iter_mut().zip(combination) {
                    *u ^= c;
                }
            }
        }
        (residue, used)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand_chacha::ChaCha8Rng;
    use rand_core::{Rng, SeedableRng};

    fn rng() -> ChaCha8Rng {
        ChaCha8Rng::seed_from_u64(0x6766_3200)
    }

    #[test]
    fn indices_round_trip() {
        let v = BitVec::from_indices(130, [0, 5, 63, 64, 129]);
        assert_eq!(v.len(), 130);
        assert_eq!(v.weight(), 5);
        assert_eq!(v.iter_ones().collect::<Vec<_>>(), [0, 5, 63, 64, 129]);
        assert_eq!(v.first_one(), Some(0));
        assert!(BitVec::from_indices(7, [3, 3]).is_zero());
    }

    #[test]
    fn random_vectors_keep_the_tail_clear() {
        let mut rng = rng();
        for len in [0, 1, 63, 64, 65, 200] {
            let v = BitVec::random(len, &mut rng);
            assert!(v.tail_is_clear());
            assert_eq!(BitVec::from_words(len, v.as_words().to_vec()), Some(v));
        }
        assert_eq!(BitVec::from_words(3, vec![0b1000]), None);
        assert_eq!(BitVec::from_words(3, vec![0, 0]), None);
    }

    #[test]
    fn dot_and_products_match_naive_definitions() {
        let mut rng = rng();
        for (rows, cols) in [(1, 1), (7, 9), (64, 3), (65, 70), (130, 17)] {
            let a = BitMatrix::random(rows, cols, &mut rng);
            let u = BitVec::random(rows, &mut rng);
            let e = BitVec::random(cols, &mut rng);

            let y = a.transpose_mul_vec(&u);
            for c in 0..cols {
                let naive = (0..rows).fold(false, |acc, r| acc ^ (a.get(r, c) & u.get(r)));
                assert_eq!(y.get(c), naive);
                assert_eq!(a.column(c).dot(&u), naive);
            }

            let ae = a.mul_vec(&e);
            for r in 0..rows {
                let naive = (0..cols).fold(false, |acc, c| acc ^ (a.get(r, c) & e.get(c)));
                assert_eq!(ae.get(r), naive);
            }
        }
    }

    /// The sparse and dense representations agree on every operation.
    #[test]
    fn sparse_matches_dense() {
        let mut rng = rng();
        for (rows, cols) in [(1, 1), (7, 9), (64, 3), (65, 70), (130, 129)] {
            let dense = BitMatrix::random(rows, cols, &mut rng);
            let sparse = SparseMatrix::from_columns(
                rows,
                (0..cols).map(|c| {
                    // Each nonzero row twice, in reverse order: deduplicated.
                    let ones: Vec<usize> = dense.column(c).iter_ones().collect();
                    ones.iter().rev().chain(&ones).copied().collect::<Vec<_>>()
                }),
            );
            assert_eq!(Matrix::rows(&sparse), rows);
            assert_eq!(Matrix::cols(&sparse), cols);
            let u = BitVec::random(rows, &mut rng);
            assert_eq!(
                Matrix::transpose_mul_vec(&sparse, &u),
                dense.transpose_mul_vec(&u)
            );
            let picks: Vec<usize> = (0..cols).filter(|c| c % 3 == 1).collect();
            assert_eq!(
                Matrix::sum_columns(&sparse, &picks),
                Matrix::sum_columns(&dense, &picks)
            );
            for c in 0..cols {
                assert_eq!(Matrix::column(&sparse, c), dense.column(c));
                for r in 0..rows {
                    assert_eq!(sparse.get(r, c), dense.get(r, c));
                }
            }
        }
    }

    /// Matrices above the parallel threshold (with the `parallel` feature)
    /// still compute `Aᵀu` exactly: compare with column-by-column dot products.
    #[test]
    fn large_transpose_products_are_exact() {
        let mut rng = rng();
        // 64 words per column × 1100 columns > 2^16 words.
        let dense = BitMatrix::random(4096, 1100, &mut rng);
        let u = BitVec::random(4096, &mut rng);
        let expected: Vec<bool> = (0..1100).map(|c| dense.column(c).dot(&u)).collect();
        assert_eq!(
            dense.transpose_mul_vec(&u).iter().collect::<Vec<_>>(),
            expected
        );

        // About 76 800 nonzero entries > 2^16.
        let small = BitMatrix::random(512, 300, &mut rng);
        let sparse = SparseMatrix::from_columns(
            512,
            (0..300).map(|c| small.column(c).iter_ones().collect::<Vec<_>>()),
        );
        assert!(sparse.nonzeros() > 1 << 16);
        let u = BitVec::random(512, &mut rng);
        assert_eq!(
            Matrix::transpose_mul_vec(&sparse, &u),
            small.transpose_mul_vec(&u)
        );
    }

    /// Brute force: does some subset of `vectors` sum to `target`?
    fn subset_sum_exists(vectors: &[BitVec], target: &BitVec) -> bool {
        (0u32..1 << vectors.len()).any(|mask| {
            let mut acc = BitVec::zeros(target.len());
            for (j, v) in vectors.iter().enumerate() {
                if mask >> j & 1 == 1 {
                    acc ^= v;
                }
            }
            acc == *target
        })
    }

    #[test]
    fn basis_representations_are_exact() {
        let mut rng = rng();
        for trial in 0..400 {
            let dim = 1 + (trial % 9);
            let count = rng.next_u32() as usize % 10;
            let vectors: Vec<BitVec> = (0..count).map(|_| BitVec::random(dim, &mut rng)).collect();
            let mut basis = XorBasis::new(dim);
            for v in &vectors {
                basis.insert(v);
            }
            let target = BitVec::random(dim, &mut rng);
            match basis.representation(&target) {
                Some(subset) => {
                    let mut acc = BitVec::zeros(dim);
                    for j in subset {
                        acc ^= &vectors[j];
                    }
                    assert_eq!(acc, target);
                }
                None => assert!(!subset_sum_exists(&vectors, &target)),
            }
            assert_eq!(
                basis.contains(&target),
                basis.representation(&target).is_some()
            );
            assert!(basis.rank() <= dim.min(count));
        }
    }
}
