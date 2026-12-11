//! The matrix of the gap system, stored by the coefficient patterns of its
//! columns.
//!
//! Every column `(s, λ, i, j)` of the gap system (Lemma 3.12; the row
//! layout is in `system.rs`) is made of a few *patterns* that depend only on
//! `(s, λ)`, placed at offsets that depend only on `(i, j)`:
//!
//! * the degree, consistency and Frobenius patterns, in the `(i, j)` block
//!   of their families;
//! * the linear-combination pattern of `i`, in the `j` block;
//! * the forms pattern, in the block of every form with the monomial
//!   `(i, j)`;
//! * one symmetry entry if `i ≠ j`, and one normalization entry if
//!   `i = j = 0`.
//!
//! [`GapMatrix`] stores the patterns of each `(s, λ)` once, packed 64 bits
//! per word, instead of `M` explicit columns. This is the structure paper
//! App. A.1 uses to describe `A` by a small XOR circuit: the patterns are
//! the circuit's coefficients, and `Aᵀu` is computed from them directly.

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use zeroize::Zeroizing;

use super::system::{Family, Layout};
use crate::gf2::{BitVec, Matrix, SparseBuilder, SparseMatrix};

/// The work, in arena words times columns per cell, from which `Aᵀu` is
/// computed on all cores (with the `parallel` feature). The toy, at
/// 768,000, is 1.3× faster on 4 cores, the gap toy 2.1×.
#[cfg(feature = "parallel")]
const PARALLEL_WORK: usize = 1 << 18;

/// Sets the bits of `value`, at most `width ≤ 64` of them, at bit `offset`
/// of a packed pattern: coefficient bit `β` becomes row offset
/// `offset + β`.
pub(crate) fn set_bits(words: &mut [u64], offset: usize, value: u64, width: usize) {
    debug_assert!(width == 64 || value >> width == 0);
    if value == 0 {
        return;
    }
    let (word, shift) = (offset / 64, offset % 64);
    words[word] |= value << shift;
    if shift != 0 && value >> (64 - shift) != 0 {
        words[word + 1] |= value >> (64 - shift);
    }
}

/// ORs the packed bit string `src` into a packed pattern at bit `offset`.
/// Bits of `src` past its length are zero, and so stay inside the pattern.
pub(crate) fn or_at(words: &mut [u64], offset: usize, src: &[u64]) {
    let (first, shift) = (offset / 64, offset % 64);
    for (k, &word) in src.iter().enumerate() {
        if word == 0 {
            continue;
        }
        words[first + k] |= word << shift;
        if shift != 0 && word >> (64 - shift) != 0 {
            words[first + k + 1] |= word >> (64 - shift);
        }
    }
}

/// Calls `push(base + o)` for every set bit `o` of a packed pattern, in
/// increasing order.
fn push_ones(words: &[u64], base: usize, push: &mut impl FnMut(usize)) {
    for (k, &word) in words.iter().enumerate() {
        let mut rest = word;
        while rest != 0 {
            push(base + 64 * k + rest.trailing_zeros() as usize);
            rest &= rest - 1;
        }
    }
}

/// The number of set bits of a packed pattern.
fn ones(words: &[u64]) -> usize {
    words.iter().map(|w| w.count_ones() as usize).sum()
}

/// XORs a packed pattern into `acc` at bit `offset`. `acc` has a spare
/// word past the last row's, which stays zero.
fn xor_at(acc: &mut [u64], offset: usize, pattern: &[u64]) {
    let (first, shift) = (offset / 64, offset % 64);
    let dst = &mut acc[first..=first + pattern.len()];
    if shift == 0 {
        for (a, &p) in dst.iter_mut().zip(pattern) {
            *a ^= p;
        }
    } else {
        for (k, &p) in pattern.iter().enumerate() {
            dst[k] ^= p << shift;
            dst[k + 1] ^= p >> (64 - shift);
        }
    }
}

/// The one-bit pattern of a single entry.
const ONE: [u64; 1] = [1];

/// A pattern of a cell, as a piece of a column (see [`Cell::pieces`]).
#[derive(Clone, Copy, Debug)]
enum Piece {
    Degree,
    Consistency,
    Frobenius,
    /// The linear-combination pattern of `i`.
    Linear(usize),
    Forms,
    /// A single entry: symmetry or normalization.
    One,
}

/// `⊕_k a_k ∧ b_k` over the words of `a`, which may be a prefix's
/// length: the parity of its ones is `⟨a, b⟩` over `𝔽₂` if `b` is zero
/// past `a`, or `a` is zero past its length.
#[inline]
fn and_xor(a: &[u64], b: &[u64]) -> u64 {
    debug_assert!(a.len() <= b.len());
    a.iter().zip(b).fold(0, |acc, (x, y)| acc ^ (x & y))
}

/// `pattern` without its trailing zero words. Many patterns end in zeros
/// or vanish: at `c = 1` every moment coefficient of a sample `s ≠ 0` is
/// zero, and the label `ℓ = 0` has degree entries only for `p = 0`.
fn trimmed(pattern: &[u64]) -> &[u64] {
    let len = pattern.iter().rposition(|&w| w != 0).map_or(0, |k| k + 1);
    &pattern[..len]
}

/// The bits of a vector `u` in the `count` consecutive blocks of `len` bits
/// of one family, starting at row `base`, each copied to word-aligned
/// storage so that its inner product with a pattern is word by word. The
/// copy is zeroized on drop: `u` is the secret of Definition 3.12.
struct Blocks {
    words: Zeroizing<Vec<u64>>,
    /// Words per block, as for a pattern of `len` bits.
    stride: usize,
}

impl Blocks {
    fn new(u: &[u64], base: usize, len: usize, count: usize) -> Self {
        let stride = len.div_ceil(64);
        let at = |k: usize| u.get(k).copied().unwrap_or(0);
        let mut words = Vec::with_capacity(stride * count);
        for b in 0..count {
            let start = base + b * len;
            let (first, shift) = (start / 64, start % 64);
            for k in 0..stride {
                let mut word = at(first + k) >> shift;
                if shift != 0 {
                    word |= at(first + k + 1) << (64 - shift);
                }
                words.push(word);
            }
            if !len.is_multiple_of(64) {
                // The next block's bits, past this one's end.
                *words.last_mut().expect("stride ≥ 1") &= (1 << (len % 64)) - 1;
            }
        }
        Self {
            words: Zeroizing::new(words),
            stride,
        }
    }

    /// Block `b`.
    #[inline]
    fn get(&self, b: usize) -> &[u64] {
        &self.words[b * self.stride..(b + 1) * self.stride]
    }
}

/// The word counts of the patterns of one `(s, λ)`, the same for every
/// `(s, λ)`: a cell is `stride()` consecutive words of the arena, holding
/// the degree, consistency, Frobenius, `m` linear-combination and forms
/// patterns in that order, then zeros up to a multiple of 8 words, so that
/// every cell starts a 64-byte cache line (unaligned cells made `Aᵀu` 2%
/// slower at the toy).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Shape {
    degree: usize,
    consistency: usize,
    frobenius: usize,
    /// Words per linear-combination pattern; there are `m` of them.
    linear: usize,
    m: usize,
    forms: usize,
}

impl Shape {
    /// The shape of the cells of `layout`.
    pub(crate) const fn new(layout: &Layout) -> Self {
        Self {
            degree: layout.degree_block().div_ceil(64),
            consistency: layout.consistency_block().div_ceil(64),
            frobenius: layout.frobenius_block().div_ceil(64),
            linear: layout.linear_block().div_ceil(64),
            m: layout.m,
            forms: layout.forms_block().div_ceil(64),
        }
    }

    /// The words of one cell.
    pub(crate) const fn stride(self) -> usize {
        (self.degree + self.consistency + self.frobenius + self.m * self.linear + self.forms)
            .next_multiple_of(8)
    }

    /// The patterns of the cell stored in `words`.
    pub(crate) fn cell(self, words: &[u64]) -> Cell<'_> {
        let (degree, rest) = words.split_at(self.degree);
        let (consistency, rest) = rest.split_at(self.consistency);
        let (frobenius, rest) = rest.split_at(self.frobenius);
        let (linear, rest) = rest.split_at(self.m * self.linear);
        let forms = &rest[..self.forms];
        Cell {
            degree,
            consistency,
            frobenius,
            linear,
            linear_words: self.linear,
            forms,
        }
    }

    /// The patterns of the cell stored in `words`, to fill.
    pub(crate) fn cell_mut(self, words: &mut [u64]) -> CellMut<'_> {
        let (degree, rest) = words.split_at_mut(self.degree);
        let (consistency, rest) = rest.split_at_mut(self.consistency);
        let (frobenius, rest) = rest.split_at_mut(self.frobenius);
        let (linear, rest) = rest.split_at_mut(self.m * self.linear);
        let forms = &mut rest[..self.forms];
        CellMut {
            degree,
            consistency,
            frobenius,
            linear,
            linear_words: self.linear,
            forms,
        }
    }
}

/// The bits of `u` that `Aᵀu` reads: word-aligned copies of its blocks in
/// the five pattern families, and `u` itself for the single-entry rows.
struct Slices<'u> {
    u: &'u [u64],
    degree: Blocks,
    consistency: Blocks,
    frobenius: Blocks,
    linear: Blocks,
    forms: Blocks,
    symmetry: usize,
    normalization: usize,
}

impl<'u> Slices<'u> {
    fn new(layout: &Layout, u: &'u [u64]) -> Self {
        let m = layout.m;
        let blocks = |family, len, count| Blocks::new(u, layout.base(family), len, count);
        Self {
            u,
            degree: blocks(Family::Degree, layout.degree_block(), m * m),
            consistency: blocks(Family::Consistency, layout.consistency_block(), m * m),
            frobenius: blocks(Family::Frobenius, layout.frobenius_block(), m * m),
            linear: blocks(Family::Linear, layout.linear_block(), m),
            forms: blocks(Family::Forms, layout.forms_block(), layout.forms),
            symmetry: layout.base(Family::Symmetry),
            normalization: layout.base(Family::Normalization),
        }
    }

    /// Bit `row` of `u`.
    #[inline]
    fn bit(&self, row: usize) -> u64 {
        (self.u[row / 64] >> (row % 64)) & 1
    }
}

/// The coefficient patterns of the columns `T_{·,·,ℓ,s}` of one `(s, λ)`
/// (see `system.rs` for the coefficients), packed 64 bits per word: bit `o`
/// of a pattern is set if the columns have an entry at row offset `o` of
/// the family's block. Only the linear-combination pattern depends on `i`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cell<'a> {
    /// Degree, Definition 3.8(a): one `(i, j)` block.
    degree: &'a [u64],
    /// Consistency, Definition 3.8(b) and App. A.1: one `(i, j)` block.
    consistency: &'a [u64],
    /// Frobenius, Definition 3.10(a): one `(i, j)` block.
    frobenius: &'a [u64],
    /// Linear combination, Definition 3.10(b): one `j` block per `i`, each
    /// `linear_words` long.
    linear: &'a [u64],
    linear_words: usize,
    /// Forms, Definition 3.10(c): one form's block.
    forms: &'a [u64],
}

/// A [`Cell`] to fill, with every pattern zero to start with.
#[derive(Debug)]
pub(crate) struct CellMut<'a> {
    pub(crate) degree: &'a mut [u64],
    pub(crate) consistency: &'a mut [u64],
    pub(crate) frobenius: &'a mut [u64],
    /// The `m` linear-combination patterns, `linear_words` each.
    pub(crate) linear: &'a mut [u64],
    pub(crate) linear_words: usize,
    pub(crate) forms: &'a mut [u64],
}

impl<'a> Cell<'a> {
    /// The linear-combination pattern of `i`.
    fn linear(&self, i: usize) -> &'a [u64] {
        &self.linear[i * self.linear_words..(i + 1) * self.linear_words]
    }

    /// The packed words of a piece; a single entry is the one-bit pattern
    /// `[1]`.
    fn pattern(&self, piece: Piece) -> &'a [u64] {
        match piece {
            Piece::Degree => self.degree,
            Piece::Consistency => self.consistency,
            Piece::Frobenius => self.frobenius,
            Piece::Linear(i) => self.linear(i),
            Piece::Forms => self.forms,
            Piece::One => &ONE,
        }
    }

    /// Calls `piece(offset, which)` for the pieces of column
    /// `(s, λ, i, j)` in increasing row order, where this is the cell of
    /// `(s, λ)` and `forms_at[i·m + j]` lists the forms with the monomial
    /// `(i, j)`: each pattern at the first row of its block, and the
    /// symmetry and normalization entries at their rows.
    fn pieces(
        layout: &Layout,
        forms_at: &[Vec<usize>],
        (s, lambda, i, j): (usize, usize, usize, usize),
        piece: &mut impl FnMut(usize, Piece),
    ) {
        let block = i * layout.m + j;
        piece(
            layout.base(Family::Degree) + block * layout.degree_block(),
            Piece::Degree,
        );
        piece(
            layout.base(Family::Consistency) + block * layout.consistency_block(),
            Piece::Consistency,
        );
        piece(
            layout.base(Family::Frobenius) + block * layout.frobenius_block(),
            Piece::Frobenius,
        );
        piece(
            layout.base(Family::Linear) + j * layout.linear_block(),
            Piece::Linear(i),
        );
        for &mu in &forms_at[block] {
            piece(
                layout.base(Family::Forms) + mu * layout.forms_block(),
                Piece::Forms,
            );
        }
        if i != j {
            let pairs =
                layout.base(Family::Symmetry) + (s * layout.labels + lambda) * layout.pairs();
            piece(pairs + layout.pair(i.min(j), i.max(j)), Piece::One);
        }
        if i == 0 && j == 0 {
            piece(layout.base(Family::Normalization) + s, Piece::One);
        }
    }

    /// Calls `push(row)` for every row of column `(s, λ, i, j)`, in
    /// increasing order (see [`pieces`](Self::pieces)).
    pub(crate) fn emit(
        &self,
        layout: &Layout,
        forms_at: &[Vec<usize>],
        column: (usize, usize, usize, usize),
        push: &mut impl FnMut(usize),
    ) {
        Self::pieces(layout, forms_at, column, &mut |offset, piece| {
            push_ones(self.pattern(piece), offset, push);
        });
    }
}

/// The matrix `A` of the gap reduction (Lemma 3.12, paper App. A.1), stored
/// by the coefficient patterns of its columns.
///
/// Column `(s, λ, i, j)` of `A` is the table bit `T_{i,j,ℓ,s}`. Its entries
/// in the degree, consistency, Frobenius, linear-combination and forms
/// families are the same few patterns for every `(i, j)`, shifted to the
/// blocks of `(i, j)`, of `j`, or of the forms containing the monomial
/// `(i, j)`. This matrix stores those patterns once per `(s, λ)`: 240 KB
/// for [`GapParams::toy`](super::GapParams::toy), against 61 MB for its
/// 15.3 million explicit entries, and 1 MB against 268 MB for
/// [`GapParams::toy_with_gap`](super::GapParams::toy_with_gap). [`Matrix::transpose_mul_vec`]
/// computes `Aᵀu` from the patterns, and [`to_sparse`](Self::to_sparse)
/// gives the explicit [`SparseMatrix`].
///
/// Two matrices are equal if they have the same layout, forms and patterns,
/// which are functions of the parameters and the forms.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct GapMatrix {
    layout: Layout,
    /// For each entry `(i, j)`, at `i·m + j`, the forms with the monomial
    /// `(i, j)`, in increasing order.
    forms_at: Vec<Vec<usize>>,
    /// The patterns of every `(s, λ)`, cell `s·q^r + λ` at words
    /// `(s·q^r + λ)·stride ..` (see [`Shape`]).
    words: Vec<u64>,
}

impl GapMatrix {
    /// The matrix with this layout, forms and patterns.
    pub(crate) fn new(layout: Layout, forms_at: Vec<Vec<usize>>, words: Vec<u64>) -> Self {
        debug_assert_eq!(
            words.len(),
            layout.q * layout.labels * Shape::new(&layout).stride()
        );
        debug_assert_eq!(forms_at.len(), layout.m * layout.m);
        Self {
            layout,
            forms_at,
            words,
        }
    }

    /// The cells, in column order.
    fn cells(&self) -> impl Iterator<Item = Cell<'_>> {
        let shape = Shape::new(&self.layout);
        self.words
            .chunks_exact(shape.stride())
            .map(move |words| shape.cell(words))
    }

    /// The cell of `s·q^r + λ`.
    fn cell(&self, index: usize) -> Cell<'_> {
        let shape = Shape::new(&self.layout);
        let stride = shape.stride();
        shape.cell(&self.words[index * stride..(index + 1) * stride])
    }

    /// `(s·q^r + λ, i, j)` for column `c`.
    ///
    /// # Panics
    ///
    /// Panics if `c` is out of range.
    fn split(&self, c: usize) -> (usize, usize, usize) {
        assert!(c < self.cols(), "column {c} out of range");
        let m = self.layout.m;
        (c / (m * m), c / m % m, c % m)
    }

    /// Calls `push(row)` for every row of column `c`, in increasing order.
    fn for_each_row(&self, c: usize, push: &mut impl FnMut(usize)) {
        let (cell, i, j) = self.split(c);
        let (s, lambda) = (cell / self.layout.labels, cell % self.layout.labels);
        self.cell(cell)
            .emit(&self.layout, &self.forms_at, (s, lambda, i, j), push);
    }

    /// XORs column `c` into `acc`, which has a spare word past the last
    /// row's.
    fn xor_column(&self, c: usize, acc: &mut [u64]) {
        let (cell, i, j) = self.split(c);
        let (s, lambda) = (cell / self.layout.labels, cell % self.layout.labels);
        let cell = self.cell(cell);
        Cell::pieces(
            &self.layout,
            &self.forms_at,
            (s, lambda, i, j),
            &mut |offset, piece| xor_at(acc, offset, cell.pattern(piece)),
        );
    }

    /// The sum of the given columns, word by word.
    fn sum(&self, columns: impl IntoIterator<Item = usize>) -> BitVec {
        let rows = self.rows();
        let mut acc = vec![0u64; rows.div_ceil(64) + 1];
        for c in columns {
            self.xor_column(c, &mut acc);
        }
        debug_assert_eq!(acc.last(), Some(&0));
        acc.pop();
        BitVec::from_words(rows, acc).expect("patterns have no bits past their blocks")
    }

    /// Calls `share(i·m + j, ⟨a_c, u⟩)` for the `m²` columns `c` of the
    /// cell `cell` of `s·q^r + λ = index` (see
    /// [`Matrix::transpose_mul_vec`]).
    fn cell_shares(
        &self,
        slices: &Slices<'_>,
        (index, cell): (usize, Cell<'_>),
        share: &mut impl FnMut(usize, u64),
    ) {
        let layout = &self.layout;
        let m = layout.m;
        let s = index / layout.labels;
        let (degree, consistency, frobenius, forms) = (
            trimmed(cell.degree),
            trimmed(cell.consistency),
            trimmed(cell.frobenius),
            trimmed(cell.forms),
        );
        for i in 0..m {
            let linear = trimmed(cell.linear(i));
            for j in 0..m {
                let block = i * m + j;
                let mut acc = and_xor(degree, slices.degree.get(block))
                    ^ and_xor(consistency, slices.consistency.get(block))
                    ^ and_xor(frobenius, slices.frobenius.get(block))
                    ^ and_xor(linear, slices.linear.get(j));
                if !forms.is_empty() {
                    for &mu in &self.forms_at[block] {
                        acc ^= and_xor(forms, slices.forms.get(mu));
                    }
                }
                let mut bit = u64::from(acc.count_ones() & 1);
                if i != j {
                    bit ^= slices.bit(
                        slices.symmetry + index * layout.pairs() + layout.pair(i.min(j), i.max(j)),
                    );
                }
                if i == 0 && j == 0 {
                    bit ^= slices.bit(slices.normalization + s);
                }
                share(block, bit);
            }
        }
    }

    /// The number of nonzero entries, counted from the patterns: each
    /// `(s, λ)` contributes its degree, consistency and Frobenius patterns
    /// `m²` times, each linear-combination pattern `m` times, its forms
    /// pattern once per monomial of every form, and the `m(m − 1)`
    /// symmetry entries and one normalization entry.
    #[must_use]
    pub fn nonzeros(&self) -> usize {
        let m = self.layout.m;
        let monomials: usize = self.forms_at.iter().map(Vec::len).sum();
        self.cells()
            .map(|cell| {
                m * m * (ones(cell.degree) + ones(cell.consistency) + ones(cell.frobenius))
                    + m * ones(cell.linear)
                    + monomials * ones(cell.forms)
                    + m * (m - 1)
                    + 1
            })
            .sum()
    }

    /// The nonzero rows of column `c`, in increasing order.
    ///
    /// # Panics
    ///
    /// Panics if `c` is out of range.
    #[must_use]
    pub fn column_rows(&self, c: usize) -> Vec<u32> {
        let mut out = Vec::new();
        // Rows fit a `u32`: `Reduce` refuses larger systems.
        #[allow(clippy::cast_possible_truncation)]
        self.for_each_row(c, &mut |row| out.push(row as u32));
        out
    }

    /// The same matrix as an explicit [`SparseMatrix`] in compressed sparse
    /// column form, with [`nonzeros`](Self::nonzeros) entries (4 bytes
    /// each). The row offsets of each pattern are decoded once per
    /// `(s, λ)` and copied, shifted, into its `m²` columns.
    #[must_use]
    pub fn to_sparse(&self) -> SparseMatrix {
        let layout = &self.layout;
        let m = layout.m;
        let mut a = SparseBuilder::with_capacity(self.rows(), self.cols(), self.nonzeros());
        // The set bits of the degree, consistency, Frobenius and forms
        // patterns, then of the linear-combination pattern of each `i`.
        let mut offsets: Vec<Vec<u32>> = vec![Vec::new(); 4 + m];
        let slot = |piece: Piece| match piece {
            Piece::Degree => 0,
            Piece::Consistency => 1,
            Piece::Frobenius => 2,
            Piece::Forms => 3,
            Piece::Linear(i) => 4 + i,
            Piece::One => unreachable!("single entries are pushed directly"),
        };
        for (index, cell) in self.cells().enumerate() {
            let (s, lambda) = (index / layout.labels, index % layout.labels);
            let pieces = [
                Piece::Degree,
                Piece::Consistency,
                Piece::Frobenius,
                Piece::Forms,
            ]
            .into_iter()
            .chain((0..m).map(Piece::Linear));
            for piece in pieces {
                let list = &mut offsets[slot(piece)];
                list.clear();
                // Offsets within a block are below `rows ≤ u32::MAX`.
                #[allow(clippy::cast_possible_truncation)]
                push_ones(cell.pattern(piece), 0, &mut |o| list.push(o as u32));
            }
            for i in 0..m {
                for j in 0..m {
                    Cell::pieces(
                        layout,
                        &self.forms_at,
                        (s, lambda, i, j),
                        &mut |base, piece| match piece {
                            Piece::One => a.push(base),
                            piece => a.extend_shifted(base, &offsets[slot(piece)]),
                        },
                    );
                    a.end_sorted_column();
                }
            }
        }
        a.build()
    }
}

impl Matrix for GapMatrix {
    fn rows(&self) -> usize {
        self.layout.rows()
    }

    fn cols(&self) -> usize {
        self.layout.q * self.layout.labels * self.layout.m * self.layout.m
    }

    fn column(&self, c: usize) -> BitVec {
        self.sum([c])
    }

    /// `Aᵀu` from the patterns: the bits of `u` in every block are copied to
    /// word-aligned storage once, and the share of column `(s, λ, i, j)` is
    /// the parity of the word-wise inner products of the cell's patterns
    /// with the blocks of `(i, j)`, of `j` and of the forms, plus the
    /// symmetry and normalization bits. With the `parallel` feature, large
    /// matrices compute the cells on all cores.
    fn transpose_mul_vec(&self, u: &BitVec) -> BitVec {
        assert_eq!(
            u.len(),
            self.rows(),
            "length mismatch in transposed product"
        );
        let slices = Slices::new(&self.layout, u.as_words());
        let cols = self.cols();
        let block = self.layout.m * self.layout.m;
        let mut out = vec![0u64; cols.div_ceil(64)];
        #[cfg(feature = "parallel")]
        if self.words.len() * block >= PARALLEL_WORK {
            use rayon::prelude::*;
            // One byte per share, cell by cell, then packed.
            let mut shares = Zeroizing::new(vec![0u8; cols]);
            let shape = Shape::new(&self.layout);
            shares
                .par_chunks_exact_mut(block)
                .zip(self.words.par_chunks_exact(shape.stride()))
                .enumerate()
                .for_each(|(index, (chunk, words))| {
                    let cell = (index, shape.cell(words));
                    self.cell_shares(&slices, cell, &mut |entry, share| {
                        chunk[entry] = u8::from(share == 1);
                    });
                });
            for (c, &share) in shares.iter().enumerate() {
                out[c / 64] |= u64::from(share) << (c % 64);
            }
            return BitVec::from_words(cols, out).expect("only columns below `cols` are set");
        }
        for (index, cell) in self.cells().enumerate() {
            self.cell_shares(&slices, (index, cell), &mut |entry, share| {
                let c = index * block + entry;
                out[c / 64] |= share << (c % 64);
            });
        }
        BitVec::from_words(cols, out).expect("only columns below `cols` are set")
    }

    fn sum_columns(&self, columns: &[usize]) -> BitVec {
        self.sum(columns.iter().copied())
    }
}

impl fmt::Debug for GapMatrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GapMatrix")
            .field("rows", &self.rows())
            .field("cols", &self.cols())
            .field("nonzeros", &self.nonzeros())
            .finish_non_exhaustive()
    }
}
