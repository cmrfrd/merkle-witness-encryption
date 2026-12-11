//! The gap system: Song's binary affine system (Definitions 3.7–3.11 and
//! Lemma 3.12, with the consistency change of paper App. A.1) as a
//! [`GapMatrix`] of coefficient patterns, and the honest tables of
//! Lemma 3.13.
//!
//! # Columns
//!
//! The table bit `T_{i,j,ℓ,s}` is column `((s·q^r + λ)·m + i)·m + j`, where
//! `m = n + 1`, `s ∈ K` is read as an integer, and `λ = Σ_h ℓ_h q^h`.
//!
//! # Rows
//!
//! The families come in the order of [`Family`], each in mixed radix, and
//! every `K`- or `E`-valued condition becomes its `a` or `e = ac` bits, in
//! increasing bit order `β`. Here `ι` numbers `𝒫` (see [`Admissible`]), `ν`
//! numbers its non-representatives, `T = q − 1 − W_deg` and
//! `L` is the number of forms.
//!
//! | Family | Row index | Rows |
//! |---|---|---|
//! | Degree, 3.8(a) | `(((i·m + j)·P^r + ι)·T + (t − W_deg − 1))·a + β`, `W_deg < t < q` | `m²·P^r·T·a` |
//! | Consistency, 3.8(b) and A.1 | `((i·m + j)·\|NR\| + ν)·e + β` | `m²·(P^r − W_ind − 1)·e` |
//! | Frobenius, 3.10(a) | `((i·m + j)·W_iso + k)·e + β`, `2k ≤ W_ind` | `m²·W_iso·e` |
//! | Linear combination, 3.10(b) | `(j·W_ind + k)·e + β`, `k + 1 ≤ W_ind` | `m·W_ind·e` |
//! | Forms, 3.10(c) | `(μ·(W_ind + 1) + k)·e + β`, `k ≤ W_ind` | `L·(W_ind + 1)·e` |
//! | Symmetry, 3.11(a) | `(s·q^r + λ)·m(m − 1)/2 + pair(i < j)` | `q^{r+1}·m(m − 1)/2` |
//! | Normalization, 3.11(b) | `s` | `q` |
//!
//! Pairs `i < j` are numbered lexicographically. The target is 1 exactly on
//! the normalization rows.
//!
//! # Coefficients
//!
//! The sample set is `S = K`, whose Lagrange basis is
//! `ℓ_s(X) = 1 + (X + s)^{q−1}`; since every binomial coefficient of
//! `q − 1 = 2^a − 1` is odd, `[X^t] ℓ_s = s^{q−1−t}` for `t ≥ 1` (with
//! `0⁰ = 1`). With `w_ℓ(p) = Π_h ℓ_h^{p_h}` and the moment coefficient
//! `μ_k(ℓ, s) = ℓ_s(ζ) w_ℓ(p(k))`, so that
//! `u_{i,j,k} = Σ_{ℓ,s} μ_k(ℓ, s) T_{i,j,ℓ,s}`, column `(i, j, ℓ, s)` has
//! these coefficients (Lemma 3.12):
//!
//! | Row group | Coefficient |
//! |---|---|
//! | Degree `(i, j, ι, t)` | `s^{q−1−t} w_ℓ(p_ι) ∈ K` |
//! | Consistency `(i, j, ν)` | `ℓ_s(ζ) (w_ℓ(p) + w_ℓ(p(ind p)))`, `p` the `ν`-th non-representative |
//! | Frobenius `(i, j, k)` | `μ_{2k} + μ_k²` (squaring is `𝔽₂`-linear and `T² = T`) |
//! | Linear combination `(j, k)` | `μ_{k+1}` if `i = 0`, else `y_i μ_k` |
//! | Forms `(μ, k)`, if `(i, j)` is a monomial of form `μ` | `μ_k` |
//! | Symmetry, normalization | `1` |

use alloc::vec;
use alloc::vec::Vec;

use super::GapParams;
use super::field::Ext;
use super::index::Admissible;
use super::matrix::{CellMut, GapMatrix, Shape, or_at, set_bits};
use super::quadratic::QuadraticSystem;
use crate::Error;
use crate::gf2::BitVec;
use crate::syndrome::SyndromeInstance;

/// The largest matrix [`System::build`] constructs: `2^30` nonzero entries,
/// about 4 GiB. The instances of Lemma 3.16 itself are far larger.
pub(crate) const MAX_NONZEROS: usize = 1 << 30;

/// The arena size, in words, from which [`System::build`] fills the cells
/// on all cores (with the `parallel` feature): 128 KB. The toy, at 30,720
/// words, is 2× faster on 4 cores.
#[cfg(feature = "parallel")]
const PARALLEL_WORDS: usize = 1 << 14;

/// The seven families of the gap system, in row order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Family {
    /// Definition 3.8(a): `deg F_{i,j,p} ≤ W_deg`.
    Degree,
    /// Definition 3.8(b), as paper App. A.1 changes it:
    /// `F_{i,j,p}(ζ) = F_{i,j,p(ind p)}(ζ)`.
    Consistency,
    /// Definition 3.10(a): `u_{i,j,2k} = u_{i,j,k}²`.
    Frobenius,
    /// Definition 3.10(b): `u_{0,j,k+1} = Σ_{i≥1} y_i u_{i,j,k}`.
    Linear,
    /// Definition 3.10(c): `Σ_{(i,j) ∈ h} u_{i,j,k} = 0`.
    Forms,
    /// Definition 3.11(a): `T_{i,j,ℓ,s} = T_{j,i,ℓ,s}`.
    Symmetry,
    /// Definition 3.11(b): `Σ_ℓ T_{0,0,ℓ,s} = 1`.
    Normalization,
}

impl Family {
    /// All families, in row order.
    #[cfg(test)]
    pub(crate) const ALL: [Self; 7] = [
        Self::Degree,
        Self::Consistency,
        Self::Frobenius,
        Self::Linear,
        Self::Forms,
        Self::Symmetry,
        Self::Normalization,
    ];
}

/// The row layout of the system (see the module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Layout {
    /// `m = n + 1`.
    pub(crate) m: usize,
    /// `q`.
    pub(crate) q: usize,
    /// `q^r`.
    pub(crate) labels: usize,
    /// `a = log₂ q`.
    pub(crate) log2_q: usize,
    /// `e = ac`.
    pub(crate) bits: usize,
    /// `T = q − 1 − W_deg`, the high coefficients per degree condition.
    pub(crate) high: usize,
    /// `|𝒫| = P^r`.
    pub(crate) admissible: usize,
    /// `|NR| = P^r − W_ind − 1`.
    pub(crate) others: usize,
    /// `W_ind`.
    pub(crate) w_ind: usize,
    /// `W_iso = W_ind/2 + 1`, the Frobenius conditions per entry.
    pub(crate) w_iso: usize,
    /// `L`, the number of forms.
    pub(crate) forms: usize,
    /// The first row of each family, then the number of rows.
    pub(crate) bases: [usize; 8],
}

impl Layout {
    /// The layout for `forms` forms.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] if a count overflows a `usize`.
    pub(crate) fn new(params: &GapParams, forms: usize) -> Result<Self, Error> {
        let m = params.vars() + 1;
        let q = params.field_order();
        let log2_q = params.log2_q() as usize;
        let bits = log2_q * params.ext_degree() as usize;
        let high = q - 1 - params.w_deg();
        let w_ind = params.w_ind();
        let admissible = params.admissible();
        let others = admissible - w_ind - 1;
        let w_iso = params.w_iso();
        debug_assert_eq!(w_ind / 2 + 1, w_iso);
        let product = |factors: &[usize]| {
            factors
                .iter()
                .try_fold(1usize, |acc, &x| acc.checked_mul(x))
                .ok_or(Error::InvalidParameters)
        };
        let counts = [
            product(&[m, m, admissible, high, log2_q])?,
            product(&[m, m, others, bits])?,
            product(&[m, m, w_iso, bits])?,
            product(&[m, w_ind, bits])?,
            product(&[forms, w_ind + 1, bits])?,
            product(&[q, params.labels(), m * (m - 1) / 2])?,
            q,
        ];
        let mut bases = [0usize; 8];
        for (f, count) in counts.into_iter().enumerate() {
            bases[f + 1] = bases[f]
                .checked_add(count)
                .ok_or(Error::InvalidParameters)?;
        }
        Ok(Self {
            m,
            q,
            labels: params.labels(),
            log2_q,
            bits,
            high,
            admissible,
            others,
            w_ind,
            w_iso,
            forms,
            bases,
        })
    }

    /// The number of rows `ℓ`.
    pub(crate) const fn rows(&self) -> usize {
        self.bases[7]
    }

    /// The first row of a family.
    pub(crate) const fn base(&self, family: Family) -> usize {
        self.bases[family as usize]
    }

    /// The family that row `row` belongs to.
    #[cfg(test)]
    pub(crate) fn family(&self, row: usize) -> Family {
        let f = self.bases[1..]
            .iter()
            .take_while(|&&end| end <= row)
            .count();
        Family::ALL[f.min(6)]
    }

    /// The rows of one `(i, j)` block of the degree family.
    pub(crate) const fn degree_block(&self) -> usize {
        self.admissible * self.high * self.log2_q
    }

    /// The rows of one `(i, j)` block of the consistency family.
    pub(crate) const fn consistency_block(&self) -> usize {
        self.others * self.bits
    }

    /// The rows of one `(i, j)` block of the Frobenius family.
    pub(crate) const fn frobenius_block(&self) -> usize {
        self.w_iso * self.bits
    }

    /// The rows of one `j` block of the linear-combination family.
    pub(crate) const fn linear_block(&self) -> usize {
        self.w_ind * self.bits
    }

    /// The rows of one form.
    pub(crate) const fn forms_block(&self) -> usize {
        (self.w_ind + 1) * self.bits
    }

    /// The rows of one `(s, λ)` block of the symmetry family: the pairs
    /// `i < j`.
    pub(crate) const fn pairs(&self) -> usize {
        self.m * (self.m - 1) / 2
    }

    /// The index of the pair `i < j` among all pairs, lexicographically.
    pub(crate) const fn pair(&self, i: usize, j: usize) -> usize {
        i * (2 * self.m - i - 1) / 2 + (j - i - 1)
    }

    /// An upper bound on the nonzero entries of the matrix, if it fits a
    /// `usize`: each column has at most one entry per row of each block it
    /// touches, and an entry `(i, j)` is a monomial of at most `max_forms`
    /// forms.
    fn nonzero_bound(&self, columns: usize, max_forms: usize) -> Option<usize> {
        let per_column = [
            Some(self.degree_block()),
            Some(self.consistency_block()),
            Some(self.frobenius_block()),
            Some(self.linear_block()),
            self.forms_block().checked_mul(max_forms),
            Some(2),
        ]
        .into_iter()
        .try_fold(0usize, |acc, x| acc.checked_add(x?))?;
        columns.checked_mul(per_column)
    }
}

/// `enc(x) = Σ_i x_i y_i` (Song §3.4). With the packing of [`Ext`],
/// `y_i = 2^{i−1}`, so this is the integer `Σ x_i 2^{i−1}`. Requires
/// `n ≤ ac`.
pub(crate) fn encode(x: &[bool]) -> u64 {
    x.iter()
        .enumerate()
        .filter(|&(_, &bit)| bit)
        .fold(0, |acc, (i, _)| acc | 1 << i)
}

/// The axis polynomials `P_{x,0}, …, P_{x,r−1}` of the encoding `ξ`
/// (Song Lemma 3.3): `P_{x,h}` is the unique polynomial over `K` of degree
/// `< c` with `P_{x,h}(ζ) = ξ^{d^h}`, the `K`-coordinates of `ξ^{d^h}` in the
/// basis `1, ζ, …, ζ^{c−1}`. Constant terms first.
pub(crate) fn axis_polynomials(ext: Ext, xi: u64, log2_radix: u32, axes: usize) -> Vec<Vec<u32>> {
    let mut polys = Vec::with_capacity(axes);
    let mut power = xi;
    for _ in 0..axes {
        polys.push((0..ext.degree()).map(|j| ext.coeff(power, j)).collect());
        for _ in 0..log2_radix {
            power = ext.square(power);
        }
    }
    polys
}

/// `ℓ_s(ζ) = 1 + (ζ + s)^{q−1}`, the Lagrange basis polynomial of `s` on
/// `S = K` at `ζ`. For `c = 1`, `ζ = 0` and this is `[s = 0]`.
pub(crate) fn lagrange_at_zeta(ext: Ext, s: u32) -> u64 {
    let q = u64::from(ext.base().order());
    1 ^ ext.pow(ext.zeta() ^ u64::from(s), q - 1)
}

/// `w_ℓ(p) = Π_h ℓ_h^{p_h}` for the label `λ = Σ_h ℓ_h q^h`, with `0⁰ = 1`.
pub(crate) fn label_weight(ext: Ext, lambda: usize, p: &[usize]) -> u32 {
    let k = ext.base();
    let q = k.order() as usize;
    let mut rest = lambda;
    p.iter().fold(1, |acc, &digit| {
        // A component is below `q ≤ 2^16`.
        let component = u32::try_from(rest % q).unwrap_or(0);
        rest /= q;
        k.mul(acc, k.pow(component, digit as u64))
    })
}

/// `(s, λ, i, j)` for a column `< M`.
pub(crate) fn split_column(params: &GapParams, column: usize) -> (usize, usize, usize, usize) {
    let m = params.vars() + 1;
    let (rest, j) = (column / m, column % m);
    let (rest, i) = (rest / m, rest % m);
    (rest / params.labels(), rest % params.labels(), i, j)
}

/// The honest table of `x` (Song Lemma 3.13): with `z = (1, x)` and the
/// honest label `ℓ_x(s) = (P_{x,0}(s), …, P_{x,r−1}(s))`, the block at
/// `(ℓ_x(s), s)` is `z zᵀ` for every sample `s`, and every other block is
/// zero. Returns its columns in increasing order; there are
/// `q·wt(z)² ≤ R₁` of them. Requires `x.len() = n`.
pub(crate) fn honest_columns(params: &GapParams, ext: Ext, x: &[bool]) -> Vec<usize> {
    let k = ext.base();
    let m = params.vars() + 1;
    let ones: Vec<usize> = core::iter::once(0)
        .chain((1..m).filter(|&i| x[i - 1]))
        .collect();
    let polys = axis_polynomials(ext, encode(x), params.log2_radix(), params.axes());
    let q = params.field_order();
    let mut out = Vec::with_capacity(q * ones.len() * ones.len());
    for s in 0..k.order() {
        let lambda = polys.iter().rev().fold(0usize, |acc, poly| {
            let value = poly.iter().rev().fold(0, |v, &c| k.mul(v, s) ^ c);
            acc * q + value as usize
        });
        let block = (s as usize * params.labels() + lambda) * m;
        for &i in &ones {
            for &j in &ones {
                out.push((block + i) * m + j);
            }
        }
    }
    out
}

/// The gap system for one statement, ready to build its matrix.
#[derive(Debug)]
pub(crate) struct System {
    ext: Ext,
    layout: Layout,
    admissible: Admissible,
    /// For each entry `(i, j)`, at `i·m + j`, the forms with the monomial
    /// `(i, j)`, in increasing order.
    forms_at: Vec<Vec<usize>>,
    /// `ℓ_s(ζ)` for every sample `s`.
    lagrange: Vec<u64>,
}

impl System {
    /// The system of `statement`, whose `n` must be `params.vars()`, if
    /// its matrix fits the limits.
    ///
    /// # Errors
    ///
    /// * [`Error::InvalidStatement`] if `statement` has another `n`.
    /// * [`Error::InvalidParameters`] if a count overflows, the system has
    ///   more than `u32::MAX` rows, or its matrix could have more than
    ///   [`MAX_NONZEROS`] entries. These checks run before anything larger
    ///   than the parameters is allocated, `𝒫` included.
    pub(crate) fn new(
        params: &GapParams,
        ext: Ext,
        statement: &QuadraticSystem,
    ) -> Result<Self, Error> {
        let (layout, forms_at) = Self::checked_layout(params, statement)?;
        let max_forms = forms_at.iter().map(Vec::len).max().unwrap_or(0);
        if layout
            .nonzero_bound(params.columns(), max_forms)
            .is_none_or(|bound| bound > MAX_NONZEROS)
        {
            return Err(Error::InvalidParameters);
        }
        Ok(Self::assemble(params, ext, layout, forms_at))
    }

    /// Like [`new`](Self::new), without the limit on nonzero entries, for
    /// checking single columns of systems too large to build.
    #[cfg(test)]
    pub(crate) fn unbounded(
        params: &GapParams,
        ext: Ext,
        statement: &QuadraticSystem,
    ) -> Result<Self, Error> {
        let (layout, forms_at) = Self::checked_layout(params, statement)?;
        Ok(Self::assemble(params, ext, layout, forms_at))
    }

    /// The layout and, for each entry `(i, j)`, the forms with the monomial
    /// `(i, j)`.
    fn checked_layout(
        params: &GapParams,
        statement: &QuadraticSystem,
    ) -> Result<(Layout, Vec<Vec<usize>>), Error> {
        if statement.vars() != params.vars() {
            return Err(Error::InvalidStatement);
        }
        let layout = Layout::new(params, statement.forms().len())?;
        if u32::try_from(layout.rows()).is_err() {
            return Err(Error::InvalidParameters);
        }
        let m = layout.m;
        let mut forms_at: Vec<Vec<usize>> = vec![Vec::new(); m * m];
        for (mu, form) in statement.forms().iter().enumerate() {
            for &(i, j) in form.monomials() {
                forms_at[i * m + j].push(mu);
            }
        }
        Ok((layout, forms_at))
    }

    /// The system, once its size is checked: enumerates `𝒫` and computes
    /// `ℓ_s(ζ)` for every sample.
    fn assemble(params: &GapParams, ext: Ext, layout: Layout, forms_at: Vec<Vec<usize>>) -> Self {
        let lagrange = (0..ext.base().order())
            .map(|s| lagrange_at_zeta(ext, s))
            .collect();
        Self {
            ext,
            layout,
            admissible: Admissible::new(params),
            forms_at,
            lagrange,
        }
    }

    /// The row layout.
    #[cfg(test)]
    pub(crate) const fn layout(&self) -> &Layout {
        &self.layout
    }

    /// `Reduce`: the system as a syndrome decoding instance `(A, s)`, with
    /// the patterns of every `(s, λ)` computed once.
    ///
    /// # Errors
    ///
    /// [`SyndromeInstance::new`] rejects a zero target, which cannot occur
    /// here: the target has `q ≥ 2` ones.
    pub(crate) fn build(&self) -> Result<SyndromeInstance<GapMatrix>, Error> {
        let layout = &self.layout;
        // The label weights of every λ, shared by all samples.
        let size = layout.admissible;
        let mut weights = Vec::with_capacity(layout.labels * size);
        let mut scratch = Scratch::default();
        for lambda in 0..layout.labels {
            self.label_weights(lambda, &mut scratch.weights);
            weights.extend_from_slice(&scratch.weights);
        }
        // Every cell in one zeroed arena, in column order.
        let shape = Shape::new(layout);
        let mut words = vec![0u64; layout.q * layout.labels * shape.stride()];
        self.fill_cells(&mut words, &weights);
        let matrix = GapMatrix::new(*layout, self.forms_at.clone(), words);
        let mut target = BitVec::zeros(layout.rows());
        for s in 0..layout.q {
            target.set(layout.base(Family::Normalization) + s, true);
        }
        SyndromeInstance::new(matrix, target)
    }

    /// Fills every cell of the zeroed arena `words`, given the label weights
    /// of every `λ`. With the `parallel` feature, arenas of at least
    /// [`PARALLEL_WORDS`] words are filled on all cores; each cell is
    /// written to its own words, so the result does not depend on the
    /// order.
    fn fill_cells(&self, words: &mut [u64], weights: &[u32]) {
        let layout = &self.layout;
        let (shape, size) = (Shape::new(layout), layout.admissible);
        let fill = |scratch: &mut Scratch, (index, cell): (usize, &mut [u64])| {
            let (s, lambda) = (index / layout.labels, index % layout.labels);
            let weights = &weights[lambda * size..(lambda + 1) * size];
            scratch.fill(self, s, weights, &mut shape.cell_mut(cell));
        };
        #[cfg(feature = "parallel")]
        if words.len() >= PARALLEL_WORDS {
            use rayon::prelude::*;
            words
                .par_chunks_exact_mut(shape.stride())
                .enumerate()
                .for_each_init(Scratch::default, fill);
            return;
        }
        let mut scratch = Scratch::default();
        for item in words.chunks_exact_mut(shape.stride()).enumerate() {
            fill(&mut scratch, item);
        }
    }

    /// The nonzero rows of one column, in increasing order, without
    /// building the matrix.
    #[cfg(test)]
    pub(crate) fn column_rows(&self, column: usize) -> Vec<usize> {
        let m = self.layout.m;
        let (cell, i, j) = (column / (m * m), column / m % m, column % m);
        let (s, lambda) = (cell / self.layout.labels, cell % self.layout.labels);
        let mut weights = Vec::new();
        self.label_weights(lambda, &mut weights);
        let shape = Shape::new(&self.layout);
        let mut words = vec![0u64; shape.stride()];
        Scratch::default().fill(self, s, &weights, &mut shape.cell_mut(&mut words));
        let mut out = Vec::new();
        shape.cell(&words).emit(
            &self.layout,
            &self.forms_at,
            (s, lambda, i, j),
            &mut |row| {
                out.push(row);
            },
        );
        out
    }

    /// The label weights `w_ℓ(p_ι)` for `ι < P^r`, for the label
    /// `λ = Σ_h ℓ_h q^h`, axis by axis: after axis `h`, entry
    /// `ι < P^{h+1}` holds `Π_{h' ≤ h} ℓ_{h'}^{p_{h'}}`.
    fn label_weights(&self, lambda: usize, weights: &mut Vec<u32>) {
        let field = self.ext.base();
        let (q, digits) = (self.layout.q, self.admissible.digits());
        weights.clear();
        weights.push(1);
        let mut rest = lambda;
        for _ in 0..self.admissible.axes() {
            // A component is below `q ≤ 2^16`.
            let component = u32::try_from(rest % q).unwrap_or(0);
            rest /= q;
            let len = weights.len();
            let mut power = 1;
            for _ in 1..digits {
                power = field.mul(power, component);
                for index in 0..len {
                    let weight = field.mul(weights[index], power);
                    weights.push(weight);
                }
            }
        }
    }
}

/// Scratch space for computing the [`Cell`] of one `(s, λ)`.
#[derive(Debug, Default)]
struct Scratch {
    /// `w_ℓ(p_ι)` for `ι < P^r`, for one label.
    weights: Vec<u32>,
    /// The sample of [`degree_rows`](Self::degree_rows), if any.
    rows_of: Option<usize>,
    /// The degree rows of one sample `s`: for each bit `b < a`, the packed
    /// `T·a` bits of `R_s(ω^b)` (see [`Scratch::fill`]), `stride` words
    /// each.
    degree_rows: Vec<u64>,
    /// `R_s(w)` for one weight.
    row: Vec<u64>,
    /// `μ_k` for `k ≤ W_ind`.
    moments: Vec<u64>,
}

impl Scratch {
    /// Computes the degree rows of `s` (see [`Scratch::fill`]), unless they
    /// are those of the last call.
    fn degree_rows(&mut self, system: &System, s: usize) {
        if self.rows_of == Some(s) {
            return;
        }
        let layout = &system.layout;
        let field = system.ext.base();
        let (high, k_bits) = (layout.high, layout.log2_q);
        let stride = (high * k_bits).div_ceil(64);
        // `s < q ≤ 2^16`.
        let point = u32::try_from(s).unwrap_or(0);
        // s^{T−1}, …, s^0: row t is [X^{W_deg + 1 + t}] ℓ_s = s^{T−1−t}.
        let mut powers = vec![0u32; high];
        let mut power = 1;
        for slot in powers.iter_mut().rev() {
            *slot = power;
            power = field.mul(power, point);
        }
        self.degree_rows.clear();
        self.degree_rows.resize(k_bits * stride, 0);
        for (b, row) in self.degree_rows.chunks_exact_mut(stride).enumerate() {
            for (t, &power) in powers.iter().enumerate() {
                let coefficient = field.mul(power, 1 << b);
                set_bits(row, t * k_bits, u64::from(coefficient), k_bits);
            }
        }
        self.row.clear();
        self.row.resize(stride, 0);
        self.rows_of = Some(s);
    }
}

impl Scratch {
    /// Fills `cell` with the patterns of `(s, λ)`, given the label weights
    /// `w_ℓ(p_ι)` of `λ` (see the module documentation for the
    /// coefficients).
    fn fill(&mut self, system: &System, s: usize, weights: &[u32], cell: &mut CellMut<'_>) {
        let (ext, layout) = (system.ext, &system.layout);
        let (k_bits, e_bits) = (layout.log2_q, layout.bits);

        // Degree: the block of ι is R_s(w_ℓ(p_ι)), where R_s(w) holds
        // [X^t] (w ℓ_s) = w s^{q−1−t} for W_deg < t < q. It is 𝔽₂-linear in
        // w, so it is the sum of the rows R_s(ω^b) for the bits b of w.
        self.degree_rows(system, s);
        let stride = self.row.len();
        for (iota, &weight) in weights.iter().enumerate() {
            if weight == 0 {
                continue;
            }
            self.row.fill(0);
            let mut rest = weight;
            while rest != 0 {
                let b = rest.trailing_zeros() as usize;
                let basis = &self.degree_rows[b * stride..(b + 1) * stride];
                for (r, &x) in self.row.iter_mut().zip(basis) {
                    *r ^= x;
                }
                rest &= rest - 1;
            }
            or_at(cell.degree, iota * layout.high * k_bits, &self.row);
        }

        let at_zeta = system.lagrange[s];
        if at_zeta == 0 {
            // Every moment coefficient has the factor ℓ_s(ζ).
            return;
        }

        for (nu, &(iota, rep)) in system.admissible.others().iter().enumerate() {
            let difference = weights[iota] ^ weights[rep];
            set_bits(
                cell.consistency,
                nu * e_bits,
                ext.scale(difference, at_zeta),
                e_bits,
            );
        }

        self.moments.clear();
        self.moments.extend(
            system
                .admissible
                .representatives()
                .iter()
                .map(|&iota| ext.scale(weights[iota], at_zeta)),
        );
        let mu = &self.moments;

        for k in 0..layout.w_iso {
            let value = mu[2 * k] ^ ext.square(mu[k]);
            set_bits(cell.frobenius, k * e_bits, value, e_bits);
        }

        let linear_words = cell.linear_words;
        for (i, pattern) in cell.linear.chunks_exact_mut(linear_words).enumerate() {
            for k in 0..layout.w_ind {
                let coefficient = if i == 0 {
                    mu[k + 1]
                } else {
                    ext.mul(1 << (i - 1), mu[k])
                };
                set_bits(pattern, k * e_bits, coefficient, e_bits);
            }
        }

        for (k, &moment) in mu.iter().enumerate() {
            set_bits(cell.forms, k * e_bits, moment, e_bits);
        }
    }
}
