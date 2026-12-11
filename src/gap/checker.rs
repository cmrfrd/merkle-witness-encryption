//! An independent, field-level evaluation of Song's seven families
//! (Definitions 3.7–3.11, with paper App. A.1's consistency change), for
//! testing the matrix the builder emits.
//!
//! The checker shares only the field arithmetic ([`Gf2a`], [`Ext`]) and the
//! forms with the builder. Everything else is recomputed from the
//! definitions, by different means:
//!
//! * the budgets `W_syn`, `W_iso`, `W_ind`, `W_deg` and `P` from
//!   `(n, q, c, d, r)`;
//! * `𝒫` by enumeration, and the representatives `p(k)` as the
//!   colex-largest `p ∈ 𝒫` with `ind p = k`, by brute force (rather than the
//!   greedy lift);
//! * the readouts `f_{i,j,p}(s) = Σ_ℓ T_{i,j,ℓ,s} Π_h ℓ_h^{p_h}` from the
//!   table entries;
//! * the interpolants `F_{i,j,p}` by Newton's divided differences on all of
//!   `S = K` (rather than the closed-form Lagrange basis), and
//!   `u_{i,j,k} = F_{i,j,p(k)}(ζ)` by Horner's rule;
//! * every condition as a field element, split into bits, in the
//!   documented row order.
//!
//! So `A e` must equal [`Checker::check`]`(e)` for every table `e`.

// The names mirror the subscripts of Song's definitions.
#![allow(clippy::many_single_char_names)]

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use super::GapParams;
use super::field::Ext;
use super::quadratic::Form;
use super::system::Family;
use crate::gf2::BitVec;

/// A deliberate error in one of the checker's conventions. Each must make
/// the checker disagree with the matrix on some table, which shows that
/// agreement tests that convention.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mutation {
    /// `0⁰ = 0` in `w_ℓ(p)`.
    ZeroToTheZeroIsZero,
    /// `p(k)` is the colex-smallest preimage instead of the largest.
    ColexMinRepresentatives,
    /// `y_i = 2^i` instead of `2^{i−1}`.
    ShiftedBasis,
    /// Definition 3.10(b) with `u_{0,j,k}` instead of `u_{0,j,k+1}`.
    LinearWithoutShift,
    /// Definition 3.10(a) with `u_{i,j,k}` instead of `u_{i,j,k}²`.
    FrobeniusWithoutSquare,
    /// Definition 3.10(c) over the symmetrized form, `(i, j)` and `(j, i)`.
    SymmetrizedForms,
    /// Symmetry rows numbered colexicographically.
    ColexPairs,
    /// Normalization counting only the label `ℓ = 0`.
    NormalizationAtLabelZero,
    /// Degree row `t` reporting the coefficient of `X^{t−1}`.
    DegreeOffByOne,
    /// The moments `u_{i,j,k} = F_{i,j,p(k)}(ζ²)`.
    EvaluateAtZetaSquared,
}

impl Mutation {
    /// Every mutation.
    pub(crate) const ALL: [Self; 10] = [
        Self::ZeroToTheZeroIsZero,
        Self::ColexMinRepresentatives,
        Self::ShiftedBasis,
        Self::LinearWithoutShift,
        Self::FrobeniusWithoutSquare,
        Self::SymmetrizedForms,
        Self::ColexPairs,
        Self::NormalizationAtLabelZero,
        Self::DegreeOffByOne,
        Self::EvaluateAtZetaSquared,
    ];
}

/// The independent checker. See the module documentation.
#[derive(Clone, Debug)]
pub(crate) struct Checker {
    ext: Ext,
    forms: Vec<Form>,
    /// `n + 1`.
    m: usize,
    q: usize,
    a: usize,
    e: usize,
    labels: usize,
    /// `x^{−1}` for every `x ∈ K` (`0` for `0`).
    inverses: Vec<u32>,
    w_ind: usize,
    w_deg: usize,
    /// `𝒫`, digits least significant first, in `ι` order.
    admissible: Vec<Vec<usize>>,
    /// `ind(p_ι)` for every `ι`.
    exponents: Vec<usize>,
    /// `ι(p(k))` for `k ≤ W_ind`.
    representatives: Vec<usize>,
    /// `(ι, ι(p(ind p_ι)))` for the non-representatives, in `ι` order.
    others: Vec<(usize, usize)>,
    ranges: Vec<(Family, Range<usize>)>,
    mutation: Option<Mutation>,
    /// `w_ℓ(p_ι)` at `λ·|𝒫| + ι`, by [`Checker::weight`].
    weights: Vec<u32>,
}

impl Checker {
    /// The checker of the system of `forms` with these parameters.
    pub(crate) fn new(params: &GapParams, ext: Ext, forms: &[Form]) -> Self {
        Self::with_mutation(params, ext, forms, None)
    }

    /// The checker with a deliberate error.
    pub(crate) fn with_mutation(
        params: &GapParams,
        ext: Ext,
        forms: &[Form],
        mutation: Option<Mutation>,
    ) -> Self {
        // Only the five inputs are taken from `params`.
        let (n, q, c, d, r) = (
            params.vars(),
            params.field_order(),
            params.ext_degree() as usize,
            params.radix(),
            params.axes(),
        );
        let a = q.trailing_zeros() as usize;
        let e = a * c;
        let m = n + 1;
        let w_syn = n + 2;
        let kappa = (0..r).fold(1, |acc, _| acc * d);
        let w_ind = 2 * w_syn * (kappa - 1);
        let w_deg = 2 * r * w_syn * (d - 1) * (c - 1);
        let digits = 2 * w_syn * (d - 1) + 1;
        let labels = (0..r).fold(1, |acc, _| acc * q);

        let size = (0..r).fold(1, |acc, _| acc * digits);
        let admissible: Vec<Vec<usize>> = (0..size)
            .map(|iota| {
                let mut rest = iota;
                (0..r)
                    .map(|_| {
                        let digit = rest % digits;
                        rest /= digits;
                        digit
                    })
                    .collect()
            })
            .collect();
        let index = |p: &[usize]| p.iter().rev().fold(0, |acc, &digit| acc * d + digit);
        let colex = |x: &Vec<usize>, y: &Vec<usize>| x.iter().rev().cmp(y.iter().rev());
        let representatives: Vec<usize> = (0..=w_ind)
            .map(|k| {
                let preimages = (0..size).filter(|&iota| index(&admissible[iota]) == k);
                let chosen = if mutation == Some(Mutation::ColexMinRepresentatives) {
                    preimages.min_by(|&x, &y| colex(&admissible[x], &admissible[y]))
                } else {
                    preimages.max_by(|&x, &y| colex(&admissible[x], &admissible[y]))
                };
                chosen.expect("ind maps 𝒫 onto [0, W_ind]")
            })
            .collect();
        let exponents: Vec<usize> = admissible.iter().map(|p| index(p)).collect();
        let others: Vec<(usize, usize)> = (0..size)
            .map(|iota| (iota, representatives[exponents[iota]]))
            .filter(|&(iota, rep)| iota != rep)
            .collect();

        let high = q - 1 - w_deg;
        let counts = [
            (Family::Degree, m * m * size * high * a),
            (Family::Consistency, m * m * others.len() * e),
            (Family::Frobenius, m * m * (w_ind / 2 + 1) * e),
            (Family::Linear, m * w_ind * e),
            (Family::Forms, forms.len() * (w_ind + 1) * e),
            (Family::Symmetry, q * labels * m * (m - 1) / 2),
            (Family::Normalization, q),
        ];
        let mut start = 0;
        let ranges = counts
            .into_iter()
            .map(|(family, count)| {
                let range = start..start + count;
                start += count;
                (family, range)
            })
            .collect();
        let mut checker = Self {
            ext,
            forms: forms.to_vec(),
            m,
            q,
            a,
            e,
            labels,
            inverses: (0..ext.base().order()).map(|x| ext.base().inv(x)).collect(),
            w_ind,
            w_deg,
            admissible,
            exponents,
            representatives,
            others,
            ranges,
            mutation,
            weights: Vec::new(),
        };
        checker.weights = (0..labels)
            .flat_map(|lambda| (0..size).map(move |iota| (lambda, iota)))
            .map(|(lambda, iota)| checker.weight(lambda, &checker.admissible[iota]))
            .collect();
        checker
    }

    /// The number of rows.
    pub(crate) fn rows(&self) -> usize {
        self.ranges.last().map_or(0, |(_, range)| range.end)
    }

    /// The rows of each family.
    pub(crate) fn ranges(&self) -> &[(Family, Range<usize>)] {
        &self.ranges
    }

    /// `|𝒫|`.
    pub(crate) fn admissible(&self) -> usize {
        self.admissible.len()
    }

    /// The family of a row.
    pub(crate) fn family(&self, row: usize) -> Family {
        self.ranges
            .iter()
            .find(|(_, range)| range.contains(&row))
            .expect("row in range")
            .0
    }

    /// The families with at least one set row in `rows`.
    pub(crate) fn families(&self, rows: &BitVec) -> BTreeSet<Family> {
        rows.iter_ones().map(|row| self.family(row)).collect()
    }

    /// The target: 1 exactly on the normalization rows.
    pub(crate) fn target(&self) -> BitVec {
        let range = self.ranges[6].1.clone();
        BitVec::from_indices(self.rows(), range)
    }

    /// `w_ℓ(p) = Π_h ℓ_h^{p_h}` for the label index `λ`.
    fn weight(&self, lambda: usize, p: &[usize]) -> u32 {
        let k = self.ext.base();
        let mut rest = lambda;
        let mut w = 1;
        for &digit in p {
            let component = u32::try_from(rest % self.q).unwrap();
            rest /= self.q;
            let factor = if component == 0 && digit == 0 {
                u32::from(self.mutation != Some(Mutation::ZeroToTheZeroIsZero))
            } else {
                k.pow(component, digit as u64)
            };
            w = k.mul(w, factor);
        }
        w
    }

    /// The interpolant of `values` at the points `0, 1, …, q − 1` of `K`,
    /// by Newton's divided differences, as monomial coefficients.
    fn interpolate(&self, values: &[u32]) -> Vec<u32> {
        let k = self.ext.base();
        let n = values.len();
        let x = |t: usize| u32::try_from(t).unwrap();
        let mut c = values.to_vec();
        for j in 1..n {
            for i in (j..n).rev() {
                c[i] = k.mul(c[i] ^ c[i - 1], self.inverses[i ^ (i - j)]);
            }
        }
        // P = c_{n−1}; P ← P (X − x_i) + c_i for i = n − 2, …, 0, in
        // place from the top coefficient down.
        let mut poly = vec![0u32; n];
        poly[0] = c[n - 1];
        for i in (0..n - 1).rev() {
            for t in (1..n).rev() {
                poly[t] = poly[t - 1] ^ k.mul(x(i), poly[t]);
            }
            poly[0] = k.mul(x(i), poly[0]) ^ c[i];
        }
        poly
    }

    /// `F(ζ)` (or `F(ζ²)` under a mutation), by Horner's rule.
    fn at_zeta(&self, poly: &[u32]) -> u64 {
        let ext = self.ext;
        let mut point = ext.zeta();
        if self.mutation == Some(Mutation::EvaluateAtZetaSquared) {
            point = ext.square(point);
        }
        poly.iter().rev().fold(0, |acc, &coefficient| {
            ext.mul(acc, point) ^ u64::from(coefficient)
        })
    }

    /// The table whose 1-entries are the given columns (repeated columns
    /// cancel), as a set of entries `(s, λ, i, j)`, and its interpolants:
    /// `F_{i,j,p}(X)` for every nonzero one, and `F_{i,j,p}(ζ)` at
    /// `(i·m + j)·|𝒫| + ι` for all of them.
    fn interpolants(&self, columns: &[usize]) -> Interpolants {
        let (m, q, labels) = (self.m, self.q, self.labels);
        let size = self.admissible.len();
        let mut table: BTreeSet<(usize, usize, usize, usize)> = BTreeSet::new();
        for &column in columns {
            let j = column % m;
            let i = column / m % m;
            let lambda = column / (m * m) % labels;
            let s = column / (m * m * labels);
            assert!(s < q, "column {column} out of range");
            if !table.insert((s, lambda, i, j)) {
                table.remove(&(s, lambda, i, j));
            }
        }
        let mut by_entry: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        for &(s, lambda, i, j) in &table {
            by_entry.entry((i, j)).or_default().push((s, lambda));
        }
        let mut polys: BTreeMap<(usize, usize, usize), Vec<u32>> = BTreeMap::new();
        let mut values = vec![0u64; m * m * size];
        for (&(i, j), entries) in &by_entry {
            for iota in 0..size {
                let mut readouts = vec![0u32; q];
                for &(s, lambda) in entries {
                    readouts[s] ^= self.weights[lambda * size + iota];
                }
                if readouts.iter().all(|&f| f == 0) {
                    continue;
                }
                let poly = self.interpolate(&readouts);
                values[(i * m + j) * size + iota] = self.at_zeta(&poly);
                polys.insert((i, j, iota), poly);
            }
        }
        Interpolants {
            table,
            polys,
            values,
        }
    }

    /// Song's own index-fiber consistency, Definition 3.8(b) before paper
    /// App. A.1's change: `F_{i,j,p}(ζ) = F_{i,j,p′}(ζ)` for **every** two
    /// `p, p′ ∈ 𝒫` with `ind p = ind p′`, not only against the
    /// representative.
    pub(crate) fn original_consistency_holds(&self, columns: &[usize]) -> bool {
        let Interpolants { values, .. } = self.interpolants(columns);
        let size = self.admissible.len();
        (0..self.m * self.m).all(|entry| {
            let block = &values[entry * size..(entry + 1) * size];
            (0..size).all(|x| {
                (x + 1..size)
                    .filter(|&y| self.exponents[x] == self.exponents[y])
                    .all(|y| block[x] == block[y])
            })
        })
    }

    /// `A e` as the seven families predict it, for the table whose 1-entries
    /// are the given columns (repeated columns cancel).
    #[allow(clippy::too_many_lines)]
    pub(crate) fn check(&self, columns: &[usize]) -> BitVec {
        let (ext, m, q, labels) = (self.ext, self.m, self.q, self.labels);
        let (a, e) = (self.a, self.e);
        let size = self.admissible.len();
        let mutation = self.mutation;
        let Interpolants {
            table,
            polys,
            values,
        } = self.interpolants(columns);
        let value = |i: usize, j: usize, iota: usize| values[(i * m + j) * size + iota];
        let u = |i: usize, j: usize, k: usize| value(i, j, self.representatives[k]);

        let mut out = Writer {
            bits: BitVec::zeros(self.rows()),
            len: 0,
        };
        let push = |out: &mut Writer, value: u64, width: usize| out.push(value, width);
        // 3.8(a) Degree: [X^t] F_{i,j,p} for W_deg < t < q.
        for i in 0..m {
            for j in 0..m {
                for iota in 0..size {
                    let poly = polys.get(&(i, j, iota));
                    for t in self.w_deg + 1..q {
                        let t = if mutation == Some(Mutation::DegreeOffByOne) {
                            t - 1
                        } else {
                            t
                        };
                        push(&mut out, u64::from(poly.map_or(0, |p| p[t])), a);
                    }
                }
            }
        }
        // 3.8(b), App. A.1: F_{i,j,p}(ζ) = F_{i,j,p(ind p)}(ζ).
        for i in 0..m {
            for j in 0..m {
                for &(iota, rep) in &self.others {
                    push(&mut out, value(i, j, iota) ^ value(i, j, rep), e);
                }
            }
        }
        // 3.10(a) Frobenius: u_{i,j,2k} = u_{i,j,k}² for 2k ≤ W_ind.
        for i in 0..m {
            for j in 0..m {
                for k in (0..=self.w_ind).filter(|k| 2 * k <= self.w_ind) {
                    let square = if mutation == Some(Mutation::FrobeniusWithoutSquare) {
                        u(i, j, k)
                    } else {
                        ext.square(u(i, j, k))
                    };
                    push(&mut out, u(i, j, 2 * k) ^ square, e);
                }
            }
        }
        // 3.10(b) Linear combination: u_{0,j,k+1} = Σ_{i≥1} y_i u_{i,j,k}.
        let y = |i: usize| -> u64 {
            if mutation == Some(Mutation::ShiftedBasis) {
                1 << i
            } else {
                1 << (i - 1)
            }
        };
        for j in 0..m {
            for k in (0..=self.w_ind).filter(|&k| k < self.w_ind) {
                let rhs = (1..m).fold(0, |acc, i| acc ^ ext.mul(y(i), u(i, j, k)));
                let lhs = if mutation == Some(Mutation::LinearWithoutShift) {
                    u(0, j, k)
                } else {
                    u(0, j, k + 1)
                };
                push(&mut out, lhs ^ rhs, e);
            }
        }
        // 3.10(c) Forms: Σ_{(i,j) ∈ h} u_{i,j,k} = 0 for k ≤ W_ind.
        for form in &self.forms {
            for k in 0..=self.w_ind {
                let mut sum = 0;
                for &(i, j) in form.monomials() {
                    sum ^= u(i, j, k);
                    if mutation == Some(Mutation::SymmetrizedForms) && i != j {
                        sum ^= u(j, i, k);
                    }
                }
                push(&mut out, sum, e);
            }
        }
        // 3.11(a) Symmetry: T_{i,j,ℓ,s} + T_{j,i,ℓ,s} for i < j.
        for s in 0..q {
            for lambda in 0..labels {
                let mut pairs: Vec<(usize, usize)> = (0..m)
                    .flat_map(|i| (i + 1..m).map(move |j| (i, j)))
                    .collect();
                if mutation == Some(Mutation::ColexPairs) {
                    pairs.sort_by_key(|&(i, j)| (j, i));
                }
                for (i, j) in pairs {
                    let bit =
                        table.contains(&(s, lambda, i, j)) ^ table.contains(&(s, lambda, j, i));
                    out.push(u64::from(bit), 1);
                }
            }
        }
        // 3.11(b) Normalization: Σ_ℓ T_{0,0,ℓ,s}.
        for s in 0..q {
            let count = (0..labels)
                .filter(|&lambda| {
                    (mutation != Some(Mutation::NormalizationAtLabelZero) || lambda == 0)
                        && table.contains(&(s, lambda, 0, 0))
                })
                .count();
            out.push(u64::from(count % 2 == 1), 1);
        }
        assert_eq!(out.len, self.rows());
        out.bits
    }
}

/// Rows written in order: the next `width` rows get the bits of a value.
struct Writer {
    bits: BitVec,
    len: usize,
}

impl Writer {
    fn push(&mut self, value: u64, width: usize) {
        for beta in (0..width).filter(|&beta| (value >> beta) & 1 == 1) {
            self.bits.set(self.len + beta, true);
        }
        self.len += width;
    }
}

/// A table and its interpolants (see [`Checker::interpolants`]).
struct Interpolants {
    table: BTreeSet<(usize, usize, usize, usize)>,
    polys: BTreeMap<(usize, usize, usize), Vec<u32>>,
    values: Vec<u64>,
}
