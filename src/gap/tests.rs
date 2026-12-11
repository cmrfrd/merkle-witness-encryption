//! Tests of the gap system: the layout against the planning prototype, the
//! matrix against the independent [`Checker`], completeness, the solution
//! spaces of small instances, and decoding.
//!
//! The fixtures, given as `(n, q, c, d, r)` and built once per test binary:
//!
//! | Name | Parameters | Forms |
//! |---|---|---|
//! | toy | [`GapParams::toy`], `(4, 16, 1, 8, 1)` | the identity circuit's |
//! | gap | [`GapParams::toy_with_gap`], `(4, 16, 1, 32, 1)` | the identity circuit's |
//! | S1 | `(4, 16, 2, 2, 1)`: `c = 2` | the identity circuit's |
//! | S2 | `(2, 4, 1, 2, 2)`: `r = 2` | `x₁x₂ = 0`, `x₁ = 1` |
//! | S3 | `(1, 16, 2, 2, 2)`: `c = r = 2` | `x₁ = 1` |
//! | S4 | `(3, 8, 1, 4, 1)` | `x₁x₂ = 0` |
//! | S5 | `(5, 16, 2, 2, 1)`: `c = 2`, `n > a` | `x₁x₂ = 0`, `x₅ = 1` |
//!
//! S1–S5 drop Song's soundness hypotheses ([`GapParams::relaxed`]) to
//! exercise `E ≠ K`, consistency rows and nontrivial Frobenius rows, which
//! the Song-valid toys (`c = r = 1`) never reach. In S1 and S3 every
//! encoding lies in `K` (`n ≤ a`), so their axis polynomials are constants;
//! every root of S5 has `x₅ = 1`, so `enc(x) ∉ K`, the axis polynomial has
//! degree 1, and the honest interpolants reach the degree budget
//! `W_deg = 14` exactly.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use std::sync::OnceLock;

use rand_chacha::ChaCha8Rng;
use rand_core::{Rng, SeedableRng};

use super::checker::{Checker, Mutation};
use super::field::{Ext, Gf2a};
use super::system::{self, Family, System};
use super::*;
use crate::circuit::{Gate, TruthTable, Wire};
use crate::gf2::{BitVec, Matrix, SparseMatrix, XorBasis};

// ---------------------------------------------------------------------------
// Statements and fixtures.

/// `x₁x₂ = 0`.
fn x1_times_x2() -> Form {
    Form::new(&[(1, 2)])
}

/// `x₁ = 1`, homogenized: `z₀² + z₀z₁`.
fn x1_is_one() -> Form {
    Form::new(&[(0, 0), (0, 1)])
}

/// `x₁ = 0`: `z₁² = x₁`.
fn x1_is_zero() -> Form {
    Form::new(&[(1, 1)])
}

/// `x₅ = 1`: `z₀² + z₀z₅`.
fn x5_is_one() -> Form {
    Form::new(&[(0, 0), (0, 5)])
}

fn circuit(inputs: usize, gates: &[(TruthTable, usize, usize)], out: usize) -> Circuit {
    let gates = gates
        .iter()
        .map(|&(table, a, b)| Gate {
            table,
            a: Wire::new(a),
            b: Wire::new(b),
        })
        .collect();
    Circuit::new(inputs, gates, Wire::new(out)).unwrap()
}

/// The identity circuit `x₀`.
fn id() -> Circuit {
    circuit(1, &[], 0)
}

/// The forms of the identity circuit in `n` variables.
fn id_system(vars: usize) -> QuadraticSystem {
    Encoding::new(&id()).system(vars).unwrap()
}

fn system(vars: usize, forms: &[Form]) -> QuadraticSystem {
    QuadraticSystem::new(vars, forms.to_vec()).unwrap()
}

/// Every `x ∈ 𝔽₂^n`, `x_1` first.
fn all_x(n: usize) -> impl Iterator<Item = Vec<bool>> {
    (0u32..1 << n).map(move |bits| (0..n).map(|j| bits >> j & 1 == 1).collect())
}

/// The symmetric difference of column sets, sorted.
fn xor_tables<'a>(tables: impl IntoIterator<Item = &'a [usize]>) -> Vec<usize> {
    let mut set = BTreeSet::new();
    for table in tables {
        for &c in table {
            if !set.insert(c) {
                set.remove(&c);
            }
        }
    }
    set.into_iter().collect()
}

/// A built instance with its checker.
struct Fixture {
    name: &'static str,
    gap: QuadraticGapReduction,
    system: QuadraticSystem,
    instance: SyndromeInstance<GapMatrix>,
    checker: Checker,
    /// The explicit form of the matrix, built on first use.
    sparse: OnceLock<SparseMatrix>,
}

impl Fixture {
    fn new(name: &'static str, params: GapParams, system: QuadraticSystem) -> Self {
        let gap = QuadraticGapReduction::new(params).unwrap();
        let instance = gap.reduce(&system).unwrap().into_owned();
        let checker = Checker::new(&params, gap.field, system.forms());
        assert_eq!(checker.rows(), instance.rows(), "{name}: layouts disagree");
        Self {
            name,
            gap,
            system,
            instance,
            checker,
            sparse: OnceLock::new(),
        }
    }

    fn params(&self) -> GapParams {
        self.gap.params
    }

    /// [`GapMatrix::to_sparse`], once per fixture.
    fn sparse(&self) -> &SparseMatrix {
        self.sparse
            .get_or_init(|| self.instance.matrix().to_sparse())
    }

    /// The table `T_{ℓ_x(s), s} = z zᵀ` of any `x`, a root or not.
    fn honest(&self, x: &[bool]) -> Vec<usize> {
        system::honest_columns(&self.gap.params, self.gap.field, x)
    }

    /// `A e`.
    fn syndrome(&self, columns: &[usize]) -> BitVec {
        self.instance.matrix().sum_columns(columns)
    }

    /// The rows where `A e ≠ s`.
    fn violated(&self, columns: &[usize]) -> BitVec {
        let mut v = self.syndrome(columns);
        v ^= self.instance.target();
        v
    }

    /// The roots of the forms.
    fn roots(&self) -> Vec<Vec<bool>> {
        all_x(self.params().vars())
            .filter(|x| self.system.is_root(x))
            .collect()
    }
}

fn toy() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| Fixture::new("toy", GapParams::toy(), id_system(4)))
}

fn gap() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| Fixture::new("gap", GapParams::toy_with_gap(), id_system(4)))
}

fn s1() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        Fixture::new(
            "S1",
            GapParams::relaxed(4, 4, 2, 1, 1).unwrap(),
            id_system(4),
        )
    })
}

fn s2() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        let forms = [x1_times_x2(), x1_is_one()];
        Fixture::new(
            "S2",
            GapParams::relaxed(2, 2, 1, 1, 2).unwrap(),
            system(2, &forms),
        )
    })
}

fn s3() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        let forms = [x1_is_one()];
        Fixture::new(
            "S3",
            GapParams::relaxed(1, 4, 2, 1, 2).unwrap(),
            system(1, &forms),
        )
    })
}

fn s4() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        let forms = [x1_times_x2()];
        Fixture::new(
            "S4",
            GapParams::relaxed(3, 3, 1, 2, 1).unwrap(),
            system(3, &forms),
        )
    })
}

fn s5() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        let forms = [x1_times_x2(), x5_is_one()];
        Fixture::new(
            "S5",
            GapParams::relaxed(5, 4, 2, 1, 1).unwrap(),
            system(5, &forms),
        )
    })
}

fn fixtures() -> [&'static Fixture; 7] {
    [toy(), gap(), s1(), s2(), s3(), s4(), s5()]
}

/// The rows of each family, in order.
fn family_counts(layout: &system::Layout) -> Vec<usize> {
    Family::ALL
        .iter()
        .map(|&f| layout.bases[f as usize + 1] - layout.bases[f as usize])
        .collect()
}

// ---------------------------------------------------------------------------
// Layout.

/// Lemma 3.12's system has exactly the rows and nonzero entries the
/// planning prototype computed, family by family, and the checker's
/// independent layout agrees.
#[test]
fn paper_song_lemma_3_12_layout_known_answers() {
    let expected: [(&Fixture, [usize; 7], usize); 6] = [
        (
            toy(),
            [127_500, 0, 4_300, 1_680, 1_360, 2_560, 16],
            15_296_542,
        ),
        (
            gap(),
            [559_500, 0, 18_700, 7_440, 5_968, 2_560, 16],
            67_085_998,
        ),
        (s1(), [3_900, 0, 1_400, 480, 416, 2_560, 16], 1_091_544),
        (s2(), [4_374, 1_008, 234, 144, 100, 192, 4], 102_160),
        (s3(), [2_352, 960, 320, 288, 152, 4_096, 16], 8_406_556),
        (s4(), [10_416, 0, 768, 360, 93, 384, 8], 302_252),
    ];
    for (fx, counts, nonzeros) in expected {
        let params = fx.params();
        let layout = *System::new(&params, fx.gap.field, &fx.system)
            .unwrap()
            .layout();
        assert_eq!(family_counts(&layout), counts, "{}", fx.name);
        assert_eq!(fx.instance.rows(), counts.iter().sum::<usize>());
        assert_eq!(fx.instance.columns(), params.columns());
        assert_eq!(fx.instance.matrix().nonzeros(), nonzeros, "{}", fx.name);
        assert_eq!(fx.instance.target().weight(), params.field_order());
        for (f, (family, range)) in fx.checker.ranges().iter().enumerate() {
            assert_eq!(*family, Family::ALL[f]);
            assert_eq!(
                (range.start, range.end),
                (layout.bases[f], layout.bases[f + 1])
            );
            if !range.is_empty() {
                assert_eq!(layout.family(range.start), *family);
                assert_eq!(layout.family(range.end - 1), *family);
            }
        }
        assert_eq!(fx.checker.admissible(), params.admissible());
    }
    // The toy with {x₁ = 1, x₂ = x₁, x₃ = 0}.
    let instance = &toy3().instance;
    assert_eq!(instance.rows(), 137_076);
    assert_eq!(instance.matrix().nonzeros(), 15_281_236);
}

/// `A e` equals the checker's prediction on every fixture: the target
/// itself, honest tables of every `x` (roots or not), random sparse tables,
/// tables concentrated in a few `(ℓ, s)` blocks, and honest tables with one
/// entry flipped.
#[test]
fn paper_song_lemma_3_12_matrix_matches_checker() {
    for fx in fixtures() {
        let params = fx.params();
        assert_eq!(&fx.checker.target(), fx.instance.target(), "{}", fx.name);
        assert_eq!(fx.checker.check(&[]), BitVec::zeros(fx.instance.rows()));
        for x in all_x(params.vars()) {
            let table = fx.honest(&x);
            assert_eq!(
                fx.syndrome(&table),
                fx.checker.check(&table),
                "{}: {x:?}",
                fx.name
            );
        }

        let mut rng = ChaCha8Rng::seed_from_u64(0x5eed);
        let m = params.vars() + 1;
        let block = m * m;
        let columns = params.columns() as u64;
        let blocks = columns / block as u64;
        for round in 0..40 {
            let mut set = BTreeSet::new();
            let count = 1 + rng.next_u64() % 40;
            if round % 2 == 0 {
                for _ in 0..count {
                    set.insert(usize::try_from(rng.next_u64() % columns).unwrap());
                }
            } else {
                for _ in 0..=rng.next_u64() % 3 {
                    let base = usize::try_from(rng.next_u64() % blocks).unwrap() * block;
                    for _ in 0..count {
                        set.insert(base + usize::try_from(rng.next_u64() % block as u64).unwrap());
                    }
                }
            }
            let e: Vec<usize> = set.into_iter().collect();
            assert_eq!(
                fx.syndrome(&e),
                fx.checker.check(&e),
                "{}: round {round}",
                fx.name
            );
            // Lemma 3.12: every family is additive in the table.
            if round % 4 == 0 {
                let (half, rest) = e.split_at(e.len() / 2);
                let mut sum = fx.checker.check(half);
                sum ^= &fx.checker.check(rest);
                assert_eq!(fx.checker.check(&e), sum, "{}: additive", fx.name);
            }
        }

        let x = fx.roots()[0].clone();
        let honest = fx.honest(&x);
        let step = params.columns() / 23 + 1;
        for column in (0..params.columns())
            .step_by(step)
            .chain([honest[0], honest[3]])
        {
            let e = xor_tables([honest.as_slice(), &[column]]);
            assert_eq!(
                fx.syndrome(&e),
                fx.checker.check(&e),
                "{}: flip {column}",
                fx.name
            );
        }
    }
}

/// The smallest Song-valid instance with `c = 2`, `(n, q, c, d, r) =
/// (4, 256, 2, 8, 1)`, has about `2·10¹¹` nonzero entries and is refused.
/// Its columns still match the checker one by one.
#[test]
fn paper_song_lemma_3_12_columns_match_checker_at_c2() {
    let params = GapParams::new(4, 8, 2, 3, 1).unwrap();
    let gap = QuadraticGapReduction::new(params).unwrap();
    let statement = id_system(4);
    assert_eq!(gap.reduce(&statement), Err(Error::InvalidParameters));
    assert_eq!(
        System::new(&params, gap.field, &statement).err(),
        Some(Error::InvalidParameters)
    );
    let system = System::unbounded(&params, gap.field, &statement).unwrap();
    let rows = system.layout().rows();
    assert_eq!(
        family_counts(system.layout()),
        [2_907_000, 0, 17_200, 6_720, 5_440, 655_360, 256]
    );
    let checker = Checker::new(&params, gap.field, statement.forms());
    assert_eq!(checker.rows(), rows);
    let m = 5;
    let column = |s: usize, lambda: usize, i: usize, j: usize| ((s * 256 + lambda) * m + i) * m + j;
    for c in [
        column(0, 0, 0, 0),
        column(1, 7, 0, 1),
        column(200, 3, 1, 2),
        column(255, 255, 4, 4),
        column(17, 0, 3, 4),
        column(99, 128, 2, 0),
    ] {
        let rows_of = system.column_rows(c);
        assert!(rows_of.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(
            BitVec::from_indices(rows, rows_of),
            checker.check(&[c]),
            "column {c}"
        );
    }
}

/// With `c = 1` and `r = 1` the Frobenius conditions hold identically:
/// `μ_{2k} + μ_k² = [s = 0](ℓ^{2k} + (ℓ^k)²) = 0`. No column has an entry in
/// those rows, which is why S1–S3 exist.
#[test]
fn frobenius_rows_vanish_when_c_and_r_are_one() {
    for fx in [toy(), gap(), s4()] {
        let layout = *System::new(&fx.params(), fx.gap.field, &fx.system)
            .unwrap()
            .layout();
        let range = layout.base(Family::Frobenius)..layout.base(Family::Linear);
        assert!(!range.is_empty());
        let a = fx.instance.matrix();
        for c in 0..a.cols() {
            assert!(
                a.column_rows(c)
                    .iter()
                    .all(|&r| !range.contains(&(r as usize))),
                "{}: column {c}",
                fx.name
            );
        }
    }
    let a = s1().instance.matrix();
    let layout = *System::new(&s1().params(), s1().gap.field, &s1().system)
        .unwrap()
        .layout();
    let range = layout.base(Family::Frobenius)..layout.base(Family::Linear);
    assert!((0..a.cols()).any(|c| {
        a.column_rows(c)
            .iter()
            .any(|&r| range.contains(&(r as usize)))
    }));
}

// ---------------------------------------------------------------------------
// Completeness.

/// Song Lemmas 3.3 and 3.4, exhaustively over small fields: the axis
/// polynomial `P_{x,h}` has degree below `c`, `P_{x,h}(ζ) = ξ^{d^h}`, it is
/// the only polynomial of degree below `c` with that value at `ζ`, the
/// coefficients are `𝔽₂`-linear in `ξ`, and
/// `Π_h P_{x,h}(ζ)^{p_h} = ξ^{ind p}`.
#[test]
fn paper_song_lemma_3_3_and_3_4_axis_polynomials() {
    for (a, c) in [(3, 1), (4, 1), (2, 2), (3, 2), (2, 3)] {
        let ext = Ext::new(Gf2a::new(a).unwrap(), c).unwrap();
        let size = 1u64 << ext.bits();
        for b in 1..=2u32 {
            let d = 1usize << b;
            let r = 3;
            let horner = |poly: &[u32]| {
                poly.iter().rev().fold(0, |acc, &coefficient| {
                    ext.mul(acc, ext.zeta()) ^ u64::from(coefficient)
                })
            };
            // Every polynomial of degree below c, by its value at ζ.
            let q = u64::from(ext.base().order());
            let all: Vec<(Vec<u32>, u64)> = (0..q.pow(c))
                .map(|code| {
                    let poly: Vec<u32> = (0..c)
                        .map(|j| u32::try_from(code / q.pow(j) % q).unwrap())
                        .collect();
                    let value = horner(&poly);
                    (poly, value)
                })
                .collect();
            for xi in 0..size {
                let polys = system::axis_polynomials(ext, xi, b, r);
                for poly in &polys {
                    let value = horner(poly);
                    let same: Vec<&Vec<u32>> = all
                        .iter()
                        .filter(|(_, v)| *v == value)
                        .map(|(p, _)| p)
                        .collect();
                    assert_eq!(same, [poly], "Lemma 3.3: unique");
                }
                for (h, poly) in polys.iter().enumerate() {
                    assert_eq!(poly.len(), c as usize, "deg P < c");
                    assert_eq!(
                        horner(poly),
                        ext.pow(xi, 1 << (b as usize * h)),
                        "ξ^{{d^h}}"
                    );
                }
                let other = xi.wrapping_mul(0x9e37) % size;
                let sum = system::axis_polynomials(ext, xi ^ other, b, r);
                let parts = system::axis_polynomials(ext, other, b, r);
                for h in 0..r {
                    let added: Vec<u32> =
                        polys[h].iter().zip(&parts[h]).map(|(x, y)| x ^ y).collect();
                    assert_eq!(sum[h], added, "𝔽₂-linear");
                }
                for p in [[0, 0, 0], [1, 2, 3], [5, 0, 1], [2, 2, 2]] {
                    let product = (0..r).fold(1, |acc, h| {
                        ext.mul(acc, ext.pow(horner(&polys[h]), p[h] as u64))
                    });
                    let exponent = ind(d, &p).unwrap() as u64;
                    assert_eq!(product, ext.pow(xi, exponent), "Lemma 3.4");
                }
            }
        }
    }
}

/// Song Lemma 3.13: for every `x`, `Support` is `Some` iff `z = (1, x)` is
/// a root of every form, and then it is a solution of weight
/// `q·wt(z)² ≤ R₁`. Systems at the toy other than the fixture's are checked
/// with the checker, without building their matrices.
#[test]
fn paper_song_lemma_3_13_completeness() {
    for fx in fixtures() {
        let params = fx.params();
        let mut roots = 0;
        for x in all_x(params.vars()) {
            match fx.gap.support(&fx.system, &x) {
                Some(support) => {
                    roots += 1;
                    assert!(fx.system.is_root(&x));
                    assert!(fx.instance.is_solution(&support), "{}: {x:?}", fx.name);
                    let wt = 1 + x.iter().filter(|&&bit| bit).count();
                    assert_eq!(support.len(), params.field_order() * wt * wt);
                    assert!(support.len() <= fx.gap.completeness_bound(&fx.system));
                }
                None => assert!(!fx.system.is_root(&x)),
            }
        }
        assert!(roots > 0, "{}", fx.name);
        assert_eq!(
            fx.gap.support(&fx.system, &[true; 7][..=params.vars()]),
            None
        );
    }
    let gap = &toy().gap;
    for forms in [
        vec![x1_times_x2()],
        vec![
            x1_is_one(),
            Form::new(&[(0, 1), (0, 2)]),
            Form::new(&[(3, 3)]),
        ],
        vec![x1_is_one(), x1_is_zero()],
    ] {
        let statement = system(4, &forms);
        let checker = Checker::new(&gap.params, gap.field, &forms);
        for x in all_x(4) {
            if let Some(support) = gap.support(&statement, &x) {
                assert_eq!(checker.check(&support), checker.target());
            }
        }
    }
    assert_eq!(gap.support(&id_system(5), &[true; 5]), None, "wrong n");

    // S5's honest tables use axis polynomials of degree 1, whose
    // interpolants reach the degree budget.
    let fx = s5();
    assert_eq!((fx.params().w_deg(), fx.params().digits() - 1), (14, 14));
    for x in fx.roots() {
        let polys = system::axis_polynomials(fx.gap.field, system::encode(&x), 1, 1);
        assert_ne!(polys[0][1], 0, "deg P_{{x,0}} = 1 for {x:?}");
    }
}

/// Lemma 3.13 for a circuit with a gate: `NOT x₀` encodes to 12
/// coordinates, so `(n, q, c, d, r) = (12, 64, 2, 2, 1)`, with
/// `M = 692,224`. The checker, without building the matrix, confirms that
/// the honest table of the witness satisfies all seven families, and that
/// the honest-shaped table of the non-witness violates only the forms.
#[test]
fn paper_song_lemma_3_13_completeness_one_gate_checker_only() {
    let params = GapParams::relaxed(12, 6, 2, 1, 1).unwrap();
    assert_eq!(params.columns(), 692_224);
    let gap = GapReduction::new(params).unwrap();
    let not = circuit(1, &[(TruthTable::NOT_A, 0, 0)], 1);
    let encoding = Encoding::new(&not);
    assert_eq!(encoding.coordinates(), 12);
    let checker = Checker::new(&params, gap.inner.field, encoding.forms());
    let support = gap.support(&not, &[false]).unwrap();
    assert_eq!(checker.check(&support), checker.target());
    assert_eq!(gap.decode(&not, &support), Some(vec![false]));
    assert_eq!(gap.support(&not, &[true]), None);
    let z = encoding.assignment(&[true]).unwrap();
    let table = system::honest_columns(&params, gap.inner.field, &z[1..]);
    let mut violated = checker.check(&table);
    violated ^= &checker.target();
    assert_eq!(checker.families(&violated), BTreeSet::from([Family::Forms]));
}

/// An honest-shaped table `T_{ℓ_x(s), s} = z zᵀ` satisfies every family but
/// the forms for every `x`, and violates the forms exactly when some form
/// does not vanish at `z`.
#[test]
fn honest_shaped_tables_violate_only_the_forms_family() {
    for fx in fixtures() {
        for x in all_x(fx.params().vars()) {
            let families = fx.checker.families(&fx.violated(&fx.honest(&x)));
            if fx.system.is_root(&x) {
                assert!(families.is_empty(), "{}: {x:?}", fx.name);
            } else {
                assert_eq!(
                    families,
                    BTreeSet::from([Family::Forms]),
                    "{}: {x:?}",
                    fx.name
                );
            }
        }
    }
}

/// Flipping one entry of an honest table always breaks the degree family
/// (the readout of `p = 0` gains `ℓ_s(X)`, of degree `q − 1 > W_deg`),
/// breaks symmetry iff the entry is off the diagonal, and breaks
/// normalization iff it is a `(0, 0)` entry.
#[test]
fn single_entry_flips_break_the_expected_families() {
    for fx in [toy(), s1(), s2()] {
        let params = fx.params();
        let honest = fx.honest(&fx.roots()[0]);
        let m = params.vars() + 1;
        let step = params.columns() / 97 + 1;
        for column in (0..params.columns())
            .step_by(step)
            .chain(honest.iter().copied().take(5))
        {
            let e = xor_tables([honest.as_slice(), &[column]]);
            let families = fx.checker.families(&fx.violated(&e));
            let (i, j) = (column / m % m, column % m);
            assert!(
                families.contains(&Family::Degree),
                "{}: column {column}",
                fx.name
            );
            assert_eq!(families.contains(&Family::Symmetry), i != j);
            assert_eq!(families.contains(&Family::Normalization), i == 0 && j == 0);
        }
    }
}

// ---------------------------------------------------------------------------
// Soundness and decoding.

/// The solution set of `(A, s)` as a particular solution and a kernel
/// basis, by Gaussian elimination over the columns; `None` if inconsistent.
fn solution_space(instance: &SyndromeInstance<GapMatrix>) -> Option<(Vec<usize>, Vec<Vec<usize>>)> {
    let a = instance.matrix();
    let mut basis = XorBasis::new(a.rows());
    let mut kernel = Vec::new();
    for c in 0..a.cols() {
        let column = a.column(c);
        if let Some(mut combination) = basis.representation(&column) {
            combination.push(c);
            kernel.push(combination);
        }
        basis.insert(&column);
    }
    basis
        .representation(instance.target())
        .map(|particular| (particular, kernel))
}

/// Every element of an affine space given by a point and a basis.
fn enumerate(particular: &[usize], kernel: &[Vec<usize>]) -> Vec<Vec<usize>> {
    assert!(kernel.len() <= 12, "too many solutions to enumerate");
    (0u32..1 << kernel.len())
        .map(|mask| {
            let chosen = kernel
                .iter()
                .enumerate()
                .filter(|&(t, _)| mask >> t & 1 == 1)
                .map(|(_, v)| v.as_slice());
            xor_tables(core::iter::once(particular).chain(chosen))
        })
        .collect()
}

/// Song Lemma 6.2 on complete solution spaces. On S2 and S4 every solution
/// of `x₁x₂ = 0` is listed: S4 has 32, of least weight 8, and S2 has 4, of
/// weights 4, 16, 16 and 36, all XORs of honest tables. Every solution
/// lighter than `R₀` decodes to a root, and the unsatisfiable
/// `x₁ = 1 ∧ x₁ = 0` has no solution at all.
///
/// Paper App. A.1's change does not change the solutions: every solution of
/// the system with consistency against representatives only also satisfies
/// Song's original condition, which compares every two multi-indices with
/// the same exponent (S2 has `r = 2`, so the two differ).
#[test]
fn paper_song_lemma_6_2_exhaustive_solution_spaces() {
    let s4_params = GapParams::relaxed(3, 3, 1, 2, 1).unwrap();
    let s2_params = GapParams::relaxed(2, 2, 1, 1, 2).unwrap();
    let cases = [
        (s4_params, vec![x1_times_x2()], Some(32)),
        (s2_params, vec![x1_times_x2()], Some(4)),
        (s4_params, vec![x1_is_one(), x1_is_zero()], None),
        (s2_params, vec![x1_is_one(), x1_is_zero()], None),
    ];
    let mut weights_s2 = Vec::new();
    for (params, forms, count) in cases {
        let gap = QuadraticGapReduction::new(params).unwrap();
        let statement = system(params.vars(), &forms);
        let instance = gap.reduce(&statement).unwrap();
        let checker = Checker::new(&params, gap.field, &forms);
        let space = solution_space(&instance);
        assert_eq!(space.as_ref().map(|(_, k)| 1usize << k.len()), count);
        let Some((particular, kernel)) = space else {
            continue;
        };
        let satisfiable = all_x(params.vars()).any(|x| statement.is_root(&x));
        let solutions = enumerate(&particular, &kernel);
        let mut weights: Vec<usize> = solutions.iter().map(Vec::len).collect();
        weights.sort_unstable();
        if params.axes() == 2 {
            weights_s2.clone_from(&weights);
        } else {
            assert_eq!(weights[0], 8);
        }
        for e in &solutions {
            assert!(instance.is_solution(e));
            assert!(checker.original_consistency_holds(e), "App. A.1");
            if e.len() < params.soundness_bound() {
                assert!(satisfiable, "Lemma 6.2");
                let x = gap.decode(&statement, e).expect("light solutions decode");
                assert!(statement.is_root(&x));
            }
        }
        // The solutions are the odd XORs of honest tables.
        let honest: Vec<Vec<usize>> = all_x(params.vars())
            .filter(|x| statement.is_root(x))
            .map(|x| gap.support(&statement, &x).unwrap())
            .collect();
        for table in &honest {
            assert!(solutions.contains(table));
        }
    }
    assert_eq!(weights_s2, [4, 16, 16, 36]);
    // The check is not vacuous: one (0, 0) entry at s = 0 and ℓ = (1, 0)
    // gives F_{(2,0)}(ζ) = 1 ≠ 0 = F_{(0,1)}(ζ), with ind = 2 for both.
    assert!(!s2().checker.original_consistency_holds(&[9]));
}

/// Paper App. A.2 on honest tables: the moments are `ξ^j` for
/// `ξ = enc(x)`, the only candidate is `ξ`, and decoding returns `x`.
#[test]
fn paper_app_a2_decodes_honest_tables() {
    for fx in fixtures() {
        for x in fx.roots() {
            let support = fx.gap.support(&fx.system, &x).unwrap();
            let xi = system::encode(&x);
            let ext = fx.gap.field;
            let moments = decode::moments(&fx.params(), ext, &support).unwrap();
            let powers: Vec<u64> = (0..moments.len()).map(|j| ext.pow(xi, j as u64)).collect();
            assert_eq!(moments, powers, "{}: {x:?}", fx.name);
            assert_eq!(
                decode::candidates(&fx.params(), ext, &support),
                Some(vec![xi])
            );
            assert_eq!(fx.gap.decode(&fx.system, &support), Some(x));
        }
    }
}

/// Paper App. A.2 with `|Ξ| = 3`: at the toy, the XOR of the honest tables
/// of three roots of `x₁x₂ = 0` is a solution, its moments are
/// `Σ_{ξ∈Ξ} ξ^j`, Berlekamp–Massey finds `L = 3`, and the roots are exactly
/// the three encodings.
#[test]
fn paper_app_a2_decodes_sums_of_three_honest_tables() {
    let gap = &toy().gap;
    let forms = [x1_times_x2()];
    let statement = system(4, &forms);
    let checker = Checker::new(&gap.params, gap.field, &forms);
    let roots: Vec<Vec<bool>> = all_x(4).filter(|x| statement.is_root(x)).collect();
    assert_eq!(roots.len(), 12);
    for chosen in [[0, 1, 2], [3, 7, 11], [0, 5, 10]] {
        let xs: Vec<&Vec<bool>> = chosen.iter().map(|&t| &roots[t]).collect();
        let tables: Vec<Vec<usize>> = xs
            .iter()
            .map(|x| gap.support(&statement, x).unwrap())
            .collect();
        let e = xor_tables(tables.iter().map(Vec::as_slice));
        assert_eq!(checker.check(&e), checker.target(), "the XOR is a solution");
        let mut expected: Vec<u64> = xs.iter().map(|x| system::encode(x)).collect();
        expected.sort_unstable();
        let moments = decode::moments(&gap.params, gap.field, &e).unwrap();
        for (j, &moment) in moments.iter().enumerate() {
            let sum = expected
                .iter()
                .fold(0, |acc, &xi| acc ^ gap.field.pow(xi, j as u64));
            assert_eq!(moment, sum);
        }
        assert_eq!(gap.field.berlekamp_massey(&moments).0, 3);
        assert_eq!(
            decode::candidates(&gap.params, gap.field, &e),
            Some(expected)
        );
        let witness = gap.decode(&statement, &e).unwrap();
        assert!(xs.contains(&&witness));
    }
}

/// Paper App. A.2 step 2 defines the annihilator as the least-degree monic
/// `P`, `deg P < κ`, with `Σ_i c_i m_{j+i} = 0` for `0 ≤ j < κ − 1`. On
/// every solution of S4 (`κ = 4`, `E = 𝔽₈`) whose window has at most
/// `κ − 1` atoms, Berlekamp–Massey's reversed connection polynomial is that
/// `P`, found by brute force over all monic polynomials of degree at most 3,
/// and it is `Π_{ξ∈Ξ} (X − ξ)`.
#[test]
fn paper_app_a2_berlekamp_massey_is_the_least_window_annihilator() {
    let fx = s4();
    let (params, ext) = (fx.params(), fx.gap.field);
    let kappa = params.kappa();
    let (particular, kernel) = solution_space(&fx.instance).unwrap();
    let solutions = enumerate(&particular, &kernel);
    let honest: Vec<(u64, Vec<usize>)> = fx
        .roots()
        .iter()
        .map(|x| (system::encode(x), fx.honest(x)))
        .collect();
    let mut checked = 0;
    for e in &solutions {
        let moments = decode::moments(&params, ext, e).unwrap();
        // Ξ: the encodings whose honest tables XOR to e (odd subsets).
        let xis: Vec<u64> = (1u32..1 << honest.len())
            .find(|mask| {
                let chosen = honest
                    .iter()
                    .enumerate()
                    .filter(|&(t, _)| mask >> t & 1 == 1)
                    .map(|(_, (_, table))| table.as_slice());
                &xor_tables(chosen) == e
            })
            .map(|mask| {
                honest
                    .iter()
                    .enumerate()
                    .filter(|&(t, _)| mask >> t & 1 == 1)
                    .map(|(_, &(xi, _))| xi)
                    .collect()
            })
            .unwrap();
        if xis.len() >= kappa {
            continue;
        }
        let window = |p: &[u64]| {
            (0..kappa - 1).all(|j| {
                p.iter()
                    .enumerate()
                    .fold(0, |acc, (i, &c)| acc ^ ext.mul(c, moments[j + i]))
                    == 0
            })
        };
        let size = 1u64 << ext.bits();
        let least = (0..kappa).find_map(|t| {
            (0..size.pow(u32::try_from(t).unwrap())).find_map(|code| {
                let p: Vec<u64> = (0..t)
                    .map(|i| code / size.pow(u32::try_from(i).unwrap()) % size)
                    .chain([1])
                    .collect();
                window(&p).then_some(p)
            })
        });
        let product = xis
            .iter()
            .fold(vec![1u64], |acc, &xi| ext.poly_mul(&acc, &[xi, 1]));
        let (length, connection) = ext.berlekamp_massey(&moments);
        let reversed: Vec<u64> = connection.into_iter().rev().collect();
        assert_eq!(length, xis.len());
        assert_eq!(least.as_ref(), Some(&reversed));
        assert_eq!(reversed, product);
        checked += 1;
    }
    assert_eq!(checked, 6 + 20, "one or three atoms");
}

/// Malformed solutions, tables without `(0, 0)` entries, wrong statements
/// and random tables never yield an invalid witness, and nothing decodes
/// for the unsatisfiable `x₁ = 1 ∧ x₁ = 0`.
#[test]
fn decoding_rejects_malformed_and_garbage_solutions() {
    let fx = toy();
    let gap = &fx.gap;
    let columns = fx.params().columns();
    let honest = fx.honest(&fx.roots()[0]);
    assert!(gap.decode(&fx.system, &honest).is_some());
    assert_eq!(gap.decode(&fx.system, &[]), None);
    let mut reversed = honest.clone();
    reversed.reverse();
    assert_eq!(gap.decode(&fx.system, &reversed), None);
    assert_eq!(gap.decode(&fx.system, &[columns]), None);
    assert_eq!(gap.decode(&fx.system, &[3, 3]), None);
    let off_origin: Vec<usize> = honest.iter().copied().filter(|c| c % 25 != 0).collect();
    assert_eq!(gap.decode(&fx.system, &off_origin), None);
    assert_eq!(gap.decode(&id_system(5), &honest), None, "wrong n");

    let unsat = system(4, &[x1_is_one(), x1_is_zero()]);
    for x in all_x(4) {
        assert_eq!(gap.decode(&unsat, &fx.honest(&x)), None);
    }
    let mut rng = ChaCha8Rng::seed_from_u64(0x00de_c0de);
    for _ in 0..300 {
        let count = 1 + rng.next_u64() % 64;
        let set: BTreeSet<usize> = (0..count)
            .map(|_| usize::try_from(rng.next_u64() % columns as u64).unwrap())
            .collect();
        let e: Vec<usize> = set.into_iter().collect();
        assert_eq!(gap.decode(&unsat, &e), None);
        if let Some(x) = gap.decode(&fx.system, &e) {
            assert!(fx.system.is_root(&x));
        }
    }
}

// ---------------------------------------------------------------------------
// The checker's own sensitivity.

/// Each deliberate error in the checker's conventions makes it disagree
/// with the matrix on some table of S1, S2 or the toy, so agreement tests
/// every one of those conventions.
#[test]
fn checker_detects_each_mutation() {
    let mut rng = ChaCha8Rng::seed_from_u64(0x0bad);
    let probes: Vec<(&Fixture, Vec<usize>)> = [s1(), s2(), toy()]
        .into_iter()
        .flat_map(|fx| {
            let columns = fx.params().columns() as u64;
            let mut tables: Vec<Vec<usize>> =
                all_x(fx.params().vars()).map(|x| fx.honest(&x)).collect();
            for _ in 0..10 {
                let set: BTreeSet<usize> = (0..8)
                    .map(|_| usize::try_from(rng.next_u64() % columns).unwrap())
                    .collect();
                tables.push(set.into_iter().collect());
            }
            tables.into_iter().map(move |t| (fx, t))
        })
        .collect();
    for mutation in Mutation::ALL {
        let mutants: Vec<Checker> = [s1(), s2(), toy()]
            .iter()
            .map(|fx| {
                Checker::with_mutation(
                    &fx.params(),
                    fx.gap.field,
                    fx.system.forms(),
                    Some(mutation),
                )
            })
            .collect();
        let detected = probes.iter().any(|(fx, table)| {
            let index = [s1().name, s2().name, toy().name]
                .iter()
                .position(|&name| name == fx.name)
                .unwrap();
            mutants[index].check(table) != fx.syndrome(table)
        });
        assert!(detected, "{mutation:?} is not detected");
    }
}

// ---------------------------------------------------------------------------
// The circuit layer and the digests.

/// `GapReduction` is `QuadraticGapReduction` on the front end's forms: the same matrix, and
/// the same supports for the padded honest assignments. A circuit whose
/// input does not occur still decodes to a valid witness, and circuits with
/// gates do not fit the toy.
#[test]
fn gap_reduction_is_the_quadratic_reduction_of_the_front_end() {
    let fx = toy();
    let gap = GapReduction::new(GapParams::toy()).unwrap();
    let identity = id();
    assert_eq!(gap.reduce(&identity).unwrap().as_ref(), &fx.instance);
    let support = gap.support(&identity, &[true]).unwrap();
    assert_eq!(
        fx.gap.support(&fx.system, &[true, true, true, false]),
        Some(support.clone())
    );
    assert_eq!(gap.decode(&identity, &support), Some(vec![true]));
    assert_eq!(gap.support(&identity, &[false]), None);
    assert_eq!(gap.support(&identity, &[]), None);

    // x₁ only: input 0 never occurs and reads back as false.
    let id2 = circuit_2();
    for x0 in [false, true] {
        let support = gap.support(&id2, &[x0, true]).unwrap();
        assert_eq!(gap.decode(&id2, &support), Some(vec![false, true]));
    }
    let not = circuit(1, &[(TruthTable::NOT_A, 0, 0)], 1);
    assert_eq!(gap.reduce(&not).err(), Some(Error::InvalidStatement));
    assert_eq!(gap.support(&not, &[false]), None);
    assert_eq!(gap.decode(&not, &support), None);
}

/// The circuit `x₁` with two inputs.
fn circuit_2() -> Circuit {
    circuit(2, &[], 1)
}

#[test]
fn reduce_is_deterministic_and_the_digest_binds_parameters_and_statement() {
    let fx = s2();
    assert_eq!(fx.gap.reduce(&fx.system).unwrap().as_ref(), &fx.instance);
    let digest = fx.gap.digest(&fx.system);
    assert_eq!(digest, fx.gap.digest(&fx.system));
    let other = system(2, &[x1_times_x2()]);
    assert_ne!(digest, fx.gap.digest(&other));
    let reordered = system(2, &[x1_is_one(), x1_times_x2()]);
    assert_ne!(digest, fx.gap.digest(&reordered));
    let wider = QuadraticGapReduction::new(GapParams::relaxed(2, 2, 1, 1, 3).unwrap()).unwrap();
    assert_ne!(digest, wider.digest(&fx.system));

    let gap = GapReduction::new(GapParams::toy()).unwrap();
    let with_gap = GapReduction::new(GapParams::toy_with_gap()).unwrap();
    assert_eq!(gap.digest(&id()), gap.digest(&id()));
    assert_ne!(gap.digest(&id()), gap.digest(&circuit_2()));
    assert_ne!(gap.digest(&id()), with_gap.digest(&id()));
    assert_ne!(gap.digest(&id()), crate::gadget::CircuitSat.digest(&id()));
    let quadratic = QuadraticGapReduction::new(GapParams::toy()).unwrap();
    assert_ne!(gap.digest(&id()), quadratic.digest(&id_system(4)));
}

// ---------------------------------------------------------------------------
// Lean golden data.

/// The `system` lines of `proofs/golden/gap.txt`, printed by
/// `proofs/MerkleWE/Lemma316/ExportParams.lean` from the Lean definitions of
/// Song's budgets (Definitions 3.5, 3.6 and Eqs. (2), (3)), as
/// `(n, q, c, d, r)`: every derived value agrees. Most of these sets drop
/// Song's soundness hypotheses, so they go through `relaxed`; the
/// integration test `lean_correspondence::gap_parameters_match_lean_golden`
/// checks which are Song-valid.
#[test]
fn paper_song_definition_3_5_matches_lean_golden() {
    let golden = include_str!("../../proofs/golden/gap.txt");
    let mut lines = 0;
    for line in golden.lines().filter(|line| line.starts_with("system ")) {
        let fields: BTreeMap<&str, usize> = line
            .split(' ')
            .skip(1)
            .map(|word| {
                let (key, value) = word.split_once('=').unwrap();
                (key, value.parse().unwrap())
            })
            .collect();
        let log2 = |x: usize| {
            assert!(x.is_power_of_two());
            x.trailing_zeros()
        };
        let p = GapParams::relaxed(
            fields["n"],
            log2(fields["q"]),
            u32::try_from(fields["c"]).unwrap(),
            log2(fields["d"]),
            fields["r"],
        )
        .unwrap();
        let rust = [
            ("kappa", p.kappa()),
            ("Wsyn", p.w_syn()),
            ("Wiso", p.w_iso()),
            ("Wind", p.w_ind()),
            ("Wdeg", p.w_deg()),
            ("Pmax", p.digits() - 1),
            ("M", p.columns()),
            ("R1", p.completeness_bound()),
            ("R0", p.soundness_bound()),
        ];
        for (key, value) in rust {
            assert_eq!(value, fields[key], "{key} in `{line}`");
        }
        lines += 1;
    }
    assert_eq!(lines, 8);
}

// ---------------------------------------------------------------------------
// Bit-identity guards.
//
// The performance phase of `docs/performance.md` ("Gap reduction") changed
// how the matrix is stored and multiplied, never what it is. These guards
// were captured from the explicit sparse builder before the first change:
//
// * G-FP pins every column of every fixture by a digest;
// * G-COL checks that `column`, `sum_columns` and the column rows agree;
// * G-ATU checks `Aᵀu` against per-column inner products, for random,
//   all-ones and family-boundary vectors `u`.
//
// `tests/gap.rs` adds G-CT, digests of whole ciphertexts.

/// The toy with `{x₁ = 1, x₂ = x₁, x₃ = 0}`, three forms.
fn toy3() -> &'static Fixture {
    static CELL: OnceLock<Fixture> = OnceLock::new();
    CELL.get_or_init(|| {
        let forms = [
            x1_is_one(),
            Form::new(&[(0, 1), (0, 2)]),
            Form::new(&[(3, 3)]),
        ];
        Fixture::new("toy3", GapParams::toy(), system(4, &forms))
    })
}

/// Lowercase hexadecimal.
fn hex(bytes: &[u8]) -> String {
    use core::fmt::Write;
    bytes.iter().fold(String::new(), |mut out, byte| {
        write!(out, "{byte:02x}").unwrap();
        out
    })
}

/// G-FP: SHA-256 of `le64(rows) ‖ le64(cols)` followed, for each given
/// column in order, by `le32(len)` and its rows as `le32`s in increasing
/// order.
fn fingerprint(rows: usize, cols: usize, columns: impl IntoIterator<Item = Vec<u32>>) -> String {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update((rows as u64).to_le_bytes());
    hasher.update((cols as u64).to_le_bytes());
    let mut bytes = Vec::new();
    for column in columns {
        bytes.clear();
        bytes.extend_from_slice(&u32::try_from(column.len()).unwrap().to_le_bytes());
        for row in column {
            bytes.extend_from_slice(&row.to_le_bytes());
        }
        hasher.update(&bytes);
    }
    hex(&hasher.finalize())
}

/// The rows of column `c` of a fixture's matrix, in increasing order.
fn rows_of(fx: &Fixture, c: usize) -> Vec<u32> {
    fx.instance.matrix().column_rows(c)
}

/// The fingerprint of a whole fixture.
fn fixture_fingerprint(fx: &Fixture) -> String {
    let cols = fx.instance.columns();
    fingerprint(fx.instance.rows(), cols, (0..cols).map(|c| rows_of(fx, c)))
}

/// The six sampled columns of V2, `(n, q, c, d, r) = (4, 256, 2, 8, 1)`,
/// whose matrix is too large to build: `(s, λ, i, j)` as in
/// [`paper_song_lemma_3_12_columns_match_checker_at_c2`].
const V2_COLUMNS: [(usize, usize, usize, usize); 6] = [
    (0, 0, 0, 0),
    (1, 7, 0, 1),
    (200, 3, 1, 2),
    (255, 255, 4, 4),
    (17, 0, 3, 4),
    (99, 128, 2, 0),
];

/// G-FP: the matrices of the fixtures, the toy with three forms, and six
/// columns of V2 have exactly the digests captured from the explicit sparse
/// builder.
#[test]
fn guard_fp_matrix_fingerprints() {
    let expected: [(&Fixture, &str); 8] = [
        (
            toy(),
            "fb7d3307e4f73b60f7c5bc4fc3720b4d9d72273ff2d1c48af4b40ee0b7f037f6",
        ),
        (
            gap(),
            "7dba7a81f9d15612d4678f1d858e01db790c0db08e580df72135297faee8b569",
        ),
        (
            s1(),
            "fdbbd531a2878e1ea9edc72149e5cd39f23edf64f64c7161f55de6242f1ce6fd",
        ),
        (
            s2(),
            "6c5d99078720590ce08a2b022572409b5ce0bc02182d0acb6913b13e8253ead4",
        ),
        (
            s3(),
            "759ab41186a565149506393bdbf9a86e8a19ffac093abdac655449237912acac",
        ),
        (
            s4(),
            "784c91a970b3c23a459081e189d6bb693d218d7d3119416cd8ba75811325b94a",
        ),
        (
            s5(),
            "6ee0820330fc1b8c987a0a679cbc5abee3452a4e0e65d2beb0f8b58232de7b70",
        ),
        (
            toy3(),
            "b27539a2db61cf41ee983be5616b2dbd814ea54a0497b6ebaef90d47d7d11cd0",
        ),
    ];
    for (fx, digest) in expected {
        assert_eq!(fixture_fingerprint(fx), digest, "{}", fx.name);
    }
    let params = GapParams::new(4, 8, 2, 3, 1).unwrap();
    let gap = QuadraticGapReduction::new(params).unwrap();
    let system = System::unbounded(&params, gap.field, &id_system(4)).unwrap();
    let (m, labels) = (params.vars() + 1, params.labels());
    let columns = V2_COLUMNS.iter().map(|&(s, lambda, i, j)| {
        let c = ((s * labels + lambda) * m + i) * m + j;
        system
            .column_rows(c)
            .into_iter()
            .map(|r| u32::try_from(r).unwrap())
            .collect()
    });
    assert_eq!(
        fingerprint(system.layout().rows(), params.columns(), columns),
        "9fe6028da102e59836e7462699d3ca1e62111f309f7e936c872ec19ac1703f43",
        "V2"
    );
}

/// The columns G-ATU and G-COL compare: all of them, except every 7th for
/// the gap toy.
fn sampled_columns(fx: &Fixture) -> impl Iterator<Item = usize> {
    let step = if fx.name == "gap" { 7 } else { 1 };
    (0..fx.instance.columns()).step_by(step)
}

/// The vectors `u` of G-ATU: eight random ones, all ones, a unit vector at
/// the first and at the last row of every family, and per family one vector
/// with ones at the first and last row of each of its blocks (the units
/// [`System`]'s layout repeats: one `(i, j)` entry for the degree,
/// consistency and Frobenius families, one `j` for the linear family, one
/// form, one `(s, λ)` for symmetry, one row for normalization).
fn atu_vectors(layout: &system::Layout, rng: &mut ChaCha8Rng) -> Vec<BitVec> {
    let rows = layout.rows();
    let mut out: Vec<BitVec> = (0..8).map(|_| BitVec::random(rows, rng)).collect();
    out.push(BitVec::from_bits((0..rows).map(|_| true)));
    let m = layout.m;
    let blocks = [
        layout.admissible * layout.high * layout.log2_q,
        layout.others * layout.bits,
        layout.w_iso * layout.bits,
        layout.w_ind * layout.bits,
        (layout.w_ind + 1) * layout.bits,
        m * (m - 1) / 2,
        1,
    ];
    for (f, block) in blocks.into_iter().enumerate() {
        let range = layout.bases[f]..layout.bases[f + 1];
        if range.is_empty() {
            continue;
        }
        out.push(BitVec::from_indices(rows, [range.start]));
        out.push(BitVec::from_indices(rows, [range.end - 1]));
        let mut edges = BitVec::zeros(rows);
        for start in range.clone().step_by(block) {
            edges.set(start, true);
            edges.set(start + block - 1, true);
        }
        out.push(edges);
    }
    out
}

/// G-ATU on one fixture: `Aᵀu` equals the inner products `⟨a_c, u⟩` of the
/// columns, coordinate by coordinate, and the product of the explicit
/// sparse matrix (for the gap toy, for the first random vector and all
/// ones only).
fn check_transpose_products(fx: &Fixture) {
    let a = fx.instance.matrix();
    let layout = *System::new(&fx.params(), fx.gap.field, &fx.system)
        .unwrap()
        .layout();
    let mut rng = ChaCha8Rng::seed_from_u64(0xa7a7);
    let vectors = atu_vectors(&layout, &mut rng);
    let products: Vec<BitVec> = vectors.iter().map(|u| a.transpose_mul_vec(u)).collect();
    for (t, (u, product)) in vectors.iter().zip(&products).enumerate() {
        if fx.name != "gap" || t == 0 || t == 8 {
            assert_eq!(
                &fx.sparse().transpose_mul_vec(u),
                product,
                "{}: u #{t}",
                fx.name
            );
        }
    }
    // Sparse vectors are evaluated on their support, dense ones by `dot`.
    let supports: Vec<Option<Vec<usize>>> = vectors
        .iter()
        .map(|u| (u.weight() < 1 << 12).then(|| u.iter_ones().collect()))
        .collect();
    for c in sampled_columns(fx) {
        let column = a.column(c);
        for (t, u) in vectors.iter().enumerate() {
            let expected = match &supports[t] {
                Some(support) => support.iter().filter(|&&r| column.get(r)).count() % 2 == 1,
                None => column.dot(u),
            };
            assert_eq!(
                products[t].get(c),
                expected,
                "{}: u #{t}, column {c}",
                fx.name
            );
        }
    }
}

/// G-ATU on the toy and S1–S5, every column.
#[test]
fn guard_atu_transpose_products() {
    for fx in [toy(), s1(), s2(), s3(), s4(), s5()] {
        check_transpose_products(fx);
    }
}

/// G-ATU on the gap toy, every 7th column.
#[test]
fn guard_atu_transpose_products_gap() {
    check_transpose_products(gap());
}

/// G-COL: on every fixture, the explicit sparse matrix has the same shape,
/// entries and column rows; `column` is the vector of the column's rows;
/// and `sum_columns` is their symmetric difference, for random sets, sets
/// inside one `(s, λ)` block, and honest tables, on both forms.
#[test]
fn guard_col_columns_and_sums() {
    for fx in fixtures() {
        let a = fx.instance.matrix();
        let sparse = fx.sparse();
        let rows = fx.instance.rows();
        assert_eq!((sparse.rows(), sparse.cols()), (a.rows(), a.cols()));
        assert_eq!(sparse.nonzeros(), a.nonzeros(), "{}", fx.name);
        for c in sampled_columns(fx) {
            let column_rows = rows_of(fx, c);
            assert_eq!(sparse.column_rows(c), column_rows.as_slice());
            let expected = BitVec::from_indices(rows, column_rows.into_iter().map(|r| r as usize));
            assert_eq!(a.column(c), expected, "{}: column {c}", fx.name);
            assert_eq!(sparse.column(c), expected, "{}: column {c}", fx.name);
        }
        let mut sets: Vec<Vec<usize>> = all_x(fx.params().vars()).map(|x| fx.honest(&x)).collect();
        let mut rng = ChaCha8Rng::seed_from_u64(0xc01);
        let columns = fx.instance.columns() as u64;
        let m = fx.params().vars() + 1;
        for round in 0..20 {
            let count = 1 + rng.next_u64() % 60;
            let set: BTreeSet<usize> = if round % 2 == 0 {
                (0..count)
                    .map(|_| usize::try_from(rng.next_u64() % columns).unwrap())
                    .collect()
            } else {
                let base = usize::try_from(rng.next_u64() % (columns / (m * m) as u64)).unwrap();
                (0..count)
                    .map(|_| {
                        base * m * m + usize::try_from(rng.next_u64() % (m * m) as u64).unwrap()
                    })
                    .collect()
            };
            sets.push(set.into_iter().collect());
        }
        for set in &sets {
            let mut expected = BitVec::zeros(rows);
            for &c in set {
                for r in rows_of(fx, c) {
                    expected.flip(r as usize);
                }
            }
            assert_eq!(a.sum_columns(set), expected, "{}: {set:?}", fx.name);
            assert_eq!(sparse.sum_columns(set), expected, "{}: {set:?}", fx.name);
        }
    }
}
