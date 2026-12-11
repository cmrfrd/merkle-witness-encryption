//! The parameters of the gap system (Song, Definition 3.5 and the proof of
//! Theorem 7.1; paper Lemma 3.16).

use alloc::vec::Vec;

use super::index::lift;
use crate::Error;
use crate::theorem::GapThresholds;

/// The parameters `(n, a, c, b, r)` of the gap system and every quantity
/// derived from them.
///
/// | Song | Meaning | Value | Accessor |
/// |---|---|---|---|
/// | `n` | quadratic variables (the paper's `v`) | | [`vars`](Self::vars) |
/// | `q = 2^a` | `K = 𝔽_q`, also the sample set `S = K` | | [`field_order`](Self::field_order) |
/// | `c` | `[E : K]` | | [`ext_degree`](Self::ext_degree) |
/// | `d = 2^b` | the radix | | [`radix`](Self::radix) |
/// | `r` | label axes, `L = K^r` | | [`axes`](Self::axes) |
/// | `κ` | moment threshold | `d^r` | [`kappa`](Self::kappa) |
/// | `W_syn` | synchronization factor | `n + 2` | [`w_syn`](Self::w_syn) |
/// | `W_iso` | isolation window | `W_syn(κ − 1) + 1` | [`w_iso`](Self::w_iso) |
/// | `W_ind` | largest moment index | `2W_syn(κ − 1)` | [`w_ind`](Self::w_ind) |
/// | `W_deg` | degree budget | `2rW_syn(d − 1)(c − 1)` | [`w_deg`](Self::w_deg) |
/// | `P` | digit values of `𝒫` | `2W_syn(d − 1) + 1` | [`digits`](Self::digits) |
/// | `\|𝒫\|` | admissible multi-indices | `P^r` | [`admissible`](Self::admissible) |
/// | `\|L\|` | labels | `q^r` | [`labels`](Self::labels) |
/// | `M` | columns (Song (2)) | `(n + 1)² q^{r+1}` | [`columns`](Self::columns) |
/// | `R₁` | completeness (Song (3)) | `q(n + 1)²` | [`completeness_bound`](Self::completeness_bound) |
/// | `R₀` | soundness (Lemma 6.2) | `κ(q − W_deg)` | [`soundness_bound`](Self::soundness_bound) |
///
/// [`new`](Self::new) accepts exactly the parameters for which Song's
/// completeness (Lemma 3.13) and soundness (Lemma 6.2) are proved. The
/// implementation limits (`a ≤ 16`, `c ≤ 3`) are checked when the fields
/// are built, by
/// [`QuadraticGapReduction::new`](super::QuadraticGapReduction::new) and
/// [`GapReduction::new`](super::GapReduction::new), so that `GapParams` can
/// describe every instance of Lemma 3.16 whose counts fit a `usize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GapParams {
    vars: usize,
    log2_q: u32,
    ext_degree: u32,
    log2_radix: u32,
    axes: usize,
    kappa: usize,
    w_syn: usize,
    w_iso: usize,
    w_ind: usize,
    w_deg: usize,
    digits: usize,
    admissible: usize,
    labels: usize,
    columns: usize,
    completeness: usize,
    soundness: usize,
}

impl GapParams {
    /// The parameters with `n = vars` quadratic variables,
    /// `K = GF(2^{log2_q})`, `[E : K] = ext_degree`, radix
    /// `d = 2^{log2_radix}` and `r = axes`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] unless
    ///
    /// * the system is well defined: `n, a, c, b, r ≥ 1`, `ac ≥ n` (so that
    ///   `E` has `n` independent elements `y_i`, Song §3.4), and every
    ///   derived count fits a `usize`;
    /// * completeness holds (Lemma 3.13): `W_deg < q`, so that the honest
    ///   interpolants have degree below `q`;
    /// * Song's soundness hypotheses hold: `q > 2W_deg` and `κ ≥ n + 1`
    ///   (Definition 3.5), and `n ≥ 4` (Lemma 6.2).
    pub fn new(
        vars: usize,
        log2_q: u32,
        ext_degree: u32,
        log2_radix: u32,
        axes: usize,
    ) -> Result<Self, Error> {
        let params = Self::derive(vars, log2_q, ext_degree, log2_radix, axes)?;
        let sound = params
            .w_deg
            .checked_mul(2)
            .is_some_and(|twice| twice < params.field_order())
            && params.kappa > vars
            && vars >= 4;
        if sound {
            Ok(params)
        } else {
            Err(Error::InvalidParameters)
        }
    }

    /// Like [`new`](Self::new), without Song's soundness hypotheses
    /// (`q > 2W_deg`, `κ ≥ n + 1`, `n ≥ 4`). Tests use it for small
    /// structural instances; [`crate::reduction::Reduction::soundness_bound`]
    /// is not proved for them.
    #[cfg(test)]
    pub(crate) fn relaxed(
        vars: usize,
        log2_q: u32,
        ext_degree: u32,
        log2_radix: u32,
        axes: usize,
    ) -> Result<Self, Error> {
        Self::derive(vars, log2_q, ext_degree, log2_radix, axes)
    }

    /// The smallest parameters satisfying Song's hypotheses:
    /// `(n, q, c, d, r) = (4, 16, 1, 8, 1)`. Then `κ = 8`, `W_deg = 0`,
    /// `M = 6,400`, `R₁ = 400` and `R₀ = 128`, so there is no gap.
    ///
    /// Minimality: `n ≥ 4` and `κ ≥ n + 1` force `d ≥ 8` at `r = 1`, and
    /// `ac ≥ n` with `c = 1` forces `q ≥ 16`.
    ///
    /// # Panics
    ///
    /// Never: the parameters satisfy Song's hypotheses.
    #[must_use]
    pub fn toy() -> Self {
        Self::new(4, 4, 1, 3, 1).expect("the toy parameters satisfy Song's hypotheses")
    }

    /// The smallest parameters with `R₀ > R₁`:
    /// `(n, q, c, d, r) = (4, 16, 1, 32, 1)`, with `κ = 32`, `M = 6,400`,
    /// `R₁ = 400` and `R₀ = 512`.
    ///
    /// The gap is a fact about the thresholds, not a tested property: here
    /// `κ = 32 > q^r = 16`, so every Hankel block of Song's §4 has rank at
    /// most `q^r < κ`, rank charging never applies, and an unsatisfiable
    /// system has no solution at all.
    ///
    /// # Panics
    ///
    /// Never: the parameters satisfy Song's hypotheses.
    #[must_use]
    pub fn toy_with_gap() -> Self {
        Self::new(4, 4, 1, 5, 1).expect("the gap toy parameters satisfy Song's hypotheses")
    }

    /// The parameters of Lemma 3.16 for `v` variables, `r ≥ 1` and `B ≥ 3`,
    /// as in the proof of Song's Theorem 7.1: `n = v`, `d` and `q` as in
    /// [`GapThresholds`] (the least powers of two with `d ≥ v^B` and
    /// `q ≥ 12rdv²`), and `c = ⌈v / log₂ q⌉`.
    ///
    /// Then [`columns`](Self::columns) is Lemma 3.16's `M`,
    /// [`completeness_bound`](Self::completeness_bound) is its `k`, and
    /// [`soundness_bound`](Self::soundness_bound) is at least its `K`. These
    /// instances are far too large to build.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] if the inputs are out of range
    /// (`v ≥ 4` for Lemma 6.2), or if a count, such as `M`, overflows a
    /// `usize`.
    pub fn lemma_3_16(v: u64, r: u32, b: u32) -> Result<Self, Error> {
        let invalid = Error::InvalidParameters;
        let thresholds = GapThresholds::new(v, r, b)?;
        let log2_q = u32::try_from(thresholds.log2_q()).map_err(|_| invalid)?;
        let log2_radix = u32::try_from(thresholds.log2_d()).map_err(|_| invalid)?;
        let ext_degree = u32::try_from(thresholds.ext_degree()).map_err(|_| invalid)?;
        let vars = usize::try_from(v).map_err(|_| invalid)?;
        let axes = usize::try_from(r).map_err(|_| invalid)?;
        Self::new(vars, log2_q, ext_degree, log2_radix, axes)
    }

    /// Every derived quantity, checked, without Song's soundness hypotheses.
    fn derive(
        vars: usize,
        log2_q: u32,
        ext_degree: u32,
        log2_radix: u32,
        axes: usize,
    ) -> Result<Self, Error> {
        let invalid = || Error::InvalidParameters;
        let bits = usize::BITS;
        if vars == 0
            || !(1..bits).contains(&log2_q)
            || ext_degree == 0
            || !(1..bits).contains(&log2_radix)
            || axes == 0
        {
            return Err(invalid());
        }
        let field_bits = (log2_q as usize)
            .checked_mul(ext_degree as usize)
            .ok_or_else(invalid)?;
        if field_bits < vars {
            return Err(invalid());
        }
        let q = 1usize << log2_q;
        let d = 1usize << log2_radix;
        let axes_u32 = u32::try_from(axes).map_err(|_| invalid())?;
        let product = |factors: &[usize]| {
            factors
                .iter()
                .try_fold(1usize, |acc, &x| acc.checked_mul(x))
                .ok_or_else(invalid)
        };
        let kappa = d.checked_pow(axes_u32).ok_or_else(invalid)?;
        let w_syn = vars.checked_add(2).ok_or_else(invalid)?;
        let w_iso = product(&[w_syn, kappa - 1])?
            .checked_add(1)
            .ok_or_else(invalid)?;
        let w_ind = product(&[2, w_syn, kappa - 1])?;
        let w_deg = product(&[2, axes, w_syn, d - 1, ext_degree as usize - 1])?;
        if w_deg >= q {
            return Err(invalid());
        }
        let digits = product(&[2, w_syn, d - 1])?
            .checked_add(1)
            .ok_or_else(invalid)?;
        let admissible = digits.checked_pow(axes_u32).ok_or_else(invalid)?;
        let labels = q.checked_pow(axes_u32).ok_or_else(invalid)?;
        let m = vars + 1;
        let completeness = product(&[q, m, m])?;
        let columns = product(&[completeness, labels])?;
        let soundness = product(&[kappa, q - w_deg])?;
        Ok(Self {
            vars,
            log2_q,
            ext_degree,
            log2_radix,
            axes,
            kappa,
            w_syn,
            w_iso,
            w_ind,
            w_deg,
            digits,
            admissible,
            labels,
            columns,
            completeness,
            soundness,
        })
    }

    /// `n`, the number of quadratic variables (the paper's `v`).
    #[must_use]
    pub const fn vars(&self) -> usize {
        self.vars
    }

    /// `a = log₂ q`.
    #[must_use]
    pub const fn log2_q(&self) -> u32 {
        self.log2_q
    }

    /// `q = |K| = 2^a`, which is also the number of samples (`S = K`).
    #[must_use]
    pub const fn field_order(&self) -> usize {
        1 << self.log2_q
    }

    /// `c = [E : K]`.
    #[must_use]
    pub const fn ext_degree(&self) -> u32 {
        self.ext_degree
    }

    /// `b = log₂ d`.
    #[must_use]
    pub const fn log2_radix(&self) -> u32 {
        self.log2_radix
    }

    /// `d = 2^b`, the radix of the index map (Definition 3.1).
    #[must_use]
    pub const fn radix(&self) -> usize {
        1 << self.log2_radix
    }

    /// `r`, the number of label axes.
    #[must_use]
    pub const fn axes(&self) -> usize {
        self.axes
    }

    /// `κ = d^r`, the moment threshold (Song §3.4).
    #[must_use]
    pub const fn kappa(&self) -> usize {
        self.kappa
    }

    /// `W_syn = n + 2`, the synchronization factor (Definition 3.5).
    #[must_use]
    pub const fn w_syn(&self) -> usize {
        self.w_syn
    }

    /// `W_iso = W_syn(κ − 1) + 1`, the isolation-window length
    /// (Definition 3.5): the number of Hankel rows.
    #[must_use]
    pub const fn w_iso(&self) -> usize {
        self.w_iso
    }

    /// `W_ind = 2W_syn(κ − 1)`, the largest exposed moment index
    /// (Definition 3.5).
    #[must_use]
    pub const fn w_ind(&self) -> usize {
        self.w_ind
    }

    /// `W_deg = 2rW_syn(d − 1)(c − 1)`, the degree budget (Definition 3.5).
    #[must_use]
    pub const fn w_deg(&self) -> usize {
        self.w_deg
    }

    /// `P = 2W_syn(d − 1) + 1`: the coordinates of an admissible
    /// multi-index range over `0 ≤ p_h ≤ 2W_syn(d − 1)` (Definition 3.6).
    #[must_use]
    pub const fn digits(&self) -> usize {
        self.digits
    }

    /// `|𝒫| = P^r`, the number of admissible multi-indices
    /// (Definition 3.6).
    #[must_use]
    pub const fn admissible(&self) -> usize {
        self.admissible
    }

    /// `|L| = q^r`, the number of labels per sample.
    #[must_use]
    pub const fn labels(&self) -> usize {
        self.labels
    }

    /// `M = (n + 1)² q^{r+1}`, the number of columns (Song (2)).
    #[must_use]
    pub const fn columns(&self) -> usize {
        self.columns
    }

    /// `R₁ = q(n + 1)²`, the completeness bound (Song (3), Lemma 3.13).
    #[must_use]
    pub const fn completeness_bound(&self) -> usize {
        self.completeness
    }

    /// `R₀ = κ(q − W_deg)`, the soundness threshold of Lemma 6.2.
    #[must_use]
    pub const fn soundness_bound(&self) -> usize {
        self.soundness
    }

    /// The representative `p(k) = lift_{2W_syn}(k)` of the exponent `k`
    /// (Definition 3.9), least significant coordinate first, or `None` if
    /// `k > W_ind`.
    #[must_use]
    pub fn representative(&self, k: usize) -> Option<Vec<usize>> {
        if k > self.w_ind {
            return None;
        }
        lift(self.radix(), self.axes, 2 * self.w_syn, k)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    /// Every derived quantity, as a tuple: `(κ, W_iso, W_ind, W_deg, P,
    /// |𝒫|, M, R₁, R₀)`.
    fn derived(p: &GapParams) -> [usize; 9] {
        [
            p.kappa(),
            p.w_iso(),
            p.w_ind(),
            p.w_deg(),
            p.digits(),
            p.admissible(),
            p.columns(),
            p.completeness_bound(),
            p.soundness_bound(),
        ]
    }

    /// Definition 3.5 on the parameter sets of the plan, given as
    /// `(n, q, c, d, r)`, and each requirement of [`GapParams::new`]
    /// rejected on its own.
    #[test]
    fn paper_song_definition_3_5_parameters() {
        let toy = GapParams::toy();
        assert_eq!(
            (
                toy.vars(),
                toy.field_order(),
                toy.ext_degree(),
                toy.radix(),
                toy.axes()
            ),
            (4, 16, 1, 8, 1)
        );
        assert_eq!(derived(&toy), [8, 43, 84, 0, 85, 85, 6_400, 400, 128]);
        assert_eq!(
            (toy.w_syn(), toy.labels(), toy.log2_q(), toy.log2_radix()),
            (6, 16, 4, 3)
        );
        let gap = GapParams::toy_with_gap();
        assert_eq!(derived(&gap), [32, 187, 372, 0, 373, 373, 6_400, 400, 512]);
        let known = [
            // S1: c = 2.
            ((4, 4, 2, 1, 1), [2, 7, 12, 12, 13, 13, 6_400, 400, 8]),
            // S2: r = 2.
            ((2, 2, 1, 1, 2), [4, 13, 24, 0, 9, 81, 576, 36, 16]),
            // S3: c = 2 and r = 2.
            ((1, 4, 2, 1, 2), [4, 10, 18, 12, 7, 49, 16_384, 64, 16]),
            // S4.
            ((3, 3, 1, 2, 1), [4, 16, 30, 0, 31, 31, 1_024, 128, 32]),
        ];
        for ((n, a, c, b, r), expected) in known {
            let p = GapParams::relaxed(n, a, c, b, r).unwrap();
            assert_eq!(derived(&p), expected, "{:?}", (n, a, c, b, r));
            assert_eq!(GapParams::new(n, a, c, b, r), Err(Error::InvalidParameters));
        }
        // V2: Song-valid with c = 2.
        let v2 = GapParams::new(4, 8, 2, 3, 1).unwrap();
        assert_eq!(
            derived(&v2),
            [8, 43, 84, 84, 85, 85, 1_638_400, 6_400, 1_376]
        );

        let new = GapParams::new;
        assert!(new(4, 4, 1, 3, 1).is_ok());
        for (case, why) in [
            ((3, 4, 1, 3, 1), "n ≥ 4"),
            ((4, 4, 1, 2, 1), "κ = 4 < n + 1"),
            ((4, 7, 2, 3, 1), "W_deg = 84 < q = 128 ≤ 2W_deg"),
            ((4, 3, 1, 3, 1), "ac = 3 < n"),
            ((4, 4, 1, 0, 1), "b ≥ 1"),
            ((4, 4, 1, 3, 0), "r ≥ 1"),
            ((4, 0, 1, 3, 1), "a ≥ 1"),
            ((4, 4, 0, 3, 1), "c ≥ 1"),
            ((0, 4, 1, 3, 1), "n ≥ 1"),
            ((4, 64, 1, 3, 1), "q overflows"),
            ((4, 4, 1, 3, 22), "κ = 2^66 overflows"),
            ((4, 20, 1, 3, 4), "q^r = 2^80 overflows"),
        ] {
            assert_eq!(
                new(case.0, case.1, case.2, case.3, case.4),
                Err(Error::InvalidParameters),
                "{why}"
            );
        }
        assert!(GapParams::relaxed(4, 7, 2, 3, 1).is_ok());
        // `relaxed` still requires a well-defined, complete system.
        assert!(GapParams::relaxed(4, 4, 2, 2, 1).is_err(), "W_deg = 36 ≥ q");
        assert!(GapParams::relaxed(5, 4, 1, 1, 1).is_err(), "ac < n");
        assert!(
            GapParams::relaxed(3, 4, 1, 3, 1).is_ok(),
            "n < 4 is relaxed"
        );
        assert_eq!(toy.representative(84), Some(vec![84]));
        assert_eq!(toy.representative(85), None);
    }
}
