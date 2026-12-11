//! Index maps, bounded lifts and admissible multi-indices (Song §3.2,
//! Definitions 3.1, 3.6 and 3.9).
//!
//! A multi-index `p ∈ ℤ^r_{≥0}` has the exponent index
//! `ind(p) = Σ_h p_h d^h` ([`ind`]). The bounded lift `lift_J(a)` ([`lift`])
//! goes back: it expands `a` greedily from the highest base-`d` position,
//! capping every coordinate at `J(d − 1)`. Song uses two lifts:
//! `lift = lift_{W_syn}` for the rows and columns of the moment matrix
//! (§4), and the representatives `p(k) = lift_{2W_syn}(k)` of the exponents
//! `0 ≤ k ≤ W_ind` (Definition 3.9).
//!
//! [`Admissible`] enumerates the admissible set
//! `𝒫 = {p : p_h ≤ 2W_syn(d − 1)}` (Definition 3.6) in the order the matrix
//! layout uses, and pairs every non-representative with its representative
//! for the consistency rows of paper App. A.1.

use alloc::vec::Vec;

use super::GapParams;

/// `ind(p) = Σ_h p_h d^h` (Song, Definition 3.1), or `None` if it overflows
/// a `usize`.
///
/// ```
/// use merkle_witness_encryption::gap::ind;
///
/// assert_eq!(ind(4, &[1, 0, 8]), Some(129));
/// assert_eq!(ind(8, &[1, 0, 2]), Some(129));
/// assert_eq!(ind(2, &[usize::MAX, 1]), None);
/// ```
#[must_use]
pub fn ind(d: usize, p: &[usize]) -> Option<usize> {
    p.iter()
        .rev()
        .try_fold(0usize, |acc, &digit| acc.checked_mul(d)?.checked_add(digit))
}

/// The bounded lift `lift_J(a) ∈ {0, …, J(d − 1)}^r` (Song, Definition 3.1),
/// least significant coordinate first: for `h = r − 1, …, 0`,
/// `p_h = min(J(d − 1), ⌊a_h / d^h⌋)` and `a_{h−1} = a_h − p_h d^h`, starting
/// from `a_{r−1} = a`. Then `ind(lift_J(a)) = a`. With `J = 1` this is the
/// ordinary base-`d` expansion.
///
/// Returns `None` unless `d ≥ 2`, `r ≥ 1`, `J ≥ 1` and
/// `0 ≤ a ≤ J(d^r − 1)`, the range where the lift is defined. (Song fixes
/// `d` to a power of two; the lift does not need it.)
///
/// ```
/// use merkle_witness_encryption::gap::lift;
///
/// // Song's Figure 2.
/// assert_eq!(lift(4, 3, 3, 129), Some(vec![1, 0, 8]));
/// assert_eq!(lift(8, 3, 3, 129), Some(vec![1, 0, 2]));
/// assert_eq!(lift(2, 2, 1, 4), None, "4 > 1·(2² − 1)");
/// ```
#[must_use]
pub fn lift(d: usize, r: usize, j: usize, a: usize) -> Option<Vec<usize>> {
    if d < 2 || r == 0 || j == 0 {
        return None;
    }
    // J(d^r − 1), saturated: an overflow means it exceeds every `usize`.
    let top = u32::try_from(r)
        .ok()
        .and_then(|r| d.checked_pow(r))
        .and_then(|power| j.checked_mul(power - 1))
        .unwrap_or(usize::MAX);
    if a > top {
        return None;
    }
    let cap = j.saturating_mul(d - 1);
    let mut lifted = alloc::vec![0; r];
    let mut rest = a;
    for h in (0..r).rev() {
        // `d^h > rest` when it overflows, so the quotient is 0.
        let power = u32::try_from(h).ok().and_then(|h| d.checked_pow(h));
        if let Some(power) = power {
            lifted[h] = cap.min(rest / power);
            rest -= lifted[h] * power;
        }
    }
    debug_assert_eq!(rest, 0, "the bounded lift is exact on its range");
    Some(lifted)
}

/// The admissible set `𝒫 = {0, …, P − 1}^r` with `P = 2W_syn(d − 1) + 1`
/// (Song, Definition 3.6), in the layout order `ι ∈ [0, P^r)` with digits
/// `p_h = ⌊ι / P^h⌋ mod P`, and its representatives
/// `p(k) = lift_{2W_syn}(k)` for `0 ≤ k ≤ W_ind` (Definition 3.9).
///
/// Every `p ∈ 𝒫` has `ind(p) ≤ W_ind`, and `ind` maps `𝒫` onto
/// `[0, W_ind]`, so exactly `P^r − W_ind − 1` elements are not
/// representatives. Those are the consistency conditions of paper
/// App. A.1, each against the representative of its exponent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Admissible {
    digits: usize,
    axes: usize,
    len: usize,
    /// `ι(p(k))` for `0 ≤ k ≤ W_ind`.
    representatives: Vec<usize>,
    /// `(ι, ι(p(ind p_ι)))` for every `ι` with `p_ι ≠ p(ind p_ι)`, in
    /// increasing order of `ι`.
    others: Vec<(usize, usize)>,
}

impl Admissible {
    /// The admissible set of `params`. Allocates `O(P^r)`; callers bound
    /// `P^r` first.
    pub(crate) fn new(params: &GapParams) -> Self {
        let (radix, axes, digits) = (params.radix(), params.axes(), params.digits());
        let len = params.admissible();
        let w_ind = params.w_ind();
        let iota = |p: &[usize]| p.iter().rev().fold(0, |acc, &digit| acc * digits + digit);
        let representatives: Vec<usize> = (0..=w_ind)
            .map(|k| {
                let p = params
                    .representative(k)
                    .expect("every exponent up to W_ind has a representative");
                iota(&p)
            })
            .collect();
        let mut others = Vec::with_capacity(len - representatives.len());
        let mut p = alloc::vec![0usize; axes];
        for i in 0..len {
            // `ind(p) ≤ W_ind`, so it fits a `usize`.
            let k = p.iter().rev().fold(0, |acc, &digit| acc * radix + digit);
            if representatives[k] != i {
                others.push((i, representatives[k]));
            }
            // The next multi-index in `ι` order.
            for digit in &mut p {
                *digit += 1;
                if *digit < digits {
                    break;
                }
                *digit = 0;
            }
        }
        debug_assert_eq!(others.len(), len - representatives.len());
        Self {
            digits,
            axes,
            len,
            representatives,
            others,
        }
    }

    /// `P`, the number of values of each coordinate.
    pub(crate) const fn digits(&self) -> usize {
        self.digits
    }

    /// `r`, the number of coordinates.
    pub(crate) const fn axes(&self) -> usize {
        self.axes
    }

    /// `|𝒫| = P^r`.
    #[cfg(test)]
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    /// `ι(p(k))` for `0 ≤ k ≤ W_ind`.
    pub(crate) fn representatives(&self) -> &[usize] {
        &self.representatives
    }

    /// The non-representatives `(ι, ι(p(ind p_ι)))`, in increasing `ι`.
    pub(crate) fn others(&self) -> &[(usize, usize)] {
        &self.others
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use super::*;

    /// All multi-indices in `{0, …, bound}^r`, by brute force.
    fn boxed(bound: usize, r: usize) -> Vec<Vec<usize>> {
        let mut out = vec![Vec::new()];
        for _ in 0..r {
            out = out
                .into_iter()
                .flat_map(|p| {
                    (0..=bound).map(move |digit| {
                        let mut q = p.clone();
                        q.push(digit);
                        q
                    })
                })
                .collect();
        }
        out
    }

    /// The colexicographically largest of `ps`: compare `p_{r−1}` first.
    fn colex_max(ps: impl IntoIterator<Item = Vec<usize>>) -> Option<Vec<usize>> {
        ps.into_iter()
            .max_by(|x, y| x.iter().rev().cmp(y.iter().rev()))
    }

    /// Song's Figure 2: `lift_3(129) = (1, 0, 8)` in base 4 and `(1, 0, 2)`
    /// in base 8, both with `ind = 129`.
    #[test]
    fn paper_song_definition_3_1_figure_2() {
        assert_eq!(lift(4, 3, 3, 129), Some(vec![1, 0, 8]));
        assert_eq!(ind(4, &[1, 0, 8]), Some(129));
        assert_eq!(lift(8, 3, 3, 129), Some(vec![1, 0, 2]));
        assert_eq!(ind(8, &[1, 0, 2]), Some(129));
    }

    /// Definition 3.1, exhaustively for `d ∈ {2, 4, 8}`, `r ≤ 3` and
    /// `J ∈ {1, 2, 3, 12}`: the lift is defined exactly on
    /// `[0, J(d^r − 1)]`, `ind ∘ lift = id`, every coordinate is at most
    /// `J(d − 1)`, `J = 1` gives the base-`d` digits, the greedy choice is
    /// the colex-largest preimage in the box, and
    /// `ind(lift x + lift y) = x + y`.
    #[test]
    fn paper_song_definition_3_1_bounded_lift() {
        for d in [2usize, 4, 8] {
            for r in 1..=3usize {
                for j in [1usize, 2, 3, 12] {
                    let top = j * (d.pow(u32::try_from(r).unwrap()) - 1);
                    assert_eq!(lift(d, r, j, top + 1), None);
                    let preimages = boxed(j * (d - 1), r);
                    let lifts: Vec<Vec<usize>> =
                        (0..=top).map(|a| lift(d, r, j, a).unwrap()).collect();
                    for (a, p) in lifts.iter().enumerate() {
                        assert_eq!(p.len(), r);
                        assert_eq!(ind(d, p), Some(a), "ind ∘ lift = id");
                        assert!(p.iter().all(|&digit| digit <= j * (d - 1)), "cap");
                        if j == 1 {
                            let digits: Vec<usize> = (0..r)
                                .map(|h| a / d.pow(u32::try_from(h).unwrap()) % d)
                                .collect();
                            assert_eq!(p, &digits, "base-d digits");
                        }
                        if j <= 3 {
                            let best = colex_max(
                                preimages.iter().filter(|q| ind(d, q) == Some(a)).cloned(),
                            );
                            assert_eq!(Some(p.clone()), best, "greedy = colex-max");
                        }
                    }
                    for (x, px) in lifts.iter().enumerate().step_by(3) {
                        for (y, py) in lifts.iter().enumerate().step_by(5) {
                            let sum: Vec<usize> = px.iter().zip(py).map(|(a, b)| a + b).collect();
                            assert_eq!(ind(d, &sum), Some(x + y));
                        }
                    }
                }
            }
        }
        assert_eq!(lift(1, 2, 1, 0), None, "d ≥ 2");
        assert_eq!(lift(2, 0, 1, 0), None, "r ≥ 1");
        assert_eq!(lift(2, 2, 0, 0), None, "J ≥ 1");
        assert_eq!(lift(2, 70, 1, usize::MAX).map(|p| p.len()), Some(70));
        assert_eq!(ind(2, &[1; 70]), None, "overflow");
    }

    /// Definitions 3.6 and 3.9 on parameter sets with `r ∈ {1, 2, 3}`:
    /// `ind(𝒫) = [0, W_ind]`; the representatives `p(k)` are distinct
    /// members of `𝒫` with `ind p(k) = k`, each the colex-largest preimage;
    /// there are `P^r − W_ind − 1` others, each paired with the
    /// representative of its exponent; and
    /// `lift_{W_syn}(x) + lift_{W_syn}(y) ∈ 𝒫` with exponent `x + y` for
    /// `x < W_iso`, `y < κ` (the entries of Song's matrix `U(X)`, §4).
    #[test]
    fn paper_song_definitions_3_6_3_9_admissible_set() {
        for (n, a, c, b, r) in [
            (4, 4, 1, 3, 1),
            (2, 2, 1, 1, 2),
            (1, 4, 2, 1, 2),
            (1, 2, 1, 1, 3),
        ] {
            let params = GapParams::relaxed(n, a, c, b, r).unwrap();
            let admissible = Admissible::new(&params);
            let (d, digits, w_ind) = (params.radix(), params.digits(), params.w_ind());
            assert_eq!(admissible.digits(), digits);
            assert_eq!(admissible.axes(), r);
            assert_eq!(admissible.len(), digits.pow(u32::try_from(r).unwrap()));
            let all: Vec<Vec<usize>> = (0..admissible.len())
                .map(|i| {
                    (0..r)
                        .map(|h| i / digits.pow(u32::try_from(h).unwrap()) % digits)
                        .collect()
                })
                .collect();
            assert_eq!(all, {
                let mut boxed = boxed(digits - 1, r);
                boxed.sort_by(|x, y| x.iter().rev().cmp(y.iter().rev()));
                boxed
            });
            let exponents: Vec<usize> = all.iter().map(|p| ind(d, p).unwrap()).collect();
            assert_eq!(exponents.iter().max(), Some(&w_ind));
            for k in 0..=w_ind {
                assert!(exponents.contains(&k), "ind is onto [0, W_ind]");
                let rep = admissible.representatives()[k];
                assert_eq!(exponents[rep], k);
                assert_eq!(Some(all[rep].clone()), params.representative(k));
                let best = colex_max(all.iter().filter(|p| ind(d, p) == Some(k)).cloned());
                assert_eq!(Some(all[rep].clone()), best);
            }
            assert_eq!(params.representative(w_ind + 1), None);
            let mut reps = admissible.representatives().to_vec();
            reps.sort_unstable();
            reps.dedup();
            assert_eq!(reps.len(), w_ind + 1, "distinct");
            assert_eq!(admissible.others().len(), admissible.len() - w_ind - 1);
            assert!(admissible.others().windows(2).all(|w| w[0].0 < w[1].0));
            for &(i, rep) in admissible.others() {
                assert!(!admissible.representatives().contains(&i));
                assert_eq!(rep, admissible.representatives()[exponents[i]]);
            }
            if r == 1 {
                assert!(admissible.others().is_empty());
            }
            let w_syn = params.w_syn();
            for x in 0..params.w_iso() {
                for y in 0..params.kappa() {
                    let lx = lift(d, r, w_syn, x).unwrap();
                    let ly = lift(d, r, w_syn, y).unwrap();
                    let sum: Vec<usize> = lx.iter().zip(&ly).map(|(a, b)| a + b).collect();
                    assert!(sum.iter().all(|&digit| digit < digits), "in 𝒫");
                    assert_eq!(ind(d, &sum), Some(x + y));
                }
            }
        }
    }
}
