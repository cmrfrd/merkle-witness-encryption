//! Decoding a solution into a satisfying assignment (paper Appendix A.2).
//!
//! For a solution lighter than `R₀`, the proof of Song's Lemma 6.2
//! (Lemma 5.3 and Eq. (8)) gives a nonempty set `Ξ ⊆ E` of fewer than `κ`
//! encodings of roots of the forms with `m_j = u_{0,0,j} = Σ_{ξ∈Ξ} ξ^j` for
//! `0 ≤ j ≤ 2κ − 3`. The `2κ − 2 ≥ 2|Ξ|` moments determine
//! `P_Ξ = Π_{ξ∈Ξ} (X − ξ)`, the least-degree monic polynomial annihilating
//! the window, so its roots are exactly `Ξ`.

use alloc::vec;
use alloc::vec::Vec;

use super::GapParams;
use super::field::Ext;
use super::system::{label_weight, lagrange_at_zeta, split_column};
use crate::syndrome::is_strictly_increasing;

/// The largest `κ` the decoder accepts: it computes `2κ − 2` moments and
/// runs Berlekamp–Massey on them, in `O(κ²)` operations. Every instance of
/// Lemma 3.16 whose column count fits a `u64` has `κ ≤ 2^20`, with equality
/// at `(v, r, B) = (4, 1, 10)` and `(4, 2, 5)`.
pub(crate) const MAX_DECODE_KAPPA: usize = 1 << 20;

/// The moments `m_j = u_{0,0,j} = Σ μ_j(ℓ, s)` over the solution's columns
/// `T_{0,0,ℓ,s}`, for `0 ≤ j ≤ 2κ − 3`, where
/// `μ_j(ℓ, s) = ℓ_s(ζ) w_ℓ(p(j))` (App. A.2 step 1: interpolation and
/// evaluation, Definitions 3.7 and 3.9). Returns `None` unless the solution
/// is a sorted list of distinct columns below `M`, or if
/// `κ > MAX_DECODE_KAPPA`.
pub(crate) fn moments(params: &GapParams, ext: Ext, solution: &[usize]) -> Option<Vec<u64>> {
    if !is_strictly_increasing(solution)
        || solution.last().is_some_and(|&c| c >= params.columns())
        || params.kappa() > MAX_DECODE_KAPPA
    {
        return None;
    }
    let count = 2 * params.kappa() - 2;
    // `2κ − 3 ≤ W_ind`, so every representative exists. For `r = 1`,
    // `p(j) = (j)` and `w_ℓ(p(j)) = ℓ^j`, computed incrementally below.
    let representatives: Vec<Vec<usize>> = if params.axes() == 1 {
        Vec::new()
    } else {
        (0..count)
            .map(|j| params.representative(j))
            .collect::<Option<_>>()?
    };
    let mut at_zeta: Vec<Option<u64>> = vec![None; params.field_order()];
    let mut out = vec![0u64; count];
    for &column in solution {
        let (s, lambda, i, j) = split_column(params, column);
        if i != 0 || j != 0 {
            continue;
        }
        // `s < q ≤ 2^16`.
        let point = u32::try_from(s).ok()?;
        let lz = *at_zeta[s].get_or_insert_with(|| lagrange_at_zeta(ext, point));
        if lz == 0 {
            continue;
        }
        if params.axes() == 1 {
            // `λ < q ≤ 2^16` is the label's only coordinate.
            let label = u32::try_from(lambda).ok()?;
            let mut power = 1;
            for m in &mut out {
                *m ^= ext.scale(power, lz);
                power = ext.base().mul(power, label);
            }
            continue;
        }
        for (m, p) in out.iter_mut().zip(&representatives) {
            *m ^= ext.scale(label_weight(ext, lambda, p), lz);
        }
    }
    Some(out)
}

/// The candidate encodings: the distinct roots in `E`, in increasing order,
/// of the least-degree monic annihilator of the moments (App. A.2 steps 2
/// and 3), found by Berlekamp–Massey.
///
/// Returns `None` if the solution is malformed or the linear complexity `L`
/// of the moments is not in `1 ≤ L < κ`. Reversing the connection
/// polynomial padded to `L + 1` coefficients gives the annihilator even when
/// `0 ∈ Ξ`.
pub(crate) fn candidates(params: &GapParams, ext: Ext, solution: &[usize]) -> Option<Vec<u64>> {
    let moments = moments(params, ext, solution)?;
    let (length, connection) = ext.berlekamp_massey(&moments);
    if length == 0 || length >= params.kappa() {
        return None;
    }
    // X^L C(1/X): monic, since C(0) = 1.
    let reversed: Vec<u64> = connection.into_iter().rev().collect();
    Some(ext.roots(&reversed))
}

/// The assignments `x = enc⁻¹(ξ)` of the candidates `ξ` (App. A.2 step 4):
/// `x_i` is bit `i − 1` of `ξ`. Candidates with a bit at or above `n` set
/// are not encodings and are skipped.
pub(crate) fn assignments(
    params: &GapParams,
    ext: Ext,
    solution: &[usize],
) -> Option<impl Iterator<Item = Vec<bool>>> {
    let vars = params.vars();
    let n = u32::try_from(vars).ok()?;
    Some(
        candidates(params, ext, solution)?
            .into_iter()
            .filter(move |&xi| xi.checked_shr(n).unwrap_or(0) == 0)
            .map(move |xi| (0..vars).map(|i| (xi >> i) & 1 == 1).collect()),
    )
}
