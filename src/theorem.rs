//! The parameters of Theorem 4.1: the near-quadratic gap.
//!
//! Theorem 4.1 instantiates Construction 4.2 with the gap reduction (Song's
//! construction of Lemma 3.16) and chooses every parameter as a function of
//! `ε`. This module computes all of them, exactly, from the formulas of the
//! paper:
//!
//! | Quantity | Formula | Where |
//! |---|---|---|
//! | `d` | least power of two `≥ v^B` | Lemma 3.16 |
//! | `q` | least power of two `≥ 12 r d v²` | Lemma 3.16 |
//! | `M`, `k`, `K` | `(v+1)² q^{r+1}`, `(v+1)² q`, `⌈¾ q d^r⌉` | Lemma 3.16 |
//! | `T` | `M q^a` | §4.1 |
//! | `h`, `τ` | `⌈⌈log(n+2)⌉²/λ⌉`, `h⌈λ/w⌉` | §4.1 |
//! | `D` | least power of two `≥ max{2, T/(kτ)}` | §4.1 |
//! | `η` | `(Br − 3)/((B+2)(r+1+a) + 2)` | §4.4 |
//! | `r`, `B` | least `r` with `r/(r+1+a) > 1−ε`, then least `B ≥ 3` with `η > 1−ε` | §4.4 |
//!
//! The security of Theorem 4.1 needs `T^{2−ε} ≤ KD/16`: then every adversary
//! making at most `⌊T^{2−ε}⌋` queries has advantage below `2^{−K}`. Section 4.4
//! proves that this holds for all large enough `n`. [`Theorem41::covers`]
//! certifies it for concrete parameters with integer arithmetic. Lean proves
//! the certificate sound (`MerkleWE.Inputs.rpow_le_of_certificate`), and
//! `tests/lean_correspondence.rs` checks this module against values computed
//! by the Lean definitions.
//!
//! # Exact arithmetic
//!
//! `d` and `q` are powers of two, so every quantity is `c · 2^e` with a small
//! odd `c` ([`Pow2Multiple`]), even when it has thousands of bits. Only
//! `⌈log2 v^B⌉` needs big-integer arithmetic, done internally.
//!
//! # The reduction itself
//!
//! [`crate::gap::GapReduction`] implements the reduction as paper App. A.1
//! specifies it. For a given `(v, r, B)`,
//! [`crate::gap::GapParams::lemma_3_16`] has exactly the `M` and `k`
//! computed here, the extension degree `c = ⌈v / log₂ q⌉`
//! ([`GapThresholds::ext_degree`]), and a soundness threshold
//! `R₀ = κ(q − W_deg) ≥ K`. These numbers also show why Theorem 4.1 is a
//! feasibility result. At `ε = ½` the first parameters this module
//! certifies have `v = 2^16` and ciphertexts of about `2^1400` puzzles (see
//! `examples/theorem_4_1.rs`). So `GapReduction` is exercised at the smallest
//! parameters satisfying Song's hypotheses,
//! [`crate::gap::GapParams::toy`].

use crate::Error;
use crate::params::Params;

/// The exact positive integer `coeff · 2^exp`, with `coeff` odd.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pow2Multiple {
    coeff: u128,
    exp: u64,
}

impl Pow2Multiple {
    /// `coeff · 2^exp`, normalized so that the coefficient is odd.
    ///
    /// # Panics
    ///
    /// Panics if `coeff` is zero or the exponent overflows.
    #[must_use]
    pub fn new(coeff: u128, exp: u64) -> Self {
        assert!(coeff > 0, "Pow2Multiple is positive");
        let shift = coeff.trailing_zeros();
        Self {
            coeff: coeff >> shift,
            exp: exp
                .checked_add(u64::from(shift))
                .expect("exponent overflow"),
        }
    }

    /// The odd coefficient.
    #[must_use]
    pub const fn coeff(self) -> u128 {
        self.coeff
    }

    /// The exponent of two.
    #[must_use]
    pub const fn exp(self) -> u64 {
        self.exp
    }

    /// The value, if it fits in a `u128`.
    #[must_use]
    pub fn to_u128(self) -> Option<u128> {
        let exp = u32::try_from(self.exp).ok()?;
        self.coeff
            .checked_mul(1u128.checked_shl(exp)?)
            .filter(|&x| x >> exp == self.coeff)
    }

    /// `⌊log2(self)⌋`.
    #[must_use]
    pub fn floor_log2(self) -> u64 {
        u64::from(self.coeff.ilog2()) + self.exp
    }

    /// `⌈log2(self)⌉`.
    #[must_use]
    pub fn ceil_log2(self) -> u64 {
        u64::from(ceil_log2_u128(self.coeff)) + self.exp
    }
}

impl core::fmt::Display for Pow2Multiple {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}·2^{}", self.coeff, self.exp)
    }
}

/// `⌈log2 x⌉` for `x ≥ 1`.
fn ceil_log2_u128(x: u128) -> u32 {
    if x <= 1 {
        0
    } else {
        u128::BITS - (x - 1).leading_zeros()
    }
}

/// `⌈log2 v^b⌉` for `v ≥ 1`, exactly, with a little-endian limb product.
// Truncating `product` keeps its low limb, by design; `carry < 2^64` since
// `product < 2^128`.
#[allow(clippy::cast_possible_truncation)]
fn ceil_log2_pow(v: u64, b: u32) -> u64 {
    if v.is_power_of_two() {
        return u64::from(v.ilog2()) * u64::from(b);
    }
    if b == 0 {
        return 0;
    }
    let mut limbs: alloc::vec::Vec<u64> = alloc::vec![1];
    for _ in 0..b {
        let mut carry = 0u128;
        for limb in &mut limbs {
            let product = u128::from(*limb) * u128::from(v) + carry;
            *limb = product as u64;
            carry = product >> 64;
        }
        if carry > 0 {
            limbs.push(carry as u64);
        }
    }
    // v has an odd factor above 1 and b ≥ 1, so v^b is not a power of two
    // and ⌈log2⌉ = ⌊log2⌋ + 1.
    let top = limbs.last().copied().unwrap_or(1);
    (limbs.len() as u64 - 1) * 64 + u64::from(top.ilog2()) + 1
}

/// `ε = num/den` with `0 < num < den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Epsilon {
    num: u32,
    den: u32,
}

impl Epsilon {
    /// The rational `num/den`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] unless `0 < num < den`.
    pub const fn new(num: u32, den: u32) -> Result<Self, Error> {
        if 0 < num && num < den {
            Ok(Self { num, den })
        } else {
            Err(Error::InvalidParameters)
        }
    }

    /// The numerator.
    #[must_use]
    pub const fn num(self) -> u32 {
        self.num
    }

    /// The denominator.
    #[must_use]
    pub const fn den(self) -> u32 {
        self.den
    }
}

/// The thresholds of the gap reduction (Lemma 3.16), for `v` variables and
/// integers `r ≥ 1`, `B ≥ 3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GapThresholds {
    v: u64,
    r: u32,
    b: u32,
    log2_d: u64,
    log2_q: u64,
}

impl GapThresholds {
    /// The thresholds for `v ≥ 2` variables, `r ≥ 1` and `B ≥ 3`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] if an input is out of range or an
    /// exponent overflows.
    pub fn new(v: u64, r: u32, b: u32) -> Result<Self, Error> {
        if v < 2 || r < 1 || b < 3 {
            return Err(Error::InvalidParameters);
        }
        let log2_d = ceil_log2_pow(v, b);
        // q = least power of two ≥ 12 r d v² = 2^{log2 d} · 12 r v².
        let rest = 12u128 * u128::from(r) * u128::from(v) * u128::from(v);
        let log2_q = log2_d + u64::from(ceil_log2_u128(rest));
        Ok(Self {
            v,
            r,
            b,
            log2_d,
            log2_q,
        })
    }

    /// `log2 d`, where `d` is the least power of two `≥ v^B`.
    #[must_use]
    pub const fn log2_d(&self) -> u64 {
        self.log2_d
    }

    /// `log2 q`, where `q` is the least power of two `≥ 12 r d v²`.
    #[must_use]
    pub const fn log2_q(&self) -> u64 {
        self.log2_q
    }

    /// `c = ⌈v / log2 q⌉`, the degree `[E : K]` of Song's extension field
    /// (Song, proof of Theorem 7.1; paper App. A.1). It is 1 unless `v` is
    /// large: for `B = 3` it first exceeds 1 at about `v = 32`.
    #[must_use]
    pub const fn ext_degree(&self) -> u64 {
        self.v.div_ceil(self.log2_q)
    }

    fn v_plus_one_squared(&self) -> u128 {
        let w = u128::from(self.v) + 1;
        w * w
    }

    /// `M = (v+1)² q^{r+1}`, the number of columns.
    #[must_use]
    pub fn columns(&self) -> Pow2Multiple {
        Pow2Multiple::new(
            self.v_plus_one_squared(),
            (u64::from(self.r) + 1) * self.log2_q,
        )
    }

    /// `k = (v+1)² q`, the completeness threshold.
    #[must_use]
    pub fn completeness_bound(&self) -> Pow2Multiple {
        Pow2Multiple::new(self.v_plus_one_squared(), self.log2_q)
    }

    /// `K = ⌈¾ q d^r⌉ = 3 · 2^{log2 q + r·log2 d − 2}`, the soundness
    /// threshold. The formula is exact because `q ≥ 4`.
    #[must_use]
    pub fn soundness_bound(&self) -> Pow2Multiple {
        Pow2Multiple::new(3, self.log2_q + u64::from(self.r) * self.log2_d - 2)
    }

    /// The gap `K/k = 3 · 2^{r·log2 d − 2} / (v+1)²`, as a numerator and a
    /// denominator.
    #[must_use]
    pub fn gap(&self) -> (Pow2Multiple, u128) {
        (
            Pow2Multiple::new(3, u64::from(self.r) * self.log2_d - 2),
            self.v_plus_one_squared(),
        )
    }

    /// `(v, r, B)`.
    #[must_use]
    pub const fn inputs(&self) -> (u64, u32, u32) {
        (self.v, self.r, self.b)
    }
}

/// The inputs to Theorem 4.1's parameter choice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Theorem41Inputs {
    /// `v = Θ(n)`, the number of variables of the reduction.
    pub v: u64,
    /// `n`, the input length.
    pub n: u64,
    /// `r ≥ 1`.
    pub r: u32,
    /// `B ≥ 3`.
    pub b: u32,
    /// `a ≥ 1`, the running-time exponent of Lemma 3.16. The paper leaves
    /// this absolute constant unspecified.
    pub a: u32,
    /// `λ`, the oracle output length in bits.
    pub tag_bits: u32,
    /// `w`, the word length of the cost model in bits.
    pub word_bits: u32,
}

impl Theorem41Inputs {
    /// Inputs with `n = v`, `λ = 128` and `w = 64`.
    #[must_use]
    pub const fn new(v: u64, r: u32, b: u32, a: u32) -> Self {
        Self {
            v,
            n: v,
            r,
            b,
            a,
            tag_bits: 128,
            word_bits: 64,
        }
    }
}

/// All parameters of Theorem 4.1 for concrete inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Theorem41 {
    inputs: Theorem41Inputs,
    thresholds: GapThresholds,
    hashes: u64,
    key_test_cost: u64,
    log2_keys: u64,
}

impl Theorem41 {
    /// Computes the parameters of Section 4.1.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] if an input is out of range
    /// (`v ≥ 2`, `r ≥ 1`, `B ≥ 3`, `a ≥ 1`, `λ, w ≥ 1`) or an exponent
    /// overflows.
    pub fn new(inputs: Theorem41Inputs) -> Result<Self, Error> {
        let Theorem41Inputs {
            v,
            n,
            r,
            b,
            a,
            tag_bits,
            word_bits,
        } = inputs;
        if a < 1 || tag_bits < 1 || word_bits < 1 {
            return Err(Error::InvalidParameters);
        }
        let thresholds = GapThresholds::new(v, r, b)?;
        // h = ⌈⌈log2(n + 2)⌉² / λ⌉ and τ = h ⌈λ / w⌉.
        let log_n = u64::from(ceil_log2_u128(u128::from(n) + 2));
        let hashes = (log_n * log_n).div_ceil(u64::from(tag_bits));
        let key_test_cost = hashes * u64::from(tag_bits.div_ceil(word_bits));
        // T/(kτ) = 2^{(r+a) log2 q} / τ, so D = 2^{max(1, (r+a) log2 q − ⌊log2 τ⌋)}.
        let exp = u64::from(r + a)
            .checked_mul(thresholds.log2_q)
            .ok_or(Error::InvalidParameters)?;
        let log2_keys = exp.saturating_sub(u64::from(key_test_cost.ilog2())).max(1);
        Ok(Self {
            inputs,
            thresholds,
            hashes,
            key_test_cost,
            log2_keys,
        })
    }

    /// The inputs.
    #[must_use]
    pub const fn inputs(&self) -> Theorem41Inputs {
        self.inputs
    }

    /// The thresholds `M`, `k`, `K` of Lemma 3.16.
    #[must_use]
    pub const fn thresholds(&self) -> &GapThresholds {
        &self.thresholds
    }

    /// `T = M q^a`, the running time of encryption and decryption (in word
    /// operations, up to a constant factor).
    #[must_use]
    pub fn running_time(&self) -> Pow2Multiple {
        let m = self.thresholds.columns();
        Pow2Multiple::new(
            m.coeff,
            m.exp + u64::from(self.inputs.a) * self.thresholds.log2_q,
        )
    }

    /// `h`, the number of check hashes per puzzle.
    #[must_use]
    pub const fn hashes(&self) -> u64 {
        self.hashes
    }

    /// `τ = h⌈λ/w⌉`, the cost of testing one key.
    #[must_use]
    pub const fn key_test_cost(&self) -> u64 {
        self.key_test_cost
    }

    /// `log2 D`.
    #[must_use]
    pub const fn log2_keys(&self) -> u64 {
        self.log2_keys
    }

    /// `⌊KD/16⌋`, the query budget of Lemma 3.11. Every adversary within it
    /// has advantage below `2^{−K}` on a false statement.
    #[must_use]
    pub fn query_budget(&self) -> Pow2Multiple {
        let k = self.thresholds.soundness_bound();
        let exp = k.exp + self.log2_keys;
        if exp >= 4 {
            Pow2Multiple::new(k.coeff, exp - 4)
        } else {
            // Not reached for valid inputs (log2 q ≥ 7), but exact anyway.
            Pow2Multiple::new(((k.coeff << exp) / 16).max(1), 0)
        }
    }

    /// `η = (Br − 3)/((B+2)(r+1+a) + 2)`, unreduced, as `(numerator,
    /// denominator)`. The numerator saturates at zero.
    #[must_use]
    pub fn eta(&self) -> (u64, u64) {
        let Theorem41Inputs { r, b, a, .. } = self.inputs;
        (
            (u64::from(b) * u64::from(r)).saturating_sub(3),
            degree(r, b, a),
        )
    }

    /// Certifies `T^{2−ε} ≤ KD/16` with integers:
    /// `(2 − ε)·⌈log2 T⌉ ≤ ⌊log2 ⌊KD/16⌋⌋`.
    ///
    /// When this returns `true`, every adversary making at most `⌊T^{2−ε}⌋`
    /// queries is within the budget of Lemma 3.11 (Lean:
    /// `MerkleWE.Inputs.rpow_le_of_certificate`). The certificate is sufficient but
    /// not necessary.
    #[must_use]
    pub fn covers(&self, eps: Epsilon) -> bool {
        let lhs = u128::from(2 * eps.den - eps.num) * u128::from(self.running_time().ceil_log2());
        let rhs = u128::from(eps.den) * u128::from(self.query_budget().floor_log2());
        lhs <= rhs
    }

    /// A lower bound on `−log2` of the correctness error `k(D − 1)2^{−hλ}`
    /// (Section 4.3): `hλ − ⌈log2 k⌉ − log2 D`, saturating at zero.
    #[must_use]
    pub fn correctness_error_bits(&self) -> u64 {
        (self.hashes * u64::from(self.inputs.tag_bits))
            .saturating_sub(self.thresholds.completeness_bound().ceil_log2() + self.log2_keys)
    }

    /// The puzzle parameters `(D, h, λ)` as [`Params`].
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidParameters`] if they are outside the ranges
    /// [`Params`] supports, as they are for every `v ≥ 2` (`D` alone has
    /// hundreds of bits).
    pub fn puzzle_params(&self) -> Result<Params, Error> {
        let too_big = Error::InvalidParameters;
        let tag_bits = self.inputs.tag_bits;
        if !tag_bits.is_multiple_of(8) {
            return Err(too_big);
        }
        Params::new(
            u8::try_from(self.log2_keys).map_err(|_| too_big)?,
            u8::try_from(self.hashes).map_err(|_| too_big)?,
            u8::try_from(tag_bits / 8).map_err(|_| too_big)?,
        )
    }
}

/// `(B+2)(r+1+a) + 2`, the degree of `T` in `v` up to lower-order terms
/// (Section 4.4).
#[must_use]
pub fn degree(r: u32, b: u32, a: u32) -> u64 {
    (u64::from(b) + 2) * (u64::from(r) + 1 + u64::from(a)) + 2
}

/// The least `r ≥ 1` with `r/(r+1+a) > 1 − ε` (Section 4.4):
/// `⌊(den − num)(1 + a)/num⌋ + 1`.
#[must_use]
pub fn choose_r(eps: Epsilon, a: u32) -> u32 {
    let (num, den) = (u64::from(eps.num), u64::from(eps.den));
    let r = (den - num) * (1 + u64::from(a)) / num + 1;
    u32::try_from(r).unwrap_or(u32::MAX)
}

/// The least `B ≥ 3` with `η = (Br − 3)/((B+2)(r+1+a) + 2) > 1 − ε`, or `None`
/// if no `B` works because `r/(r+1+a) ≤ 1 − ε` (Section 4.4).
#[must_use]
pub fn choose_b(eps: Epsilon, a: u32, r: u32) -> Option<u32> {
    let (num, den) = (i128::from(eps.num), i128::from(eps.den));
    let (r, a) = (i128::from(r), i128::from(a));
    // η > 1 − ε  ⇔  B · c₁ > 3·den + 2(den − num)(r + 2 + a).
    let c1 = r * num - (den - num) * (1 + a);
    if c1 <= 0 {
        return None;
    }
    let rhs = 3 * den + 2 * (den - num) * (r + 2 + a);
    u32::try_from((rhs / c1 + 1).max(3)).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lemma 3.16 at the smallest sizes: `K < k` for `v = 2`, and only
    /// `K/k ≈ 1.92` for `v = 4`, with `M ≈ 6.7 · 10⁹` columns.
    #[test]
    fn paper_lemma_3_16_thresholds() {
        let s = GapThresholds::new(4, 1, 3).unwrap();
        assert_eq!((s.log2_d(), s.log2_q()), (6, 14));
        assert_eq!(s.columns().to_u128(), Some(6_710_886_400));
        assert_eq!(s.completeness_bound().to_u128(), Some(409_600));
        assert_eq!(s.soundness_bound().to_u128(), Some(786_432));
        assert_eq!(s.ext_degree(), 1, "c = ⌈4/14⌉");
        assert_eq!(
            GapThresholds::new(32, 1, 3).unwrap().ext_degree(),
            2,
            "⌈32/29⌉"
        );

        let s = GapThresholds::new(2, 1, 3).unwrap();
        assert_eq!(s.columns(), Pow2Multiple::new(9, 18));
        assert_eq!(s.completeness_bound().to_u128(), Some(4608));
        assert_eq!(s.soundness_bound().to_u128(), Some(3072));

        assert_eq!(GapThresholds::new(1, 1, 3), Err(Error::InvalidParameters));
        assert_eq!(GapThresholds::new(4, 0, 3), Err(Error::InvalidParameters));
        assert_eq!(GapThresholds::new(4, 1, 2), Err(Error::InvalidParameters));
    }

    /// Section 4.1 for `v = n = 4`, `a = 1`, `λ = 128`, `w = 64`.
    #[test]
    fn paper_section_4_1_parameters() {
        let t = Theorem41::new(Theorem41Inputs::new(4, 1, 3, 1)).unwrap();
        assert_eq!((t.hashes(), t.key_test_cost(), t.log2_keys()), (1, 2, 27));
        assert_eq!(t.query_budget(), Pow2Multiple::new(3, 41));
        assert_eq!(t.eta(), (0, 17));
        assert_eq!(t.running_time(), Pow2Multiple::new(25, 42));
        // D = 2^27 still fits `Params` (d ≤ 48); larger `v` do not.
        assert_eq!(t.puzzle_params().map(|p| p.log2_keys()), Ok(27));
        let big = Theorem41::new(Theorem41Inputs::new(16, 3, 19, 1)).unwrap();
        assert_eq!(big.puzzle_params(), Err(Error::InvalidParameters));
    }

    /// Section 4.4: for ε = ½ and a = 1, the least r is 3 and then the least
    /// B is 19.
    #[test]
    fn paper_section_4_4_choice() {
        let half = Epsilon::new(1, 2).unwrap();
        assert_eq!(choose_r(half, 1), 3);
        assert_eq!(choose_b(half, 1, 3), Some(19));
        assert_eq!(choose_b(half, 1, 2), None);
        // Each choice is the least one satisfying its inequality.
        for a in 1..4 {
            for (num, den) in [(1, 2), (1, 3), (1, 10), (9, 10)] {
                let eps = Epsilon::new(num, den).unwrap();
                let r = choose_r(eps, a);
                let ok_r = |r: u32| {
                    u64::from(r) * u64::from(den)
                        > u64::from(den - num) * (u64::from(r) + 1 + u64::from(a))
                };
                assert!(ok_r(r) && (r == 1 || !ok_r(r - 1)));
                let b = choose_b(eps, a, r).unwrap();
                let ok_b = |b: u32| {
                    u128::from(den) * u128::from((u64::from(b) * u64::from(r)).saturating_sub(3))
                        > u128::from(den - num) * u128::from(degree(r, b, a))
                };
                assert!(
                    ok_b(b) && (b == 3 || !ok_b(b - 1)),
                    "ε = {num}/{den}, a = {a}"
                );
            }
        }
    }

    /// The introduction's "degree at least 72 for ε = ½" is the minimum of
    /// `(B+2)(r+1+a) + 2` over all valid `(r, B)` with `a = 1`, reached at
    /// `(r, B) = (5, 8)` and `(8, 5)`.
    #[test]
    fn paper_intro_degree_72() {
        let half = Epsilon::new(1, 2).unwrap();
        let best = (1..=40)
            .filter_map(|r| choose_b(half, 1, r).map(|b| degree(r, b, 1)))
            .min();
        assert_eq!(best, Some(72));
        assert_eq!(degree(5, 8, 1), 72);
        assert_eq!(degree(8, 5, 1), 72);
    }

    #[test]
    fn ceil_log2_pow_matches_direct_computation() {
        for v in 1u64..40 {
            for b in 0u32..20 {
                if let Some(x) = u128::from(v).checked_pow(b) {
                    assert_eq!(
                        ceil_log2_pow(v, b),
                        u64::from(ceil_log2_u128(x)),
                        "v = {v}, b = {b}"
                    );
                }
            }
        }
        // 3^100 has 159 bits and is not a power of two.
        assert_eq!(ceil_log2_pow(3, 100), 159);
    }

    #[test]
    fn pow2_multiples_are_normalized() {
        assert_eq!(Pow2Multiple::new(12, 3), Pow2Multiple::new(3, 5));
        assert_eq!(Pow2Multiple::new(3, 5).to_u128(), Some(96));
        assert_eq!(Pow2Multiple::new(3, 127).to_u128(), None);
        assert_eq!(Pow2Multiple::new(5, 2).floor_log2(), 4);
        assert_eq!(Pow2Multiple::new(5, 2).ceil_log2(), 5);
        assert_eq!(Pow2Multiple::new(1, 9).ceil_log2(), 9);
    }
}
