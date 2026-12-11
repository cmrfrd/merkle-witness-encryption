//! The fields of Song's construction and polynomials over the extension
//! (Song, proof of Theorem 7.1 and §3.4; paper Appendix A.2).
//!
//! * `K = 𝔽_q = GF(2^a)` ([`Gf2a`]): elements are `u32`s in the polynomial
//!   basis `1, ω, …, ω^{a−1}`, reduced modulo the least irreducible
//!   polynomial of degree `a` (as an integer) with an odd constant term.
//! * `E = K[T]/(h)` ([`Ext`]) with `c = [E : K] ∈ {1, 2, 3}` and
//!   `ζ = T mod h`: elements are packed `u64`s, with the `K`-coefficient of
//!   `ζ^j` in bits `[ja, ja + a)`. Here `h` is the least monic irreducible
//!   polynomial of degree `c` over `K` in the order of `Σ_{j<c} h_j q^j`.
//!   For `c = 1` that is `h = T`, so `E = K` and `ζ = 0`.
//!
//! With this packing, bit `i − 1` of an element is its coordinate on the
//! product basis element `y_i = ω^l ζ^j` (`i − 1 = ja + l`) of the standard
//! bases of `K` over `𝔽₂` and of `E` over `K` (Song, proof of Theorem 7.1).
//! So `enc(x) = Σ x_i y_i` (Song §3.4) is the integer `Σ x_i 2^{i−1}`, and
//! expanding an `E`-valued linear condition over `𝔽₂` (Lemma 3.12) reads off
//! bits.
//!
//! Polynomials over `E` are coefficient vectors, constant term first, with
//! no trailing zeros. They support the decoder of paper Appendix A.2:
//! Berlekamp–Massey and deterministic root finding by Berlekamp's trace
//! algorithm.

use alloc::vec;
use alloc::vec::Vec;

/// The largest supported `a = log2 q`.
pub(crate) const MAX_LOG2_Q: u32 = 16;
/// The largest supported extension degree `c`: irreducibility is tested by
/// the absence of roots in `K`, which is exact only for `c ≤ 3`.
pub(crate) const MAX_EXT_DEGREE: u32 = 3;

/// `K = GF(2^a)` in the polynomial basis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Gf2a {
    log2_q: u32,
    /// The defining polynomial, including its leading term `x^a`.
    modulus: u32,
}

impl Gf2a {
    /// `GF(2^a)` for `1 ≤ a ≤ 16`, with the least-integer irreducible
    /// modulus of degree `a` with an odd constant term.
    pub(crate) fn new(log2_q: u32) -> Option<Self> {
        if !(1..=MAX_LOG2_Q).contains(&log2_q) {
            return None;
        }
        let top = 1u32 << log2_q;
        let modulus = (top + 1..top << 1)
            .step_by(2)
            .find(|&p| gf2_irreducible(u64::from(p)))?;
        Some(Self { log2_q, modulus })
    }

    /// The defining polynomial, as an integer with bit `a` set.
    #[cfg(test)]
    pub(crate) const fn modulus(self) -> u32 {
        self.modulus
    }

    /// `q = 2^a`.
    pub(crate) const fn order(self) -> u32 {
        1 << self.log2_q
    }

    /// `x · y`, by shift-and-add.
    pub(crate) fn mul(self, x: u32, y: u32) -> u32 {
        let top = self.order();
        let (mut x, mut y, mut acc) = (x, y, 0);
        while y != 0 {
            if y & 1 == 1 {
                acc ^= x;
            }
            y >>= 1;
            x <<= 1;
            if x & top != 0 {
                x ^= self.modulus;
            }
        }
        acc
    }

    /// `x^e`, with `0⁰ = 1`.
    pub(crate) fn pow(self, x: u32, e: u64) -> u32 {
        let (mut base, mut e, mut acc) = (x, e, 1);
        while e != 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        acc
    }

    /// `x^{q−2}`: the inverse of a nonzero `x`, and `0` for `x = 0`.
    #[cfg(test)]
    pub(crate) fn inv(self, x: u32) -> u32 {
        self.pow(x, u64::from(self.order()) - 2)
    }
}

/// Returns `true` if the `𝔽₂`-polynomial `p` (bit `i` is the coefficient of
/// `x^i`, `p ≠ 0`) is irreducible, by trial division.
fn gf2_irreducible(p: u64) -> bool {
    let degree = p.ilog2();
    (1..=degree / 2).all(|dg| ((1u64 << dg)..(1u64 << (dg + 1))).all(|g| gf2_rem(p, g) != 0))
}

/// `a mod b` for `𝔽₂`-polynomials, `b ≠ 0`.
fn gf2_rem(mut a: u64, b: u64) -> u64 {
    let db = b.ilog2();
    while a != 0 && a.ilog2() >= db {
        a ^= b << (a.ilog2() - db);
    }
    a
}

/// `E = K[T]/(h)` with `h` monic of degree `c ∈ {1, 2, 3}`, irreducible for
/// the instances [`Ext::new`] returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Ext {
    k: Gf2a,
    degree: u32,
    /// `h_0, …, h_{c−1}`; `h = T^c + Σ_{j<c} h_j T^j`. Unused entries are 0.
    low: [u32; MAX_EXT_DEGREE as usize],
    /// `ζ = T mod h`, packed.
    zeta: u64,
}

impl Ext {
    /// `E = K[T]/(h)` of degree `c ∈ {1, 2, 3}` over `k`, where `h` is the
    /// least monic irreducible polynomial of degree `c` in the order of
    /// `Σ_{j<c} h_j q^j`, starting from `0` (Song, proof of Theorem 7.1,
    /// leaves the choice open). For `c = 1` this is `h = T`; for `c ∈ {2, 3}`
    /// irreducibility is the absence of roots in `K`.
    pub(crate) fn new(k: Gf2a, degree: u32) -> Option<Self> {
        if !(1..=MAX_EXT_DEGREE).contains(&degree) {
            return None;
        }
        let q = u64::from(k.order());
        let candidates = q.checked_pow(degree)?;
        (0..candidates)
            .filter_map(|index| {
                let mut low = [0u32; MAX_EXT_DEGREE as usize];
                let mut rest = index;
                for coefficient in low.iter_mut().take(degree as usize) {
                    // `rest % q < q ≤ 2^16`.
                    *coefficient = u32::try_from(rest % q).ok()?;
                    rest /= q;
                }
                Some(Self::with_modulus(k, degree, &low[..degree as usize]))
            })
            .find(|candidate| candidate.degree == 1 || !candidate.has_root_in_base())
    }

    /// The ring `K[T]/(h)` for an arbitrary monic `h` of degree `c ∈ {1, 2,
    /// 3}` with low coefficients `low`; a field only if `h` is irreducible.
    /// `ζ`, the class of `T`, is `h_0` for `c = 1` (since `T ≡ −h_0 = h_0`)
    /// and the packed `T` otherwise.
    pub(crate) fn with_modulus(k: Gf2a, degree: u32, low: &[u32]) -> Self {
        let mut padded = [0u32; MAX_EXT_DEGREE as usize];
        padded[..low.len()].copy_from_slice(low);
        let zeta = if degree == 1 {
            u64::from(padded[0])
        } else {
            1 << k.log2_q
        };
        Self {
            k,
            degree,
            low: padded,
            zeta,
        }
    }

    /// Returns `true` if the modulus `h` has a root in `K`, that is, if
    /// `gcd(h, T^q − T) ≠ 1`, since `T^q − T = Π_{t∈K} (T − t)`.
    ///
    /// `T^q mod h` is computed in the ring `K[T]/(h)` by `a` squarings, which
    /// is valid even when `h` is reducible. The gcd is taken with the
    /// polynomial routines on constants of `K`, whose products and inverses
    /// never involve `h`: for `t ∈ K^×`, `t^{|E|−2} = t^{−1}` because
    /// `q − 1` divides `q^c − 1`.
    pub(crate) fn has_root_in_base(&self) -> bool {
        let power = self.pow(self.zeta, u64::from(self.k.order())) ^ self.zeta;
        let reduced: Vec<u64> = (0..self.degree)
            .map(|j| u64::from(self.coeff(power, j)))
            .collect();
        let modulus: Vec<u64> = self.low[..self.degree as usize]
            .iter()
            .map(|&c| u64::from(c))
            .chain([1])
            .collect();
        self.poly_gcd(&modulus, &reduced).len() > 1
    }

    /// `h(t)` for `t ∈ K`, by Horner's rule.
    #[cfg(test)]
    pub(crate) fn eval_modulus(&self, t: u32) -> u32 {
        (0..self.degree as usize)
            .rev()
            .fold(1, |acc, j| self.k.mul(acc, t) ^ self.low[j])
    }

    /// The base field `K`.
    pub(crate) const fn base(self) -> Gf2a {
        self.k
    }

    /// `c = [E : K]`.
    pub(crate) const fn degree(self) -> u32 {
        self.degree
    }

    /// `ac = [E : 𝔽₂]`, the number of bits of an element.
    pub(crate) const fn bits(self) -> u32 {
        self.k.log2_q * self.degree
    }

    /// The low coefficients `h_0, …, h_{c−1}` of the modulus.
    #[cfg(test)]
    pub(crate) fn modulus_low(self) -> Vec<u32> {
        self.low[..self.degree as usize].to_vec()
    }

    /// `ζ = T mod h`.
    pub(crate) const fn zeta(self) -> u64 {
        self.zeta
    }

    /// The `K`-coefficient of `ζ^j` in `x`.
    // The mask keeps `a ≤ 16` bits, so the value fits in a `u32`.
    #[allow(clippy::cast_possible_truncation)]
    pub(crate) const fn coeff(self, x: u64, j: u32) -> u32 {
        ((x >> (j * self.k.log2_q)) & ((1u64 << self.k.log2_q) - 1)) as u32
    }

    /// The element `Σ_j coeffs[j] ζ^j`, for at most `c` coefficients in `K`.
    pub(crate) fn pack(self, coeffs: &[u32]) -> u64 {
        debug_assert!(coeffs.len() <= self.degree as usize);
        let a = self.k.log2_q;
        (0u32..)
            .zip(coeffs)
            .fold(0, |acc, (j, &c)| acc | (u64::from(c) << (j * a)))
    }

    /// `x · y`: the schoolbook product over `K`, reduced with
    /// `T^c = Σ_{j<c} h_j T^j`. For `c = 1`, `E = K` and this is one
    /// product in `K` of the masked coefficients, as in the general case.
    pub(crate) fn mul(self, x: u64, y: u64) -> u64 {
        if self.degree == 1 {
            return u64::from(self.k.mul(self.coeff(x, 0), self.coeff(y, 0)));
        }
        let c = self.degree as usize;
        let mut product = [0u32; 2 * MAX_EXT_DEGREE as usize - 1];
        for i in 0..self.degree {
            let xi = self.coeff(x, i);
            if xi == 0 {
                continue;
            }
            for j in 0..self.degree {
                product[(i + j) as usize] ^= self.k.mul(xi, self.coeff(y, j));
            }
        }
        for t in (c..2 * c - 1).rev() {
            let top = core::mem::take(&mut product[t]);
            if top != 0 {
                for j in 0..c {
                    product[t - c + j] ^= self.k.mul(top, self.low[j]);
                }
            }
        }
        self.pack(&product[..c])
    }

    /// `x²`.
    pub(crate) fn square(self, x: u64) -> u64 {
        self.mul(x, x)
    }

    /// `k · x` for `k ∈ K`.
    pub(crate) fn scale(self, k: u32, x: u64) -> u64 {
        if self.degree == 1 {
            return u64::from(self.k.mul(k, self.coeff(x, 0)));
        }
        let mut coeffs = [0u32; MAX_EXT_DEGREE as usize];
        for (j, coefficient) in (0..self.degree).zip(&mut coeffs) {
            *coefficient = self.k.mul(k, self.coeff(x, j));
        }
        self.pack(&coeffs[..self.degree as usize])
    }

    /// `x^e`, with `0⁰ = 1`.
    pub(crate) fn pow(self, x: u64, e: u64) -> u64 {
        let (mut base, mut e, mut acc) = (x, e, 1);
        while e != 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.square(base);
            e >>= 1;
        }
        acc
    }

    /// `x^{|E|−2}`: the inverse of a nonzero `x`, and `0` for `x = 0`.
    pub(crate) fn inv(self, x: u64) -> u64 {
        // `ac ≤ 48`, so `2^{ac} − 2` fits in a `u64`.
        self.pow(x, (1u64 << self.bits()) - 2)
    }

    /// `p · q` for polynomials over `E`.
    pub(crate) fn poly_mul(self, p: &[u64], q: &[u64]) -> Vec<u64> {
        if p.is_empty() || q.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u64; p.len() + q.len() - 1];
        for (i, &pi) in p.iter().enumerate() {
            if pi == 0 {
                continue;
            }
            for (j, &qj) in q.iter().enumerate() {
                out[i + j] ^= self.mul(pi, qj);
            }
        }
        trim(&mut out);
        out
    }

    /// Division with remainder `p = quotient · d + remainder`, with
    /// `deg remainder < deg d`. Returns `None` if `d = 0`.
    pub(crate) fn poly_divrem(self, p: &[u64], d: &[u64]) -> Option<(Vec<u64>, Vec<u64>)> {
        let (&lead, _) = d.split_last()?;
        let lead_inv = self.inv(lead);
        let mut remainder = p.to_vec();
        trim(&mut remainder);
        if remainder.len() < d.len() {
            return Some((Vec::new(), remainder));
        }
        let mut quotient = vec![0u64; remainder.len() - d.len() + 1];
        for shift in (0..quotient.len()).rev() {
            let top = remainder[shift + d.len() - 1];
            if top == 0 {
                continue;
            }
            let factor = self.mul(top, lead_inv);
            quotient[shift] = factor;
            for (j, &dj) in d.iter().enumerate() {
                remainder[shift + j] ^= self.mul(factor, dj);
            }
            // The top coefficient cancels in a field. Clearing it explicitly
            // also makes `deg remainder < deg d`, so Euclid's algorithm
            // terminates unconditionally.
            remainder[shift + d.len() - 1] = 0;
        }
        trim(&mut quotient);
        trim(&mut remainder);
        Some((quotient, remainder))
    }

    /// `p mod m`, for `m ≠ 0`; `p` itself if `m = 0`.
    pub(crate) fn poly_rem(self, p: &[u64], m: &[u64]) -> Vec<u64> {
        self.poly_divrem(p, m)
            .map_or_else(|| p.to_vec(), |(_, remainder)| remainder)
    }

    /// `p / lead(p)`; the zero polynomial stays zero.
    pub(crate) fn poly_monic(self, p: &[u64]) -> Vec<u64> {
        let mut out = p.to_vec();
        trim(&mut out);
        if let Some(&lead) = out.last() {
            let lead_inv = self.inv(lead);
            for coefficient in &mut out {
                *coefficient = self.mul(*coefficient, lead_inv);
            }
        }
        out
    }

    /// The monic `gcd(p, q)`, which is `0` only if both are `0`.
    pub(crate) fn poly_gcd(self, first: &[u64], second: &[u64]) -> Vec<u64> {
        let (mut left, mut right) = (first.to_vec(), second.to_vec());
        trim(&mut left);
        trim(&mut right);
        while !right.is_empty() {
            let remainder = self.poly_rem(&left, &right);
            left = right;
            right = remainder;
        }
        self.poly_monic(&left)
    }

    /// `p · q mod m`, for `m ≠ 0`.
    pub(crate) fn poly_mulmod(self, p: &[u64], q: &[u64], m: &[u64]) -> Vec<u64> {
        self.poly_rem(&self.poly_mul(p, q), m)
    }

    /// `p(x)`, by Horner's rule.
    #[cfg(test)]
    pub(crate) fn poly_eval(self, p: &[u64], x: u64) -> u64 {
        p.iter()
            .rev()
            .fold(0, |acc, &coefficient| self.mul(acc, x) ^ coefficient)
    }

    /// The Berlekamp–Massey algorithm over `E`: the shortest linear
    /// recurrence of `seq`, as its linear complexity `t` and its connection
    /// polynomial `C(Z) = 1 + c_1 Z + … + c_t Z^t` (exactly `t + 1`
    /// coefficients, the last possibly zero), so that
    /// `Σ_{i=0}^{t} c_i seq[k − i] = 0` for `t ≤ k < seq.len()`.
    ///
    /// If `2t ≤ seq.len()`, the shortest recurrence is unique.
    pub(crate) fn berlekamp_massey(self, seq: &[u64]) -> (usize, Vec<u64>) {
        let mut connection = vec![1u64];
        let mut previous = vec![1u64];
        let mut length = 0usize;
        let mut shift = 1usize;
        let mut previous_discrepancy = 1u64;
        for (n, &term) in seq.iter().enumerate() {
            let discrepancy = (1..=length).fold(term, |acc, i| {
                acc ^ self.mul(connection.get(i).copied().unwrap_or(0), seq[n - i])
            });
            if discrepancy == 0 {
                shift += 1;
                continue;
            }
            let factor = self.mul(discrepancy, self.inv(previous_discrepancy));
            let saved = connection.clone();
            if connection.len() < previous.len() + shift {
                connection.resize(previous.len() + shift, 0);
            }
            for (k, &b) in previous.iter().enumerate() {
                connection[k + shift] ^= self.mul(factor, b);
            }
            if 2 * length <= n {
                length = n + 1 - length;
                previous = saved;
                previous_discrepancy = discrepancy;
                shift = 1;
            } else {
                shift += 1;
            }
        }
        trim(&mut connection);
        debug_assert!(connection.len() <= length + 1);
        connection.resize(length + 1, 0);
        (length, connection)
    }

    /// The distinct roots of `p` in `E`, in increasing order. The zero
    /// polynomial has no listed roots.
    ///
    /// Deterministic (Berlekamp's trace algorithm, paper App. A.2 step 3):
    /// `g = gcd(p, Z^{2^{ac}} − Z)` is the product of the distinct linear
    /// factors of `p`, and `g` is split by `gcd(g, Tr(y_i Z) mod g)` for
    /// the basis elements `y_i`, where `Tr(y) = Σ_{k<ac} y^{2^k}`. Two
    /// distinct roots differ in `Tr(y_i ·)` for some `i`, because the trace
    /// form is nondegenerate, so every split succeeds.
    pub(crate) fn roots(self, p: &[u64]) -> Vec<u64> {
        let p = self.poly_monic(p);
        if p.len() < 2 {
            return Vec::new();
        }
        let m = self.bits();
        // Z^{2^m} mod p by m squarings.
        let mut power = self.poly_rem(&[0, 1], &p);
        for _ in 0..m {
            power = self.poly_mulmod(&power, &power, &p);
        }
        let split = self.poly_gcd(&p, &poly_add(&power, &[0, 1]));
        let mut roots = Vec::new();
        self.split_linear(&split, 0, &mut roots);
        roots.sort_unstable();
        roots
    }

    /// Appends the roots of the monic, squarefree, fully split `g`, using
    /// basis elements `y_{i+1}` for `i ≥ start`.
    fn split_linear(self, g: &[u64], start: u32, roots: &mut Vec<u64>) {
        match g.len() {
            0 | 1 => {}
            // Monic `Z + g_0` in characteristic two.
            2 => roots.push(g[0]),
            _ => {
                for i in start..self.bits() {
                    let mut power = self.poly_rem(&[0, 1u64 << i], g);
                    let mut trace = power.clone();
                    for _ in 1..self.bits() {
                        power = self.poly_mulmod(&power, &power, g);
                        trace = poly_add(&trace, &power);
                    }
                    let h = self.poly_gcd(g, &trace);
                    if h.len() > 1 && h.len() < g.len() {
                        let Some((rest, _)) = self.poly_divrem(g, &h) else {
                            return;
                        };
                        self.split_linear(&h, i + 1, roots);
                        self.split_linear(&self.poly_monic(&rest), i + 1, roots);
                        return;
                    }
                }
            }
        }
    }
}

/// Drops trailing zero coefficients.
pub(crate) fn trim(p: &mut Vec<u64>) {
    while p.last() == Some(&0) {
        p.pop();
    }
}

/// `p + q` for polynomials over `E`.
pub(crate) fn poly_add(p: &[u64], q: &[u64]) -> Vec<u64> {
    let (long, short) = if p.len() >= q.len() { (p, q) } else { (q, p) };
    let mut out = long.to_vec();
    for (o, &s) in out.iter_mut().zip(short) {
        *o ^= s;
    }
    trim(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;

    use rand_chacha::ChaCha8Rng;
    use rand_core::{Rng, SeedableRng};

    use super::*;

    /// `GF(2^a)` is a field for every `a ≤ 8`: exhaustively, multiplication
    /// is commutative with unit 1 and no zero divisors, inverses are
    /// correct, `x^q = x`, and the multiplication is associative and
    /// distributive. The last two are checked on all triples for `a ≤ 5`,
    /// and on all pairs times every basis element for `a ≤ 8`, which
    /// suffices because both identities are `𝔽₂`-linear in the third
    /// argument.
    #[test]
    fn gf2a_field_axioms_hold_exhaustively() {
        for a in 1..=8 {
            let k = Gf2a::new(a).unwrap();
            let q = k.order();
            assert_eq!(k.modulus() >> a, 1, "modulus has degree a");
            assert_eq!(k.modulus() & 1, 1, "odd constant term");
            for x in 0..q {
                assert_eq!(k.mul(x, 1), x);
                assert_eq!(k.pow(x, u64::from(q)), x, "x^q = x");
                if x != 0 {
                    assert_eq!(k.mul(x, k.inv(x)), 1);
                }
                for y in 0..q {
                    let xy = k.mul(x, y);
                    assert!(xy < q);
                    assert_eq!(xy, k.mul(y, x));
                    assert_eq!(xy == 0, x == 0 || y == 0, "no zero divisors");
                    let zs: Vec<u32> = if a <= 5 {
                        (0..q).collect()
                    } else {
                        (0..a).map(|l| 1 << l).collect()
                    };
                    for z in zs {
                        assert_eq!(k.mul(xy, z), k.mul(x, k.mul(y, z)));
                        assert_eq!(k.mul(x, y ^ z), xy ^ k.mul(x, z));
                    }
                }
            }
        }
        assert_eq!(Gf2a::new(1).unwrap().pow(0, 0), 1, "0⁰ = 1");
        assert!(Gf2a::new(0).is_none());
        assert!(Gf2a::new(17).is_none());
    }

    /// The moduli are the least irreducible polynomials with odd constant
    /// term: `x² + x + 1`, `x³ + x + 1`, `x⁴ + x + 1`, `x⁵ + x² + 1`, and the
    /// AES polynomial `x⁸ + x⁴ + x³ + x + 1`.
    #[test]
    fn gf2a_modulus_known_answers() {
        assert_eq!(Gf2a::new(1).unwrap().modulus(), 0b11);
        assert_eq!(Gf2a::new(2).unwrap().modulus(), 0b111);
        assert_eq!(Gf2a::new(3).unwrap().modulus(), 0b1011);
        assert_eq!(Gf2a::new(4).unwrap().modulus(), 0b1_0011);
        assert_eq!(Gf2a::new(5).unwrap().modulus(), 0b10_0101);
        assert_eq!(Gf2a::new(8).unwrap().modulus(), 0x11b);
        assert_eq!(Gf2a::new(16).unwrap().modulus() >> 16, 1);
    }

    /// Song, proof of Theorem 7.1: `E = K[T]/(h)` with `ζ = T mod h`. Here
    /// `h` is the least monic irreducible polynomial of degree `c`: `c = 1`
    /// gives `h = T`, `E = K` and `ζ = 0`; over `GF(16)` with `c = 2`,
    /// `h = T² + T + ω³`. For `c ∈ {2, 3}` every earlier candidate has a root
    /// in `K`, `E` has no zero divisors (so `h` is irreducible),
    /// `ξ^{q^c} = ξ` for every `ξ`, and `ζ^q ≠ ζ`.
    #[test]
    fn paper_song_theorem_7_1_extension_fields() {
        for a in 1..=6 {
            let k = Gf2a::new(a).unwrap();
            let ext = Ext::new(k, 1).unwrap();
            assert_eq!(ext.modulus_low(), vec![0], "h = T");
            assert_eq!(ext.zeta(), 0, "ζ = 0");
            assert_eq!(ext.bits(), a);
            for x in 0..u64::from(k.order()) {
                for y in 0..u64::from(k.order()) {
                    let product =
                        u64::from(k.mul(u32::try_from(x).unwrap(), u32::try_from(y).unwrap()));
                    assert_eq!(ext.mul(x, y), product, "E = K");
                }
            }
        }
        let k4 = Gf2a::new(4).unwrap();
        let omega = 0b10;
        assert_eq!(
            Ext::new(k4, 2).unwrap().modulus_low(),
            vec![k4.pow(omega, 3), 1],
            "T² + T + ω³"
        );
        assert_eq!(k4.pow(omega, 3), 8);
        let k5 = Gf2a::new(5).unwrap();
        assert_eq!(Ext::new(k5, 2).unwrap().modulus_low(), vec![1, 1], "T²+T+1");
        let k2 = Gf2a::new(2).unwrap();
        assert_eq!(Ext::new(k2, 2).unwrap().modulus_low(), vec![2, 1], "T²+T+ω");
        assert!(Ext::new(k5, 0).is_none());
        assert!(Ext::new(k5, 4).is_none());

        for (a, c) in [
            (1, 2),
            (2, 2),
            (3, 2),
            (4, 2),
            (1, 3),
            (2, 3),
            (3, 3),
            (5, 2),
        ] {
            let k = Gf2a::new(a).unwrap();
            let ext = Ext::new(k, c).unwrap();
            let q = u64::from(k.order());
            let low = ext.modulus_low();
            let eval =
                |h: &[u32], t: u32| (0..c as usize).rev().fold(1, |acc, j| k.mul(acc, t) ^ h[j]);
            assert!((0..k.order()).all(|t| eval(&low, t) != 0), "h has no root");
            assert!((0..k.order()).all(|t| ext.eval_modulus(t) == eval(&low, t)));
            // Every earlier candidate has a root.
            let index = (0..c as usize)
                .rev()
                .fold(0u64, |acc, j| acc * q + u64::from(low[j]));
            for earlier in 0..index {
                let h: Vec<u32> = (0..c)
                    .map(|j| u32::try_from(earlier / q.pow(j) % q).unwrap())
                    .collect();
                assert!((0..k.order()).any(|t| eval(&h, t) == 0));
            }
            assert_eq!(ext.zeta(), 1 << a, "ζ is the packed T");
            let size = 1u64 << ext.bits();
            for x in 0..size {
                assert_eq!(ext.pow(x, size), x, "ξ^{{q^c}} = ξ");
                if x != 0 {
                    assert_eq!(ext.mul(x, ext.inv(x)), 1);
                }
                if ext.bits() <= 6 {
                    for y in 0..size {
                        let xy = ext.mul(x, y);
                        assert_eq!(xy, ext.mul(y, x));
                        assert_eq!(xy == 0, x == 0 || y == 0, "no zero divisors");
                        for l in 0..ext.bits() {
                            let z = 1u64 << l;
                            assert_eq!(ext.mul(xy, z), ext.mul(x, ext.mul(y, z)));
                            assert_eq!(ext.mul(x, y ^ z), xy ^ ext.mul(x, z));
                        }
                    }
                }
            }
            assert_ne!(ext.pow(ext.zeta(), q), ext.zeta(), "ζ ∉ K");
            assert_eq!(
                ext.pow(ext.zeta(), u64::from(c)),
                ext.pack(&low),
                "ζ^c = Σ h_j ζ^j"
            );
        }
    }

    /// The root test `gcd(h, T^q − T) ≠ 1` used to choose `h` agrees with
    /// brute force on every monic candidate of degree 1, 2 or 3 over small
    /// fields.
    #[test]
    fn root_test_matches_brute_force() {
        for (a, c) in [
            (2, 1),
            (4, 1),
            (1, 2),
            (2, 2),
            (3, 2),
            (4, 2),
            (5, 2),
            (1, 3),
            (2, 3),
            (3, 3),
        ] {
            let k = Gf2a::new(a).unwrap();
            let q = k.order();
            for index in 0..q.pow(c) {
                let low: Vec<u32> = (0..c).map(|j| index / q.pow(j) % q).collect();
                let ring = Ext::with_modulus(k, c, &low);
                let brute = (0..q).any(|t| ring.eval_modulus(t) == 0);
                assert_eq!(
                    ring.has_root_in_base(),
                    brute,
                    "(a, c) = ({a}, {c}), h = {low:?}"
                );
            }
        }
    }

    /// The shortest linear recurrences over all of `E^L` for `L ≤ max_len`,
    /// by brute force: the least `L` and every connection polynomial of
    /// that length, or `None`.
    fn brute_force_recurrences(
        ext: Ext,
        seq: &[u64],
        max_len: usize,
    ) -> Option<(usize, Vec<Vec<u64>>)> {
        let size = 1u64 << ext.bits();
        for len in 0..=max_len {
            let mut found = Vec::new();
            let total = size.pow(u32::try_from(len).unwrap());
            for code in 0..total {
                let c: Vec<u64> = core::iter::once(1)
                    .chain((0..len).map(|i| code / size.pow(u32::try_from(i).unwrap()) % size))
                    .collect();
                let ok = (len..seq.len())
                    .all(|n| (0..=len).fold(0, |acc, i| acc ^ ext.mul(c[i], seq[n - i])) == 0);
                if ok {
                    found.push(c);
                }
            }
            if !found.is_empty() {
                return Some((len, found));
            }
        }
        None
    }

    /// Berlekamp–Massey over `E = 𝔽₁₆` (`c = 2`) and `E = K = 𝔽₁₆`
    /// (`c = 1`) agrees with brute force on random sequences and on power
    /// sums `Σ_{ξ∈Ξ} ξ^k`: same linear complexity, a valid recurrence, and
    /// the unique one when `2t ≤ N`.
    #[test]
    fn berlekamp_massey_matches_brute_force() {
        for ext in [
            Ext::new(Gf2a::new(2).unwrap(), 2).unwrap(),
            Ext::new(Gf2a::new(4).unwrap(), 1).unwrap(),
        ] {
            let mut rng = ChaCha8Rng::seed_from_u64(0xb3);
            let size = 1u64 << ext.bits();
            for round in 0..300 {
                let len = 1 + usize::try_from(rng.next_u64() % 6).unwrap();
                let seq: Vec<u64> = if round % 2 == 0 {
                    (0..len).map(|_| rng.next_u64() % size).collect()
                } else {
                    let roots: BTreeSet<u64> = (0..rng.next_u64() % 4)
                        .map(|_| rng.next_u64() % size)
                        .collect();
                    (0..len)
                        .map(|kk| roots.iter().fold(0, |acc, &b| acc ^ ext.pow(b, kk as u64)))
                        .collect()
                };
                let (length, connection) = ext.berlekamp_massey(&seq);
                assert_eq!(connection.len(), length + 1);
                assert_eq!(connection[0], 1);
                for n in length..seq.len() {
                    let sum =
                        (0..=length).fold(0, |acc, i| acc ^ ext.mul(connection[i], seq[n - i]));
                    assert_eq!(sum, 0, "BM output is a recurrence of {seq:?}");
                }
                match brute_force_recurrences(ext, &seq, 3) {
                    Some((least, all)) => {
                        assert_eq!(length, least, "{seq:?}");
                        if 2 * least <= seq.len() {
                            assert_eq!(all, vec![connection], "unique recurrence of {seq:?}");
                        }
                    }
                    None => assert!(length > 3),
                }
            }
        }
    }

    /// Root finding by Berlekamp's trace algorithm agrees with brute force
    /// over `K` (`c = 1`) and small extensions, on random polynomials and on
    /// products of linear factors (with repeats, and with the root 0).
    #[test]
    fn trace_splitting_matches_brute_force_roots() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x2007);
        for (a, c) in [(3, 1), (4, 1), (2, 2), (3, 2), (2, 3), (5, 2), (4, 3)] {
            let ext = Ext::new(Gf2a::new(a).unwrap(), c).unwrap();
            let size = 1u64 << ext.bits();
            for round in 0..60 {
                let poly: Vec<u64> = if round % 2 == 0 {
                    let degree = 1 + rng.next_u64() % 6;
                    let mut p: Vec<u64> = (0..degree).map(|_| rng.next_u64() % size).collect();
                    p.push(1 + rng.next_u64() % (size - 1));
                    p
                } else {
                    (0..=rng.next_u64() % 6)
                        .fold(vec![1 + rng.next_u64() % (size - 1)], |acc, _| {
                            ext.poly_mul(&acc, &[rng.next_u64() % size, 1])
                        })
                };
                let expected: Vec<u64> = (0..size)
                    .filter(|&b| ext.poly_eval(&poly, b) == 0)
                    .collect();
                assert_eq!(
                    ext.roots(&poly),
                    expected,
                    "roots of {poly:?} over (a, c) = ({a}, {c})"
                );
            }
            assert_eq!(ext.roots(&[0, 1]), vec![0], "the root 0");
            assert_eq!(ext.roots(&[]), Vec::<u64>::new());
            assert_eq!(ext.roots(&[5]), Vec::<u64>::new());
        }
    }
}
