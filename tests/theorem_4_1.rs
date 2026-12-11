//! Theorem 4.1's parameter inequalities, checked exactly on sample inputs.
//!
//! Each check mirrors a Lean theorem in `proofs/MerkleWE/Theorem41.lean`:
//! the rounding of `D` (`T_le_kτD`, `kτD_lt_two_T`), `K ≤ M` (`K_le_M`), the
//! choice of `r` and `B` (`chooseR_spec`, `chooseB_spec`), and the soundness of
//! the integer certificate (`rpow_le_of_certificate`).

use merkle_witness_encryption::theorem::{
    Epsilon, Pow2Multiple, Theorem41, Theorem41Inputs, choose_b, choose_r,
};

/// `x ≤ y` for `x = cx·2^ex` and `y = cy·2^ey`, with `cx, cy ≥ 1`.
fn le(x: (u128, u64), y: (u128, u64)) -> bool {
    let ((cx, ex), (cy, ey)) = (x, y);
    if ex >= ey {
        // cx · 2^s ≤ cy, which fails as soon as the shift overflows 128 bits.
        let s = ex - ey;
        s < u64::from(cx.leading_zeros()) && (cx << s) <= cy
    } else {
        // cx ≤ cy · 2^s, which holds as soon as the shift overflows 128 bits.
        let s = ey - ex;
        s >= u64::from(cy.leading_zeros()) || cx <= (cy << s)
    }
}

#[test]
fn le_matches_exact_comparison() {
    for cx in 1u128..20 {
        for cy in 1u128..20 {
            for ex in 0u64..8 {
                for ey in 0u64..8 {
                    assert_eq!(le((cx, ex), (cy, ey)), (cx << ex) <= (cy << ey));
                }
            }
        }
    }
    assert!(!le((1, 200), (u128::MAX, 0)));
    assert!(le((u128::MAX, 0), (1, 200)));
}

fn parts(x: Pow2Multiple) -> (u128, u64) {
    (x.coeff(), x.exp())
}

fn samples() -> Vec<Theorem41Inputs> {
    let mut out = Vec::new();
    for v in [2u64, 3, 4, 5, 16, 100, 1 << 16, 12_345] {
        for (r, b, a) in [
            (1u32, 3u32, 1u32),
            (2, 4, 2),
            (3, 19, 1),
            (5, 8, 1),
            (8, 5, 3),
        ] {
            for (tag_bits, word_bits) in [(128u32, 64u32), (64, 16), (256, 64)] {
                out.push(Theorem41Inputs {
                    v,
                    n: v * 3,
                    r,
                    b,
                    a,
                    tag_bits,
                    word_bits,
                });
            }
        }
    }
    out
}

/// §4.2: `T ≤ kτD`, and `kτD < 2T` once `D > 2`. Lean: `T_le_kτD`,
/// `kτD_lt_two_T`.
#[test]
fn paper_section_4_2_rounding_of_d() {
    for inputs in samples() {
        let t = Theorem41::new(inputs).unwrap();
        let time = parts(t.running_time());
        let k = t.thresholds().completeness_bound();
        let tau = u128::from(t.key_test_cost());
        let ktd = (k.coeff() * tau, k.exp() + t.log2_keys());
        assert!(le(time, ktd), "T ≤ kτD fails for {inputs:?}");
        if t.log2_keys() > 1 {
            assert!(
                !le((time.0, time.1 + 1), ktd),
                "kτD < 2T fails for {inputs:?}"
            );
        }
    }
}

/// Lemma 3.16 bounds: `K ≤ M`. Lean: `K_le_M`.
#[test]
fn paper_lemma_3_16_soundness_below_columns() {
    for inputs in samples() {
        let s = *Theorem41::new(inputs).unwrap().thresholds();
        assert!(le(parts(s.soundness_bound()), parts(s.columns())));
    }
}

/// `Params::max_queries` agrees with the theorem's budget `⌊KD/16⌋` whenever
/// both are representable.
#[test]
fn budget_matches_params() {
    let t = Theorem41::new(Theorem41Inputs::new(4, 1, 3, 1)).unwrap();
    let params = t.puzzle_params().unwrap();
    let k = usize::try_from(t.thresholds().soundness_bound().to_u128().unwrap()).unwrap();
    assert_eq!(Some(params.max_queries(k)), t.query_budget().to_u128());
}

/// The certificate is sound: whenever it holds, `(2 − ε) log2 T ≤
/// log2(KD/16)` in floating point too. Lean: `rpow_le_of_certificate`.
#[test]
// Floating point is the deliberately independent cross-check here.
#[allow(clippy::cast_precision_loss)]
fn paper_section_4_4_certificate_is_sound() {
    let eps = [(1u32, 2u32), (1, 4), (9, 10), (1, 10)];
    let mut certified = 0;
    for inputs in samples() {
        let t = Theorem41::new(inputs).unwrap();
        let time = t.running_time();
        let budget = t.query_budget();
        let log_t = time.exp() as f64 + (time.coeff() as f64).log2();
        let log_budget = budget.exp() as f64 + (budget.coeff() as f64).log2();
        for (num, den) in eps {
            let e = Epsilon::new(num, den).unwrap();
            if t.covers(e) {
                certified += 1;
                let lhs = (2.0 - f64::from(num) / f64::from(den)) * log_t;
                assert!(lhs <= log_budget + 1e-9, "{inputs:?} at ε = {num}/{den}");
            }
        }
    }
    assert!(certified > 0, "no sample is certified");
}

/// Section 4.4's recipe at ε = ½: `(r, B) = (3, 19)`, certified from
/// `v = 2^16` on but not at `v = 2^15`.
#[test]
fn paper_section_4_4_threshold_at_half() {
    let half = Epsilon::new(1, 2).unwrap();
    let (r, a) = (choose_r(half, 1), 1);
    let b = choose_b(half, a, r).unwrap();
    assert_eq!((r, b), (3, 19));
    let covers = |v: u64| {
        Theorem41::new(Theorem41Inputs::new(v, r, b, a))
            .unwrap()
            .covers(half)
    };
    let first = (1..=40).map(|k| 1u64 << k).find(|&v| covers(v));
    assert_eq!(first, Some(1 << 16));
    assert!((16..=24).all(|k| covers(1 << k)));
}
