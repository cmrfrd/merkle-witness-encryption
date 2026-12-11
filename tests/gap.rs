//! The gap reduction — Song's construction of Lemma 3.16 (paper App. A) —
//! through the public API: the parameters of Song's Definition 3.5 and
//! Theorem 7.1 against `theorem::GapThresholds`, the `Reduction` and
//! `Decode` contracts on the toys, witness encryption end to end, and the
//! refusal of instances too large to build.

use std::time::{Duration, Instant};

use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder};
use merkle_witness_encryption::gap::front_end::Encoding;
use merkle_witness_encryption::gap::{
    Form, GapParams, GapReduction, QuadraticGapReduction, QuadraticSystem,
};
use merkle_witness_encryption::reduction::{Decode, Reduction};
use merkle_witness_encryption::theorem::GapThresholds;
use merkle_witness_encryption::{Ciphertext, Error, Params, WitnessEncryption};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use sha2::{Digest, Sha256};

/// The identity circuit `x₀`.
fn id() -> Circuit {
    let b = CircuitBuilder::new(1);
    let x = b.input(0);
    b.build(x).unwrap()
}

/// `x₁` with two inputs: input 0 is unused.
fn id2() -> Circuit {
    let b = CircuitBuilder::new(2);
    let x = b.input(1);
    b.build(x).unwrap()
}

/// `x₀ ∧ ¬x₁`.
fn and_not() -> Circuit {
    let mut b = CircuitBuilder::new(2);
    let (x0, x1) = (b.input(0), b.input(1));
    let n = b.not(x1);
    let out = b.and(x0, n);
    b.build(out).unwrap()
}

/// `x₁x₂ = 0` in four variables: twelve roots.
fn product_is_zero() -> QuadraticSystem {
    QuadraticSystem::new(4, vec![Form::new(&[(1, 2)])]).unwrap()
}

fn all_x(n: usize) -> impl Iterator<Item = Vec<bool>> {
    (0u32..1 << n).map(move |bits| (0..n).map(|j| bits >> j & 1 == 1).collect())
}

/// The toys and their minimality: Song's hypotheses `n ≥ 4`, `κ ≥ n + 1`
/// and `ac ≥ n` (Definition 3.5, §3.4) rule out a smaller `d` or `q`.
#[test]
fn paper_song_definition_3_5_toy_parameters() {
    let p = GapParams::toy();
    assert_eq!(
        (
            p.vars(),
            p.log2_q(),
            p.ext_degree(),
            p.log2_radix(),
            p.axes()
        ),
        (4, 4, 1, 3, 1)
    );
    assert_eq!(
        (p.field_order(), p.radix(), p.kappa(), p.w_syn()),
        (16, 8, 8, 6)
    );
    assert_eq!((p.w_iso(), p.w_ind(), p.w_deg()), (43, 84, 0));
    assert_eq!((p.digits(), p.admissible(), p.labels()), (85, 85, 16));
    assert_eq!(p.columns(), 6_400);
    assert_eq!((p.completeness_bound(), p.soundness_bound()), (400, 128));
    assert_eq!(p.representative(5), Some(vec![5]));
    assert_eq!(
        GapParams::new(4, 4, 1, 2, 1),
        Err(Error::InvalidParameters),
        "κ = 4 < 5"
    );
    assert_eq!(
        GapParams::new(4, 3, 1, 3, 1),
        Err(Error::InvalidParameters),
        "ac = 3 < 4"
    );
    assert_eq!(
        GapParams::new(3, 4, 1, 3, 1),
        Err(Error::InvalidParameters),
        "n = 3"
    );
}

/// The gap toy: `R₀ = 512 > R₁ = 400`. This is a fact about the thresholds,
/// not a tested gap: with `κ = 32 > q^r = 16`, every Hankel block of Song's
/// §4 has rank at most 16 < κ, so rank charging never applies, and an
/// unsatisfiable system has no solution at all.
#[test]
fn paper_lemma_3_16_gap_toy_parameters() {
    let p = GapParams::toy_with_gap();
    assert_eq!((p.field_order(), p.radix(), p.kappa()), (16, 32, 32));
    assert_eq!((p.w_iso(), p.w_ind(), p.digits()), (187, 372, 373));
    assert_eq!(p.columns(), 6_400);
    assert_eq!((p.completeness_bound(), p.soundness_bound()), (400, 512));
    assert!(p.soundness_bound() > p.completeness_bound());
    assert!(p.kappa() > p.labels());
}

/// Lemma 3.16's parameters (proof of Song's Theorem 7.1): `n = v`, `d`
/// and `q` as in `GapThresholds`, and `c = ⌈v/log₂ q⌉ = 1`, so
/// `W_deg = 0` and `R₀ = κq > K = ⌈¾ qκ⌉`. Then `M` and `k` agree exactly,
/// and Song's inequalities hold: `12 W_deg < q`, `κ ≥ v + 1` and
/// `c log₂ q ≥ v` with `c ≥ 1`. The fields can be built only for
/// `q ≤ 2^16`.
#[test]
fn paper_lemma_3_16_parameters_match_gap_thresholds() {
    for (v, r, b, buildable) in [
        (4u64, 1u32, 3u32, true),
        (4, 2, 3, true),
        (5, 1, 3, true),
        (8, 1, 4, false),
    ] {
        let t = GapThresholds::new(v, r, b).unwrap();
        let p = GapParams::lemma_3_16(v, r, b).unwrap();
        let wide = |x: usize| u128::try_from(x).unwrap();
        assert_eq!(wide(p.columns()), t.columns().to_u128().unwrap(), "M");
        assert_eq!(
            wide(p.completeness_bound()),
            t.completeness_bound().to_u128().unwrap(),
            "k"
        );
        assert!(
            wide(p.soundness_bound()) > t.soundness_bound().to_u128().unwrap(),
            "K < R₀"
        );
        assert!(12 * p.w_deg() < p.field_order());
        assert!(p.kappa() > p.vars());
        assert!(p.ext_degree() >= 1);
        assert!(p.ext_degree() as usize * p.log2_q() as usize >= p.vars());
        assert_eq!((u64::from(p.ext_degree()), t.ext_degree()), (1, 1));
        assert_eq!(p.w_deg(), 0);
        assert_eq!(p.soundness_bound(), p.kappa() * p.field_order());
        assert_eq!(u64::from(p.log2_q()), t.log2_q());
        assert_eq!(u64::from(p.log2_radix()), t.log2_d());
        assert_eq!(p.kappa(), p.radix().pow(r));
        assert_eq!(GapReduction::new(p).is_ok(), buildable);
        assert_eq!(buildable, p.log2_q() <= 16);
        if let Ok(gap) = GapReduction::new(p) {
            let circuit = id();
            assert_eq!(gap.columns(&circuit), p.columns());
            assert_eq!(gap.completeness_bound(&circuit), p.completeness_bound());
            assert_eq!(gap.soundness_bound(&circuit), p.soundness_bound());
        }
    }
    let p = GapParams::lemma_3_16(4, 1, 3).unwrap();
    assert_eq!((p.field_order(), p.radix(), p.kappa()), (16_384, 64, 64));
    assert_eq!(p.columns(), 6_710_886_400);
    assert_eq!(p.completeness_bound(), 409_600);
    assert_eq!(p.soundness_bound(), 1_048_576);

    assert!(GapParams::lemma_3_16(3, 1, 3).is_err(), "v ≥ 4 (Lemma 6.2)");
    assert!(GapParams::lemma_3_16(4, 0, 3).is_err(), "r ≥ 1");
    assert!(GapParams::lemma_3_16(4, 1, 2).is_err(), "B ≥ 3");
    assert!(
        GapParams::lemma_3_16(16, 2, 3).is_err(),
        "M = 289·2^75 overflows"
    );
    let t = GapThresholds::new(32, 1, 3).unwrap();
    assert_eq!(t.ext_degree(), 2, "c = ⌈32/29⌉");
    assert!(GapParams::lemma_3_16(32, 1, 3).is_err(), "M overflows");

    // The decoder's limit κ ≤ 2^20 covers every instance that fits.
    let largest = (4..=64u64)
        .flat_map(|v| (1..=3u32).flat_map(move |r| (3..=24u32).map(move |b| (v, r, b))))
        .filter_map(|(v, r, b)| GapParams::lemma_3_16(v, r, b).ok().map(|p| p.kappa()))
        .max();
    assert_eq!(largest, Some(1 << 20));
    assert_eq!(GapParams::lemma_3_16(4, 1, 10).unwrap().kappa(), 1 << 20);
    assert_eq!(GapParams::lemma_3_16(4, 2, 5).unwrap().kappa(), 1 << 20);
}

/// The `Reduction` and `Decode` contracts of `QuadraticGapReduction` at the toy,
/// for `x₁x₂ = 0`: `columns` matches the matrix; `Support` is a solution of
/// weight at most `k` exactly for the twelve roots; each decodes back.
#[test]
fn paper_lemma_3_16_reduction_contract_on_quadratic_toys() {
    let gap = QuadraticGapReduction::new(GapParams::toy()).unwrap();
    let system = product_is_zero();
    let instance = gap.reduce(&system).unwrap();
    assert_eq!(instance.columns(), gap.columns(&system));
    let mut roots = 0;
    for x in all_x(4) {
        let support = gap.support(&system, &x);
        assert_eq!(support.is_some(), !(x[0] && x[1]));
        if let Some(support) = support {
            roots += 1;
            assert!(instance.is_solution(&support));
            assert!(support.len() <= gap.completeness_bound(&system));
            assert_eq!(gap.decode(&system, &support), Some(x));
        }
    }
    assert_eq!(roots, 12);
    assert_eq!(gap.support(&system, &[false; 3]), None);
    let five = QuadraticSystem::new(5, vec![Form::new(&[(1, 2)])]).unwrap();
    assert_eq!(gap.reduce(&five).err(), Some(Error::InvalidStatement));
}

/// The contracts of `GapReduction` at the toy, on the circuits that fit it: the
/// identity and `x₁` with an unused input `x₀`. Decoding returns a valid
/// witness; for `x₁` it reads the unused input as `false`.
#[test]
fn paper_lemma_3_16_reduction_contract_on_identity_circuits() {
    let gap = GapReduction::new(GapParams::toy()).unwrap();
    for circuit in [id(), id2()] {
        let instance = gap.reduce(&circuit).unwrap();
        assert_eq!(instance.columns(), gap.columns(&circuit));
        for x in all_x(circuit.inputs()) {
            let satisfied = circuit.eval(&x).unwrap();
            let support = gap.support(&circuit, &x);
            assert_eq!(support.is_some(), satisfied);
            if let Some(support) = support {
                assert!(instance.is_solution(&support));
                assert!(support.len() <= gap.completeness_bound(&circuit));
                let w = gap.decode(&circuit, &support).unwrap();
                assert_eq!(circuit.eval(&w), Ok(true));
                if circuit.inputs() == 1 {
                    assert_eq!(w, x);
                }
            }
        }
    }
}

/// Construction 4.2 with the gap reduction: the toy with the identity
/// circuit, and the gap toy with `x₁x₂ = 0`. Both bits round trip, and a
/// non-witness is rejected.
#[test]
fn paper_construction_4_2_gap_round_trip() -> Result<(), Error> {
    let mut rng = ChaCha20Rng::seed_from_u64(0x5047);
    let we = WitnessEncryption::new(
        GapReduction::new(GapParams::toy())?,
        Params::with_log2_keys(8)?,
    );
    let circuit = id();
    for bit in [false, true] {
        let ciphertext = we.encrypt(&circuit, bit, &mut rng)?;
        assert_eq!(ciphertext.len(), 6_400);
        assert_eq!(we.decrypt(&circuit, &ciphertext, &[true])?, bit);
        assert_eq!(
            we.decrypt(&circuit, &ciphertext, &[false]),
            Err(Error::InvalidWitness)
        );
    }

    let we = WitnessEncryption::new(
        QuadraticGapReduction::new(GapParams::toy_with_gap())?,
        Params::with_log2_keys(8)?,
    );
    let system = product_is_zero();
    for bit in [false, true] {
        let ciphertext = we.encrypt(&system, bit, &mut rng)?;
        assert_eq!(
            we.decrypt(&system, &ciphertext, &[true, false, true, true])?,
            bit
        );
        assert_eq!(
            we.decrypt(&system, &ciphertext, &[true, true, false, false]),
            Err(Error::InvalidWitness)
        );
    }
    Ok(())
}

/// SHA-256 of a ciphertext's canonical encoding, in hexadecimal.
fn ciphertext_digest(ciphertext: &Ciphertext) -> String {
    use std::fmt::Write;
    Sha256::digest(ciphertext.to_bytes())
        .iter()
        .fold(String::new(), |mut out, byte| {
            write!(out, "{byte:02x}").unwrap();
            out
        })
}

/// G-CT, a bit-identity guard of the performance phase in
/// `docs/performance.md`: ciphertexts are a deterministic function of the
/// RNG stream, and these digests were captured before the gap matrix
/// changed representation. They are the same with and without the
/// `parallel` feature.
#[test]
fn guard_ct_ciphertext_known_answers() -> Result<(), Error> {
    let params = Params::with_log2_keys(8)?;
    let toy = WitnessEncryption::new(GapReduction::new(GapParams::toy())?, params);
    let gap = WitnessEncryption::new(
        QuadraticGapReduction::new(GapParams::toy_with_gap())?,
        params,
    );
    let system = product_is_zero();
    for (bit, seed, expected_toy, expected_gap) in [
        (
            false,
            0x6374_0000,
            "d7f3afe66b6fc5666f575acfaeb5db76155878baaa8609059e9f7105ce78b9c7",
            "2cdc9e038d0d43c9963c100c611757f2bc1e99512ebd3d3751ef2bf2541a53b8",
        ),
        (
            true,
            0x6374_0001,
            "4f60ca32b9e57c0a62fe085c2fd576a5d5f33ba406344bd59b70a6c7c46bf61a",
            "e6a23f809bf2ff3c4c0d20fce4e4080f919c7c0934de0734de8bf4ac67ce8e36",
        ),
    ] {
        let ciphertext = toy.encrypt(&id(), bit, &mut ChaCha20Rng::seed_from_u64(seed))?;
        assert_eq!(ciphertext_digest(&ciphertext), expected_toy, "toy, {bit}");
        let ciphertext = gap.encrypt(&system, bit, &mut ChaCha20Rng::seed_from_u64(seed))?;
        assert_eq!(
            ciphertext_digest(&ciphertext),
            expected_gap,
            "gap toy, {bit}"
        );
    }
    Ok(())
}

/// The instances of Lemma 3.16 itself have billions of columns, and the
/// smallest Song-valid `c = 2` instance about `2·10¹¹` nonzero entries.
/// Building either fails fast with `InvalidParameters` instead of
/// exhausting memory: the first has more than `u32::MAX` rows, the second
/// too many nonzeros.
#[test]
fn oversized_instances_are_refused_before_allocation() {
    let start = Instant::now();
    let lemma = QuadraticGapReduction::new(GapParams::lemma_3_16(4, 1, 3).unwrap()).unwrap();
    assert_eq!(
        lemma.reduce(&product_is_zero()).err(),
        Some(Error::InvalidParameters)
    );
    let gap = GapReduction::new(GapParams::lemma_3_16(4, 1, 3).unwrap()).unwrap();
    assert_eq!(gap.reduce(&id()).err(), Some(Error::InvalidParameters));
    let v2 = QuadraticGapReduction::new(GapParams::new(4, 8, 2, 3, 1).unwrap()).unwrap();
    assert_eq!(
        v2.reduce(&product_is_zero()).err(),
        Some(Error::InvalidParameters)
    );
    // d = 2^40 with M = 6,400: valid, but neither built nor decoded.
    let radix = QuadraticGapReduction::new(GapParams::new(4, 4, 1, 40, 1).unwrap()).unwrap();
    assert_eq!(radix.params().columns(), 6_400);
    let system = product_is_zero();
    assert_eq!(radix.reduce(&system).err(), Some(Error::InvalidParameters));
    let support = radix.support(&system, &[false; 4]).unwrap();
    assert_eq!(radix.decode(&system, &support), None);
    assert!(start.elapsed() < Duration::from_secs(5));
}

/// Every circuit with a gate needs at least 12 coordinates, more than the
/// toys' `n = 4`: `NOT x₀` needs 12 (two of its clauses are tautologies),
/// a gate with two distinct inputs 20, and `x₀ ∧ ¬x₁` 28. The smallest
/// Song-valid instances for them have about `1.8·10⁸`, `7.4·10⁹` and
/// `5.6·10¹⁰` columns.
#[test]
fn circuits_with_gates_do_not_fit_the_toys() {
    let not = {
        let mut b = CircuitBuilder::new(1);
        let x = b.input(0);
        let out = b.not(x);
        b.build(out).unwrap()
    };
    let and = {
        let mut b = CircuitBuilder::new(2);
        let (x0, x1) = (b.input(0), b.input(1));
        let out = b.and(x0, x1);
        b.build(out).unwrap()
    };
    let gap = GapReduction::new(GapParams::toy()).unwrap();
    for (circuit, coordinates, witness, least) in [
        (not, 12, vec![false], 177_209_344usize),
        (and, 20, vec![true, true], 7_398_752_256),
        (and_not(), 28, vec![true, false], 56_438_554_624),
    ] {
        assert_eq!(Encoding::new(&circuit).coordinates(), coordinates);
        assert_eq!(gap.reduce(&circuit).err(), Some(Error::InvalidStatement));
        assert_eq!(gap.support(&circuit, &witness), None);
        let smallest = (1..=20)
            .flat_map(|a| (1..=3).map(move |c| (a, c)))
            .flat_map(|(a, c)| (1..=6).map(move |b| (a, c, b)))
            .flat_map(|(a, c, b)| (1..=3).map(move |r| (a, c, b, r)))
            .filter_map(|(a, c, b, r)| GapParams::new(coordinates, a, c, b, r).ok())
            .map(|p| p.columns())
            .min();
        assert_eq!(smallest, Some(least));
    }
}
