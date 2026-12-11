//! The gap reduction — Song's construction of Lemma 3.16 (paper App. A) —
//! end to end.
//!
//! Builds the two toy instances and shows their sizes; reduces the identity
//! circuit and decodes its honest solution; decodes the XOR of three honest
//! solutions of a quadratic system with three roots; encrypts and decrypts
//! a bit; shows why circuits with gates do not fit the toys; and prints the
//! parameters of Lemma 3.16 itself for `(v, r, B) = (4, 1, 3)`, which are far
//! too large to build.
//!
//! Run with `cargo run --release --example gap`.

use std::collections::BTreeSet;
use std::time::Instant;

use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder};
use merkle_witness_encryption::gap::front_end::Encoding;
use merkle_witness_encryption::gap::{
    Form, GapParams, GapReduction, QuadraticGapReduction, QuadraticSystem,
};
use merkle_witness_encryption::reduction::{Decode, Reduction};
use merkle_witness_encryption::theorem::{GapThresholds, Pow2Multiple};
use merkle_witness_encryption::{Error, Params, WitnessEncryption};

/// `x` in decimal if it fits a `u128`, else as `c·2^e`.
fn decimal(x: Pow2Multiple) -> String {
    x.to_u128()
        .map_or_else(|| x.to_string(), |value| value.to_string())
}

fn describe(name: &str, p: &GapParams) {
    println!(
        "{name}: (n, q, c, d, r) = ({}, {}, {}, {}, {}), κ = {}, W_iso = {}, W_ind = {}, \
         W_deg = {}, |𝒫| = {}",
        p.vars(),
        p.field_order(),
        p.ext_degree(),
        p.radix(),
        p.axes(),
        p.kappa(),
        p.w_iso(),
        p.w_ind(),
        p.w_deg(),
        p.admissible()
    );
    println!(
        "    M = {} columns, R₁ = {}, R₀ = {}",
        p.columns(),
        p.completeness_bound(),
        p.soundness_bound()
    );
}

fn main() -> Result<(), Error> {
    // The identity circuit x₀: one clause, four coordinates.
    let b = CircuitBuilder::new(1);
    let x = b.input(0);
    let circuit = b.build(x)?;
    toys(&circuit)?;
    three_roots()?;
    round_trip(&circuit)?;
    gates()?;

    let lemma = GapParams::lemma_3_16(4, 1, 3)?;
    let thresholds = GapThresholds::new(4, 1, 3)?;
    describe("Lemma 3.16, (v, r, B) = (4, 1, 3)", &lemma);
    println!(
        "    M = {}, k = {}, K = {} ≤ R₀; building it is refused: {:?}",
        decimal(thresholds.columns()),
        decimal(thresholds.completeness_bound()),
        decimal(thresholds.soundness_bound()),
        GapReduction::new(lemma)?.reduce(&circuit).err()
    );
    Ok(())
}

/// Both toys: sizes, build time, and the honest solution of the identity
/// circuit.
fn toys(circuit: &Circuit) -> Result<(), Error> {
    for (name, params) in [
        ("toy()", GapParams::toy()),
        ("toy_with_gap()", GapParams::toy_with_gap()),
    ] {
        describe(name, &params);
        let gap = GapReduction::new(params)?;
        let start = Instant::now();
        let instance = gap.reduce(circuit)?;
        println!(
            "    identity circuit: ℓ = {} rows, {} nonzeros, built in {:.1?}",
            instance.rows(),
            instance.matrix().nonzeros(),
            start.elapsed()
        );
        let support = gap.support(circuit, &[true]).ok_or(Error::InvalidWitness)?;
        println!(
            "    honest support: {} columns, solution: {}, decodes to {:?}",
            support.len(),
            instance.is_solution(&support),
            gap.decode(circuit, &support)
        );
    }
    Ok(())
}

/// `x₁x₂ = 0` in four variables has twelve roots. The XOR of three honest
/// tables is a solution whose moments are power sums of three encodings.
fn three_roots() -> Result<(), Error> {
    let gap = QuadraticGapReduction::new(GapParams::toy())?;
    let system = QuadraticSystem::new(4, vec![Form::new(&[(1, 2)])])?;
    let instance = gap.reduce(&system)?;
    let roots = [
        [false, false, false, false],
        [true, false, true, false],
        [false, true, true, true],
    ];
    let mut xor = BTreeSet::new();
    for root in &roots {
        for column in gap.support(&system, root).ok_or(Error::InvalidWitness)? {
            if !xor.insert(column) {
                xor.remove(&column);
            }
        }
    }
    let xor: Vec<usize> = xor.into_iter().collect();
    println!(
        "x₁x₂ = 0: XOR of three honest tables, {} columns, solution: {}, decodes to {:?}",
        xor.len(),
        instance.is_solution(&xor),
        gap.decode(&system, &xor)
    );
    Ok(())
}

/// Construction 4.2 with the gap reduction at the toy.
fn round_trip(circuit: &Circuit) -> Result<(), Error> {
    let we = WitnessEncryption::new(
        GapReduction::new(GapParams::toy())?,
        Params::with_log2_keys(8)?,
    );
    let mut rng = getrandom::SysRng;
    let start = Instant::now();
    let ciphertext = we.encrypt(circuit, true, &mut rng)?;
    let encrypted = start.elapsed();
    let start = Instant::now();
    let bit = we.decrypt(circuit, &ciphertext, &[true])?;
    println!(
        "witness encryption: encrypt {:.1?} ({} puzzles), decrypt {:.1?} -> {bit}",
        encrypted,
        ciphertext.len(),
        start.elapsed()
    );
    Ok(())
}

/// Circuits with gates need at least 12 coordinates, and far larger
/// instances.
fn gates() -> Result<(), Error> {
    let not = {
        let mut b = CircuitBuilder::new(1);
        let x = b.input(0);
        let out = b.not(x);
        b.build(out)?
    };
    let and_not = {
        let mut b = CircuitBuilder::new(2);
        let (x0, x1) = (b.input(0), b.input(1));
        let n = b.not(x1);
        let out = b.and(x0, n);
        b.build(out)?
    };
    for (name, c) in [("NOT x₀", not), ("x₀ ∧ ¬x₁", and_not)] {
        let n = Encoding::new(&c).coordinates();
        let smallest = (1..=20)
            .flat_map(|a| (1..=3).flat_map(move |c| (1..=6).map(move |b| (a, c, b))))
            .filter_map(|(a, c, b)| GapParams::new(n, a, c, b, 1).ok())
            .min_by_key(GapParams::columns);
        if let Some(p) = smallest {
            println!(
                "{name}: n = {n} coordinates; the smallest valid instance has (q, c, d) = \
                 ({}, {}, {}) and M = {} columns",
                p.field_order(),
                p.ext_degree(),
                p.radix(),
                p.columns()
            );
        }
    }
    Ok(())
}
