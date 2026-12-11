//! The parameters of Theorem 4.1, the paper's near-quadratic gap.
//!
//! Section 4.4 chooses `r` and `B` from `ε`. The gap reduction (Song's
//! construction of Lemma 3.16) then yields `M` columns with thresholds `k`
//! and `K`, and Section 4.1 sets the running time `T` and the number of
//! keys `D`. Security holds against `⌊T^{2−ε}⌋` queries once
//! `T^{2−ε} ≤ KD/16`, which this crate certifies with integer arithmetic.
//! The certificate is proven sound in `proofs/MerkleWE/Theorem41.lean`.
//!
//! Run with `cargo run --release --example theorem_4_1 [num] [den]`
//! (default `ε = 1/2`).

use merkle_witness_encryption::Error;
use merkle_witness_encryption::theorem::{
    Epsilon, Theorem41, Theorem41Inputs, choose_b, choose_r, degree,
};

fn main() -> Result<(), Error> {
    let mut args = std::env::args().skip(1).map(|a| a.parse::<u32>());
    let num = args
        .next()
        .transpose()
        .map_err(|_| Error::InvalidParameters)?
        .unwrap_or(1);
    let den = args
        .next()
        .transpose()
        .map_err(|_| Error::InvalidParameters)?
        .unwrap_or(2);
    let eps = Epsilon::new(num, den)?;
    // Lemma 3.16's running-time exponent `a` is an unspecified absolute
    // constant; take the smallest possible value.
    let exponent = 1;

    let rounds = choose_r(eps, exponent);
    let base = choose_b(eps, exponent, rounds).ok_or(Error::InvalidParameters)?;
    println!(
        "ε = {num}/{den}: §4.4 chooses r = {rounds}, B = {base}; T has degree {} in v",
        degree(rounds, base, exponent)
    );
    println!();
    println!(
        "{:>6}  {:>9}  {:>9}  {:>9}  {:>7}  {:>11}  certified",
        "log2 v", "log2 M", "log2 k", "log2 K", "log2 D", "log2 budget"
    );
    for log_v in [1u32, 2, 4, 8, 12, 15, 16, 20] {
        let t = Theorem41::new(Theorem41Inputs::new(1 << log_v, rounds, base, exponent))?;
        let s = t.thresholds();
        println!(
            "{log_v:>6}  {:>9}  {:>9}  {:>9}  {:>7}  {:>11}  {}",
            s.columns().floor_log2(),
            s.completeness_bound().floor_log2(),
            s.soundness_bound().floor_log2(),
            t.log2_keys(),
            t.query_budget().floor_log2(),
            if t.covers(eps) { "yes" } else { "no" },
        );
    }
    println!();
    println!(
        "Honest work is T ≈ M·q^a; every adversary with ⌊T^(2−ε)⌋ queries has advantage < 2^-K"
    );
    println!("once certified. Ciphertexts have M puzzles, so the scheme is a feasibility result.");
    Ok(())
}
