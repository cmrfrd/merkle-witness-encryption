//! Encrypt a bit to anyone who knows a low-weight solution of a syndrome
//! decoding instance.
//!
//! The statement is a random binary matrix `A` and a target `s`. A witness is
//! a set of at most `k` columns of `A` summing to `s`. The encryptor plants
//! such a set to create a true statement. For a false statement, where every
//! solution has at least `K` columns, Lemma 3.11 bounds every adversary that
//! makes at most `⌊KD/16⌋` queries.
//!
//! Run with `cargo run --release --example syndrome_decoding`.

use merkle_witness_encryption::gf2::BitMatrix;
use merkle_witness_encryption::reduction::{SdStatement, SyndromeDecoding};
use merkle_witness_encryption::syndrome::SyndromeInstance;
use merkle_witness_encryption::{Error, Params, WitnessEncryption};
use rand_core::{Rng, UnwrapErr};

fn main() -> Result<(), Error> {
    let mut rng = UnwrapErr(getrandom::SysRng);
    let (rows, cols, k) = (256, 1024, 12);

    // Plant a solution of weight k.
    let matrix = BitMatrix::random(rows, cols, &mut rng);
    let mut witness: Vec<usize> = Vec::new();
    while witness.len() < k {
        let c = rng.next_u32() as usize % cols;
        if !witness.contains(&c) {
            witness.push(c);
        }
    }
    witness.sort_unstable();
    let target = matrix.sum_columns(&witness);
    let statement = SdStatement::new(SyndromeInstance::new(matrix, target)?, k);

    let params = Params::with_log2_keys(14)?;
    let we = WitnessEncryption::new(SyndromeDecoding, params);
    let ciphertext = we.encrypt(&statement, true, &mut rng)?;
    let bit = we.decrypt(&statement, &ciphertext, &witness)?;
    println!(
        "A is {rows} × {cols}, witness weight k = {k}, D = 2^{}",
        params.log2_keys()
    );
    println!(
        "ciphertext: {} bytes, decrypted bit: {bit}",
        ciphertext.encoded_len()
    );
    println!(
        "honest decryption: about k·D/2 = {} oracle queries",
        k as u64 * params.keys() / 2
    );

    // Security on false statements depends on the minimum solution weight K.
    // A random target has no solution lighter than about the
    // Gilbert–Varshamov distance, far above k.
    for big_k in [k + 1, 64, 128] {
        println!(
            "if every solution has >= {big_k:>3} columns: advantage < 2^-{big_k} for <= {} queries",
            params.max_queries(big_k)
        );
    }
    Ok(())
}
