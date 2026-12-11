//! Encrypt a bit to anyone who can factor 143 into two 4-bit factors.
//!
//! The statement is a Boolean circuit that multiplies two 4-bit numbers `a`
//! and `b` and checks `a · b = 143`, `a > 1` and `b > 1`. A witness is the
//! eight input bits of `a` and `b`. Decryption needs a witness. The scheme
//! never learns one.
//!
//! Run with `cargo run --release --example factoring`.

use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder, Wire};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::reduction::Reduction;
use merkle_witness_encryption::{Error, Params, WitnessEncryption};

const BITS: usize = 4;
const N: u64 = 143;

/// A full adder: returns `(sum, carry)`.
fn full_adder(c: &mut CircuitBuilder, x: Wire, y: Wire, carry: Wire) -> (Wire, Wire) {
    let xy = c.xor(x, y);
    let sum = c.xor(xy, carry);
    let both = c.and(x, y);
    let propagate = c.and(xy, carry);
    (sum, c.or(both, propagate))
}

/// The circuit `C(a, b) = [a · b = N ∧ a > 1 ∧ b > 1]`. Inputs 0..4 are the
/// bits of `a` and inputs 4..8 the bits of `b`, least significant first.
fn factoring_circuit() -> Result<Circuit, Error> {
    let mut c = CircuitBuilder::new(2 * BITS);
    let a: Vec<Wire> = (0..BITS).map(|i| c.input(i)).collect();
    let b: Vec<Wire> = (0..BITS).map(|i| c.input(BITS + i)).collect();
    let zero = c.xor(a[0], a[0]);

    // Schoolbook multiplication: add the shifted partial products row by row.
    let mut product = [zero; 2 * BITS];
    for (j, &bj) in b.iter().enumerate() {
        let mut carry = zero;
        for (i, &ai) in a.iter().enumerate() {
            let partial = c.and(ai, bj);
            let (sum, next) = full_adder(&mut c, product[i + j], partial, carry);
            product[i + j] = sum;
            carry = next;
        }
        product[j + BITS] = carry;
    }

    // product == N, bit by bit.
    let mut ok = c.xnor(product[0], product[0]);
    for (k, &bit) in product.iter().enumerate() {
        let matches = if N >> k & 1 == 1 { bit } else { c.not(bit) };
        ok = c.and(ok, matches);
    }
    // a > 1 and b > 1: some bit above the lowest is set.
    for x in [&a, &b] {
        let high = x[2..].iter().fold(x[1], |acc, &w| c.or(acc, w));
        ok = c.and(ok, high);
    }
    c.build(ok)
}

fn to_bits(x: u64) -> impl Iterator<Item = bool> {
    (0..BITS).map(move |i| x >> i & 1 == 1)
}

fn main() -> Result<(), Error> {
    let circuit = factoring_circuit()?;
    let params = Params::with_log2_keys(12)?;
    let we = WitnessEncryption::new(CircuitSat, params);
    // The OS generator; its failures surface as `Error::Rng`.
    let mut rng = getrandom::SysRng;

    println!("statement: 143 = a · b with 1 < a, b < 16");
    println!(
        "circuit: {} inputs, {} gates; ciphertext: {} puzzles with D = 2^{} keys",
        circuit.inputs(),
        circuit.gates().len(),
        CircuitSat.columns(&circuit),
        params.log2_keys(),
    );

    let secret = true;
    let ciphertext = we.encrypt(&circuit, secret, &mut rng)?;
    println!(
        "encrypted bit {secret} into {} bytes",
        ciphertext.encoded_len()
    );

    let witness: Vec<bool> = to_bits(11).chain(to_bits(13)).collect();
    let recovered = we.decrypt(&circuit, &ciphertext, &witness)?;
    println!(
        "decrypted with witness (11, 13): {recovered}, solving {} puzzles",
        CircuitSat.completeness_bound(&circuit)
    );
    assert_eq!(recovered, secret);

    let wrong: Vec<bool> = to_bits(1).chain(to_bits(143 % 16)).collect();
    assert_eq!(
        we.decrypt(&circuit, &ciphertext, &wrong),
        Err(Error::InvalidWitness)
    );
    println!("a non-witness (1, 15) is rejected");
    Ok(())
}
