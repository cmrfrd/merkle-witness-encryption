//! The one-bit argument for NP of Section 1.2.
//!
//! The verifier encrypts a random bit under the statement, and the prover
//! must return it. A prover with a witness decrypts. On a false statement, a
//! prover within the query bound can only guess, so it is caught with
//! probability 1/2 per round.
//!
//! Run with `cargo run --release --example one_bit_argument`.

use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::{Ciphertext, Error, Params, WitnessEncryption};
use rand_core::{Rng, UnwrapErr};

/// A 3-CNF formula `φ(x) = ∧_c (ℓ_c1 ∨ ℓ_c2 ∨ ℓ_c3)` over 5 variables, where a
/// literal `(v, positive)` is `x_v` or `¬x_v`.
fn formula_circuit(clauses: &[[(usize, bool); 3]]) -> Result<Circuit, Error> {
    let mut c = CircuitBuilder::new(5);
    let mut all = None;
    for clause in clauses {
        let literals: Vec<_> = clause
            .iter()
            .map(|&(v, positive)| {
                if positive {
                    c.input(v)
                } else {
                    c.not(c.input(v))
                }
            })
            .collect();
        let or1 = c.or(literals[0], literals[1]);
        let sat = c.or(or1, literals[2]);
        all = Some(match all {
            None => sat,
            Some(acc) => c.and(acc, sat),
        });
    }
    c.build(all.expect("at least one clause"))
}

/// The verifier's state: the random bit it encrypted.
struct Verifier {
    challenge: bool,
}

impl Verifier {
    /// Encrypts a fresh random bit under the statement.
    fn challenge(
        we: &WitnessEncryption<CircuitSat>,
        statement: &Circuit,
        rng: &mut impl rand_core::CryptoRng,
    ) -> Result<(Self, Ciphertext), Error> {
        let challenge = rng.next_u32() & 1 == 1;
        let ciphertext = we.encrypt(statement, challenge, rng)?;
        Ok((Self { challenge }, ciphertext))
    }

    /// Accepts iff the prover returned the encrypted bit.
    fn accept(&self, response: bool) -> bool {
        response == self.challenge
    }
}

fn main() -> Result<(), Error> {
    let clauses = [
        [(0, true), (1, true), (2, false)],
        [(1, false), (3, true), (4, true)],
        [(0, false), (2, true), (4, false)],
        [(2, true), (3, false), (4, true)],
    ];
    let statement = formula_circuit(&clauses)?;
    let witness = [true, false, true, false, true];
    assert!(statement.eval(&witness)?);

    let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(10)?);
    let mut rng = UnwrapErr(getrandom::SysRng);

    let rounds = 20;
    let mut honest = 0;
    let mut guessing = 0;
    for _ in 0..rounds {
        let (verifier, ciphertext) = Verifier::challenge(&we, &statement, &mut rng)?;
        honest += u32::from(verifier.accept(we.decrypt(&statement, &ciphertext, &witness)?));
        guessing += u32::from(verifier.accept(rng.next_u32() & 1 == 1));
    }
    println!("honest prover accepted in {honest}/{rounds} rounds");
    println!("guessing prover accepted in {guessing}/{rounds} rounds");
    assert_eq!(honest, rounds);
    Ok(())
}
