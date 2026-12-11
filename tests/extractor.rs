//! The extractor of Section 4.5 against scripted adversaries.

use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder};
use merkle_witness_encryption::extract::{Extraction, extract};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::oracle::RandomOracle;
use merkle_witness_encryption::reduction::Reduction;
use merkle_witness_encryption::{Ciphertext, Params, WitnessEncryption, puzzle};
use rand_chacha::ChaCha20Rng;
use rand_core::{Rng, SeedableRng};

fn scheme() -> WitnessEncryption<CircuitSat> {
    WitnessEncryption::new(CircuitSat, Params::with_log2_keys(5).unwrap())
}

/// `x0 ∧ ¬x1`, satisfied only by `(1, 0)`.
fn satisfiable() -> Circuit {
    let mut b = CircuitBuilder::new(2);
    let (x0, x1) = (b.input(0), b.input(1));
    let n = b.not(x1);
    let out = b.and(x0, n);
    b.build(out).unwrap()
}

/// `x ∧ ¬x`.
fn unsatisfiable() -> Circuit {
    let mut b = CircuitBuilder::new(1);
    let x = b.input(0);
    let n = b.not(x);
    let out = b.and(x, n);
    b.build(out).unwrap()
}

/// Solves puzzle `i` by brute force through the given oracle.
fn solve(ct: &Ciphertext, oracle: &mut dyn RandomOracle, i: usize) -> bool {
    let (tags, masked) = ct.puzzle(i).unwrap();
    puzzle::solve(oracle, ct.params(), i as u64, tags, masked).unwrap()
}

/// An adversary that decrypts with the witness solves exactly the support's
/// puzzles, and the extractor recovers a witness from them.
#[test]
fn witness_holder_yields_a_witness() {
    let we = scheme();
    let c = satisfiable();
    let mut rng = ChaCha20Rng::seed_from_u64(45);
    let mut adversary = |ct: &Ciphertext, oracle: &mut dyn RandomOracle| {
        we.decrypt_with(oracle, &c, ct, &[true, false]).unwrap()
    };
    match extract(&we, &c, &mut adversary, &mut rng).unwrap() {
        Extraction::Witness(w) => assert!(c.eval(&w).unwrap()),
        other => panic!("expected a witness, got {other:?}"),
    }
}

#[test]
fn null_adversary_solves_nothing() {
    let we = scheme();
    let c = satisfiable();
    let mut rng = ChaCha20Rng::seed_from_u64(46);
    let mut adversary = |_: &Ciphertext, _: &mut dyn RandomOracle| false;
    assert_eq!(
        extract(&we, &c, &mut adversary, &mut rng).unwrap(),
        Extraction::NotInSpan(0)
    );
}

/// Solving every puzzle reveals the bit even without a witness, and the
/// extractor aborts at step 3.
#[test]
fn brute_force_adversary_solves_too_many() {
    let we = scheme();
    let c = unsatisfiable();
    let mut rng = ChaCha20Rng::seed_from_u64(47);
    let m = CircuitSat.columns(&c);
    let mut adversary = |ct: &Ciphertext, oracle: &mut dyn RandomOracle| {
        (0..ct.len()).fold(false, |acc, i| acc ^ solve(ct, oracle, i))
    };
    assert_eq!(
        extract(&we, &c, &mut adversary, &mut rng).unwrap(),
        Extraction::TooManySolved(m)
    );
}

/// On an unsatisfiable circuit, any `K − 1` solved puzzles are outside the
/// span of the target (soundness + Lemma 3.13), so extraction never succeeds.
/// The adversary's output, the XOR of the shares it learned, is then
/// independent of the bit.
#[test]
fn unsatisfiable_statements_hide_the_bit_below_k_puzzles() {
    let we = scheme();
    let c = unsatisfiable();
    let big_k = CircuitSat.soundness_bound(&c);
    let mut rng = ChaCha20Rng::seed_from_u64(48);

    for offset in 0..CircuitSat.columns(&c) - (big_k - 1) {
        let mut adversary = |ct: &Ciphertext, oracle: &mut dyn RandomOracle| {
            (offset..offset + big_k - 1).fold(false, |acc, i| acc ^ solve(ct, oracle, i))
        };
        assert_eq!(
            extract(&we, &c, &mut adversary, &mut rng).unwrap(),
            Extraction::NotInSpan(big_k - 1),
            "window at offset {offset}"
        );
    }

    // Empirical advantage of the K − 1 adversary on real ciphertexts.
    let trials = 300;
    let mut ones = [0u32; 2];
    for (bit, count) in ones.iter_mut().enumerate() {
        for _ in 0..trials {
            let ct = we.encrypt(&c, bit == 1, &mut rng).unwrap();
            let mut oracle = we.oracle(&c, &ct);
            let guess = (0..big_k - 1).fold(false, |acc, i| acc ^ solve(&ct, &mut oracle, i));
            *count += u32::from(guess);
        }
    }
    let advantage = (f64::from(ones[0]) - f64::from(ones[1])).abs() / f64::from(trials);
    assert!(
        advantage < 0.15,
        "advantage {advantage} too large for independent output"
    );
}

/// An adversary that decrypts honestly half the time has advantage 1/2, and
/// the extractor succeeds at about that rate (Eq. (1): at least α − 2^{−K}).
#[test]
fn extraction_rate_tracks_the_advantage() {
    let we = scheme();
    let c = satisfiable();
    let mut rng = ChaCha20Rng::seed_from_u64(49);
    let mut coins = ChaCha20Rng::seed_from_u64(50);
    let trials = 200;
    let mut extracted = 0;
    for _ in 0..trials {
        let mut adversary = |ct: &Ciphertext, oracle: &mut dyn RandomOracle| {
            if coins.next_u32() & 1 == 0 {
                we.decrypt_with(oracle, &c, ct, &[true, false]).unwrap()
            } else {
                coins.next_u32() & 1 == 1
            }
        };
        if let Extraction::Witness(w) = extract(&we, &c, &mut adversary, &mut rng).unwrap() {
            assert!(c.eval(&w).unwrap());
            extracted += 1;
        }
    }
    let rate = f64::from(extracted) / f64::from(trials);
    assert!((0.38..=0.62).contains(&rate), "extraction rate {rate}");
}

/// The solved set `U` counts a puzzle exactly when the adversary queries its
/// key at a mask point `H(1, i, z_i, 0)` or a check point `H(0, i, z_i, j)`
/// with `j < h` (Lemma 3.11). Each predicate is isolated here.
mod solved_set_predicate {
    use super::*;
    use merkle_witness_encryption::oracle::Query;

    fn scheme() -> WitnessEncryption<CircuitSat> {
        WitnessEncryption::new(CircuitSat, Params::with_log2_keys(4).unwrap())
    }

    /// Mask queries alone, at every key of the support's puzzles, solve
    /// exactly those puzzles, and the extractor recovers a witness.
    #[test]
    fn mask_queries_alone_solve_puzzles() {
        let we = scheme();
        let c = satisfiable();
        let support = CircuitSat.support(&c, &[true, false]).unwrap();
        let keys = we.params().keys();
        let mut adversary = |_: &Ciphertext, oracle: &mut dyn RandomOracle| {
            for &i in &support {
                for key in 0..keys {
                    oracle.query(Query::Mask {
                        index: i as u64,
                        key,
                    });
                }
            }
            false
        };
        let mut rng = ChaCha20Rng::seed_from_u64(60);
        match extract(&we, &c, &mut adversary, &mut rng).unwrap() {
            Extraction::Witness(w) => assert!(c.eval(&w).unwrap()),
            other => panic!("expected a witness, got {other:?}"),
        }
    }

    /// Check points with `j ≥ h` are not part of any puzzle.
    #[test]
    fn tag_queries_beyond_h_solve_nothing() {
        let we = scheme();
        let c = satisfiable();
        let (m, keys, h) = (
            CircuitSat.columns(&c),
            we.params().keys(),
            u32::from(we.params().hashes()),
        );
        let mut adversary = |_: &Ciphertext, oracle: &mut dyn RandomOracle| {
            for i in 0..m {
                for key in 0..keys {
                    oracle.query(Query::Tag {
                        index: i as u64,
                        key,
                        j: h,
                    });
                }
            }
            false
        };
        let mut rng = ChaCha20Rng::seed_from_u64(61);
        assert_eq!(
            extract(&we, &c, &mut adversary, &mut rng).unwrap(),
            Extraction::NotInSpan(0)
        );
    }

    /// Queries at keys outside `[D]`, or at puzzles that do not exist, solve
    /// nothing.
    #[test]
    fn wrong_keys_and_indices_solve_nothing() {
        let we = scheme();
        let c = satisfiable();
        let (m, keys) = (CircuitSat.columns(&c), we.params().keys());
        let mut adversary = |_: &Ciphertext, oracle: &mut dyn RandomOracle| {
            for i in 0..m as u64 {
                for key in keys..2 * keys {
                    oracle.query(Query::Tag {
                        index: i,
                        key,
                        j: 0,
                    });
                    oracle.query(Query::Mask { index: i, key });
                }
            }
            for key in 0..keys {
                oracle.query(Query::Mask {
                    index: m as u64,
                    key,
                });
            }
            false
        };
        let mut rng = ChaCha20Rng::seed_from_u64(62);
        assert_eq!(
            extract(&we, &c, &mut adversary, &mut rng).unwrap(),
            Extraction::NotInSpan(0)
        );
    }
}
