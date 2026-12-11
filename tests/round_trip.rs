//! Property tests: Construction 4.2 decrypts correctly on random statements,
//! and ciphertext serialization round-trips.

use merkle_witness_encryption::circuit::{Circuit, Gate, TruthTable, Wire};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::gf2::{BitMatrix, BitVec};
use merkle_witness_encryption::reduction::{SdStatement, SyndromeDecoding};
use merkle_witness_encryption::syndrome::SyndromeInstance;
use merkle_witness_encryption::{Ciphertext, Params, WitnessEncryption};
use proptest::prelude::*;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

/// A random circuit together with an input that satisfies it. The output is
/// a random wire, negated if the input does not already set it to 1.
fn satisfied_circuit() -> impl Strategy<Value = (Circuit, Vec<bool>)> {
    (1usize..6, 0usize..16)
        .prop_flat_map(|(n, g)| {
            let gates = (0..g)
                .map(|i| (0u8..16, 0..n + i, 0..n + i))
                .collect::<Vec<_>>();
            (
                Just(n),
                gates,
                prop::collection::vec(any::<bool>(), n),
                0..n + g,
            )
        })
        .prop_map(|(n, gates, input, out)| {
            let mut gates: Vec<Gate> = gates
                .into_iter()
                .map(|(t, a, b)| Gate {
                    table: TruthTable::new(t).unwrap(),
                    a: Wire::new(a),
                    b: Wire::new(b),
                })
                .collect();
            let circuit = Circuit::new(n, gates.clone(), Wire::new(out)).unwrap();
            if circuit.eval(&input).unwrap() {
                return (circuit, input);
            }
            gates.push(Gate {
                table: TruthTable::NOT_A,
                a: Wire::new(out),
                b: Wire::new(out),
            });
            let negated = Circuit::new(n, gates.clone(), Wire::new(n + gates.len() - 1)).unwrap();
            (negated, input)
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Section 4.3: decryption with a satisfying input returns the bit.
    #[test]
    fn circuit_round_trip((circuit, input) in satisfied_circuit(), bit: bool, seed: u64) {
        prop_assert!(circuit.eval(&input).unwrap());
        let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(4).unwrap());
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let ct = we.encrypt(&circuit, bit, &mut rng).unwrap();
        prop_assert_eq!(we.decrypt(&circuit, &ct, &input), Ok(bit));

        let parsed = Ciphertext::from_bytes(&ct.to_bytes()).unwrap();
        prop_assert_eq!(&parsed, &ct);
        prop_assert_eq!(we.decrypt(&circuit, &parsed, &input), Ok(bit));
    }

    /// Section 4.3 for the syndrome decoding relation, with a planted solution.
    #[test]
    fn syndrome_round_trip(
        rows in 4usize..40,
        cols in 4usize..80,
        weight in 1usize..6,
        bit: bool,
        seed: u64,
    ) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let a = BitMatrix::random(rows, cols, &mut rng);
        let planted: Vec<usize> = (0..weight.min(cols)).map(|j| j * cols / weight.min(cols)).collect();
        let target = a.sum_columns(&planted);
        prop_assume!(!target.is_zero());
        let instance = SyndromeInstance::new(a, target).unwrap();
        let statement = SdStatement::new(instance, planted.len());
        let we = WitnessEncryption::new(SyndromeDecoding, Params::with_log2_keys(4).unwrap());
        let ct = we.encrypt(&statement, bit, &mut rng).unwrap();
        prop_assert_eq!(we.decrypt(&statement, &ct, &planted), Ok(bit));
    }

    /// Parsing arbitrary bytes never panics, and whatever parses re-encodes
    /// to the same bytes (the encoding is canonical).
    #[test]
    fn parsing_is_total_and_canonical(bytes in prop::collection::vec(any::<u8>(), 0..256)) {
        if let Ok(ct) = Ciphertext::from_bytes(&bytes) {
            prop_assert_eq!(ct.to_bytes(), bytes);
        }
    }

    #[test]
    fn bitvec_words_round_trip(bits in prop::collection::vec(any::<bool>(), 0..300)) {
        let v = BitVec::from_bits(bits.iter().copied());
        prop_assert_eq!(v.iter().collect::<Vec<_>>(), bits.clone());
        prop_assert_eq!(BitVec::from_words(v.len(), v.as_words().to_vec()), Some(v));
    }
}

/// Delegates `query` only, so `find_key` runs the trait's provided scan.
struct Reference(merkle_witness_encryption::oracle::Sha256Oracle);

impl merkle_witness_encryption::oracle::RandomOracle for Reference {
    fn query(
        &mut self,
        q: merkle_witness_encryption::oracle::Query,
    ) -> merkle_witness_encryption::oracle::Output {
        self.0.query(q)
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The specialized SHA-256 search returns exactly the key of the provided
    /// scan, the least key whose `h` tags all match. Short tags (`λ = 8, 16`)
    /// make spurious matches common, which exercises the least-key rule.
    #[test]
    fn specialized_find_key_matches_reference(
        log2 in 1u8..9,
        hashes in 1u8..4,
        tag_bytes in prop::sample::select(vec![1u8, 2, 3, 4, 5, 16, 32]),
        index in 0u64..1000,
        planted in any::<u64>(),
        salt in any::<[u8; 32]>(),
        statement in any::<[u8; 32]>(),
        junk in any::<bool>(),
    ) {
        use merkle_witness_encryption::oracle::{RandomOracle, Sha256Oracle};
        let params = Params::new(log2, hashes, tag_bytes).unwrap();
        let mut fast = Sha256Oracle::new(&salt, &statement);
        let mut tags = vec![0u8; params.puzzle_tag_len()];
        let key = planted & (params.keys() - 1);
        merkle_witness_encryption::puzzle::generate_with_key(&mut fast, params, index, key, true, &mut tags);
        if junk {
            // Tags that match no key, or match by accident.
            for t in &mut tags {
                *t = t.wrapping_add(1);
            }
        }
        let mut reference = Reference(Sha256Oracle::new(&salt, &statement));
        prop_assert_eq!(fast.find_key(params, index, &tags), reference.find_key(params, index, &tags));
    }
}

/// Large key spaces exercise the chunked (parallel) search. With one- and
/// two-byte tags many keys match by accident, so the result is the least
/// key only if the leftmost matching chunk wins.
#[test]
fn large_key_space_search_returns_the_least_key() {
    use merkle_witness_encryption::oracle::{RandomOracle, Sha256Oracle};
    for (log2, tag_bytes, planted) in [
        (14u8, 1u8, 16_000u64),
        (14, 2, 12_345),
        (15, 1, 30_000),
        (13, 16, 8_191),
    ] {
        let params = Params::new(log2, 1, tag_bytes).unwrap();
        let salt = [log2 ^ tag_bytes; 32];
        let statement = [tag_bytes; 32];
        let mut fast = Sha256Oracle::new(&salt, &statement);
        let mut tags = vec![0u8; params.puzzle_tag_len()];
        merkle_witness_encryption::puzzle::generate_with_key(
            &mut fast, params, 9, planted, false, &mut tags,
        );
        let mut reference = Reference(Sha256Oracle::new(&salt, &statement));
        let expected = reference.find_key(params, 9, &tags);
        assert_eq!(fast.find_key(params, 9, &tags), expected);
        if tag_bytes == 16 {
            assert_eq!(expected, Some(planted));
        } else {
            assert!(expected.unwrap() <= planted);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The specialized SHA-256 `generate` writes the same tags and masked
    /// bit as the provided method, for every parameter shape.
    #[test]
    fn specialized_generate_matches_reference(
        log2 in 1u8..20,
        hashes in 1u8..9,
        tag_bytes in 1u8..33,
        index in any::<u64>(),
        key in any::<u64>(),
        bit: bool,
        salt in any::<[u8; 32]>(),
        statement in any::<[u8; 32]>(),
    ) {
        use merkle_witness_encryption::oracle::{RandomOracle, Sha256Oracle};
        let params = Params::new(log2, hashes, tag_bytes).unwrap();
        let key = key & (params.keys() - 1);
        let mut fast_tags = vec![0u8; params.puzzle_tag_len()];
        let mut reference_tags = fast_tags.clone();
        let fast = Sha256Oracle::new(&salt, &statement).generate(params, index, key, bit, &mut fast_tags);
        let reference = Reference(Sha256Oracle::new(&salt, &statement)).generate(params, index, key, bit, &mut reference_tags);
        prop_assert_eq!(fast, reference);
        prop_assert_eq!(fast_tags, reference_tags);
    }
}
