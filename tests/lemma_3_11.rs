//! Lemma 3.11 (Merkle puzzles hide all but the solved bits), checked exactly.
//!
//! Appendix B reduces Lemma 3.11 to the *guessing game* (Definition B.1).
//! Shares `y ← Y_b` and keys `z ← [D]^M` are sampled. A deterministic
//! adaptive algorithm makes at most `Q` distinct guesses `(i, z')`, each
//! answered with `y_i` if `z' = z_i` and `⊥` otherwise, and then outputs a bit.
//! Claim B.3 states that for every `b`
//!
//! ```text
//! |Pr_0[out = 1] − Pr_1[out = 1]| ≤ Pr_b[|U| < K ∧ Rev(U)] + C(Q, K) · D^{−K},
//! ```
//!
//! where `U` is the set of solved puzzles and `Rev(U)` means `Y_0` and `Y_1`
//! have different marginals on `U`. Its proof also shows
//! `Pr_b[|U| ≥ K] ≤ C(Q, K) · D^{−K}`.
//!
//! These tests compute every probability exactly, by enumerating all keys and
//! all shares, for several adaptive strategies. The share distributions are
//! those of the scheme: `Y_b` is the distribution of `Aᵀu` for uniform `u` with
//! `⟨u, s⟩ = b` (Definition 3.12).
//!
//! Lean proves the same claim in general, for every deterministic adaptive
//! strategy and share distribution (`MerkleWE.claim_b3`, with `adv_le_rev`
//! and `tail_le`). It also proves the arithmetic of the final step,
//! `C(Q, K) · D^{−K} < 2^{−K}` for `Q ≤ KD/16` (`MerkleWE.lemma_3_11_final`).
//! These exact enumerations check the implementation-facing reading of it.

// Game sizes are tiny, so integer casts cannot truncate.
#![allow(clippy::cast_possible_truncation)]

use std::collections::{BTreeSet, HashMap};

use merkle_witness_encryption::gf2::{BitMatrix, BitVec};

/// One step of a deterministic guessing strategy.
enum Step {
    Guess(usize, u64),
    Output(bool),
}

/// A history entry: the guess and its answer (`None` for `⊥`).
type History = [(usize, u64, Option<bool>)];

/// A deterministic adaptive strategy: the next step given the history.
type Strategy = fn(&Game, &History) -> Step;

#[derive(Clone, Copy)]
struct Game {
    puzzles: usize,
    keys: u64,
    budget: usize,
}

impl Game {
    /// Plays the game. Returns the output and the set of solved puzzles.
    fn play(&self, strategy: Strategy, y: &[bool], z: &[u64]) -> (bool, BTreeSet<usize>) {
        let mut history: Vec<(usize, u64, Option<bool>)> = Vec::new();
        loop {
            match strategy(self, &history) {
                Step::Guess(i, key) => {
                    assert!(history.len() < self.budget, "strategy exceeded its budget");
                    assert!(
                        !history.iter().any(|&(j, k, _)| (j, k) == (i, key)),
                        "strategy repeated a guess"
                    );
                    let answer = (z[i] == key).then_some(y[i]);
                    history.push((i, key, answer));
                }
                Step::Output(bit) => {
                    let solved = history
                        .iter()
                        .filter(|h| h.2.is_some())
                        .map(|h| h.0)
                        .collect();
                    return (bit, solved);
                }
            }
        }
    }
}

fn solved_bits(history: &History) -> impl Iterator<Item = (usize, bool)> + '_ {
    history
        .iter()
        .filter_map(|&(i, _, a)| a.map(|bit| (i, bit)))
}

/// Solve puzzle 0 by trying keys in order, then puzzle 1, and so on. Output
/// the XOR of the solved bits.
fn sequential(game: &Game, history: &History) -> Step {
    if history.len() == game.budget {
        return Step::Output(solved_bits(history).fold(false, |acc, (_, b)| acc ^ b));
    }
    let solved: BTreeSet<usize> = solved_bits(history).map(|(i, _)| i).collect();
    let Some(target) = (0..game.puzzles).find(|i| !solved.contains(i)) else {
        return Step::Output(solved_bits(history).fold(false, |acc, (_, b)| acc ^ b));
    };
    let tried = history.iter().filter(|h| h.0 == target).count() as u64;
    if tried == game.keys {
        return Step::Output(false);
    }
    Step::Guess(target, tried)
}

/// Key 0 on every puzzle, then key 1 on every unsolved puzzle, and so on.
/// Output 1 iff every solved bit is 1.
fn round_robin(game: &Game, history: &History) -> Step {
    let output = || Step::Output(solved_bits(history).all(|(_, b)| b));
    if history.len() == game.budget {
        return output();
    }
    let solved: BTreeSet<usize> = solved_bits(history).map(|(i, _)| i).collect();
    for key in 0..game.keys {
        for i in 0..game.puzzles {
            if !solved.contains(&i) && !history.iter().any(|h| (h.0, h.1) == (i, key)) {
                return Step::Guess(i, key);
            }
        }
    }
    output()
}

/// Starts on puzzle 0. After solving a puzzle with bit 1 it jumps to the
/// last puzzle, otherwise it moves to the next. Outputs the last solved bit.
fn bit_adaptive(game: &Game, history: &History) -> Step {
    let last = solved_bits(history).last();
    let output = Step::Output(last.is_some_and(|(_, b)| b));
    if history.len() == game.budget {
        return output;
    }
    let solved: BTreeSet<usize> = solved_bits(history).map(|(i, _)| i).collect();
    let preferred = match last {
        None => 0,
        Some((_, true)) => game.puzzles - 1,
        Some((i, false)) => (i + 1) % game.puzzles,
    };
    let target = (0..game.puzzles)
        .map(|d| (preferred + d) % game.puzzles)
        .find(|i| !solved.contains(i));
    let Some(target) = target else { return output };
    let next_key = (0..game.keys).find(|&k| !history.iter().any(|h| (h.0, h.1) == (target, k)));
    next_key.map_or(output, |k| Step::Guess(target, k))
}

/// Guesses in a fixed scrambled order over all `(puzzle, key)` pairs, skipping
/// solved puzzles. Outputs the parity of the solved indices whose bit is 1.
fn scrambled(game: &Game, history: &History) -> Step {
    let output = || Step::Output(solved_bits(history).filter(|&(_, b)| b).count() % 2 == 1);
    if history.len() == game.budget {
        return output();
    }
    let solved: BTreeSet<usize> = solved_bits(history).map(|(i, _)| i).collect();
    let total = game.puzzles as u64 * game.keys;
    (0..total)
        .map(|n| (n * 7 + 3) % total)
        .map(|n| ((n % game.puzzles as u64) as usize, n / game.puzzles as u64))
        .find(|&(i, k)| !solved.contains(&i) && !history.iter().any(|h| (h.0, h.1) == (i, k)))
        .map_or_else(output, |(i, k)| Step::Guess(i, k))
}

/// The support of `Y_b`: the shares `Aᵀu` for every `u` with `⟨u, s⟩ = b`,
/// each with weight one.
fn share_vectors(a: &BitMatrix, s: &BitVec, bit: bool) -> Vec<Vec<bool>> {
    let rows = a.rows();
    (0u32..1 << rows)
        .map(|code| BitVec::from_bits((0..rows).map(|r| code >> r & 1 == 1)))
        .filter(|u| u.dot(s) == bit)
        .map(|u| a.transpose_mul_vec(&u).iter().collect())
        .collect()
}

/// `Rev(U)`: `Y_0` and `Y_1` have different marginals on `U`.
fn reveals(y0: &[Vec<bool>], y1: &[Vec<bool>], set: &BTreeSet<usize>) -> bool {
    let histogram = |ys: &[Vec<bool>]| {
        let mut h: HashMap<Vec<bool>, u32> = HashMap::new();
        for y in ys {
            *h.entry(set.iter().map(|&i| y[i]).collect()).or_default() += 1;
        }
        h
    };
    histogram(y0) != histogram(y1)
}

fn binomial(n: u128, k: u128) -> u128 {
    if k > n {
        return 0;
    }
    (0..k).fold(1, |acc, j| acc * (n - j) / (j + 1))
}

/// Exact probabilities in the guessing game, as counts over the uniform
/// space `support(Y_b) × [D]^M`.
struct Counts {
    total: u128,
    output_one: u128,
    many_solved: u128,
    rev_and_few: u128,
}

fn count(
    game: &Game,
    strategy: Strategy,
    ys: &[Vec<bool>],
    other: &[Vec<bool>],
    big_k: usize,
    y_is_0: bool,
) -> Counts {
    let mut c = Counts {
        total: 0,
        output_one: 0,
        many_solved: 0,
        rev_and_few: 0,
    };
    let key_tuples = game.keys.pow(game.puzzles as u32);
    for y in ys {
        for code in 0..key_tuples {
            let z: Vec<u64> = (0..game.puzzles)
                .map(|i| code / game.keys.pow(i as u32) % game.keys)
                .collect();
            let (out, solved) = game.play(strategy, y, &z);
            c.total += 1;
            c.output_one += u128::from(out);
            if solved.len() >= big_k {
                c.many_solved += 1;
            } else {
                let (y0, y1) = if y_is_0 { (ys, other) } else { (other, ys) };
                c.rev_and_few += u128::from(reveals(y0, y1, &solved));
            }
        }
    }
    c
}

/// Checks Claim B.3 and its `|U| >= K` bound exactly, for one instance.
fn check_claim_b3(game: Game, big_k: usize, a: &BitMatrix, s: &BitVec) {
    let y0 = share_vectors(a, s, false);
    let y1 = share_vectors(a, s, true);
    // Bound C(Q, K) · D^{−K} = bound_num / bound_den.
    let bound_num = binomial(game.budget as u128, big_k as u128);
    let bound_den = u128::from(game.keys).pow(big_k as u32);

    let strategies: [Strategy; 4] = [sequential, round_robin, bit_adaptive, scrambled];
    for strategy in strategies {
        let c0 = count(&game, strategy, &y0, &y1, big_k, true);
        let c1 = count(&game, strategy, &y1, &y0, big_k, false);
        assert_eq!(c0.total, c1.total);
        let total = c0.total;
        let gap = c0.output_one.abs_diff(c1.output_one);

        for c in [&c0, &c1] {
            // Pr_b[|U| ≥ K] ≤ C(Q, K) D^{−K}.
            assert!(
                c.many_solved * bound_den <= bound_num * total,
                "|U| >= K bound violated"
            );
            // |Pr_0 − Pr_1| ≤ Pr_b[|U| < K ∧ Rev] + C(Q, K) D^{−K}.
            assert!(
                gap * bound_den <= c.rev_and_few * bound_den + bound_num * total,
                "Claim B.3 violated: gap {gap}/{total}, rev {}/{total}, bound {bound_num}/{bound_den}",
                c.rev_and_few
            );
        }
    }
}

/// Instances `(A, s)` whose minimum solution weight is 1, 2 and 3, with three
/// columns.
fn instances() -> Vec<(BitMatrix, BitVec, usize)> {
    let col = |bits: &[usize]| BitVec::from_indices(3, bits.iter().copied());
    let a = BitMatrix::from_columns(3, &[col(&[0]), col(&[1]), col(&[2])]);
    vec![
        (a.clone(), col(&[0]), 1),
        (a.clone(), col(&[0, 1]), 2),
        (a, col(&[0, 1, 2]), 3),
    ]
}

#[test]
fn paper_claim_b3_exact_small_instances() {
    for (a, s, min_weight) in instances() {
        for budget in 1..=6 {
            for big_k in 1..=3 {
                let game = Game {
                    puzzles: 3,
                    keys: 4,
                    budget,
                };
                check_claim_b3(game, big_k, &a, &s);
            }
        }
        // With K = minimum weight, every U with |U| < K hides the bit, so
        // the advantage is at most C(Q, K) D^{−K}.
        let game = Game {
            puzzles: 3,
            keys: 4,
            budget: 5,
        };
        check_claim_b3(game, min_weight, &a, &s);
    }
}

/// The bound `C(Q, K) · D^{−K}` is tight: the sequential strategy with
/// `M = K = 2`, `D = 16` and `Q = 8` solves both puzzles with probability
/// exactly `C(8, 2) / 16² = 28/256`.
#[test]
fn paper_claim_b3_bound_is_tight() {
    let game = Game {
        puzzles: 2,
        keys: 16,
        budget: 8,
    };
    let col = |bits: &[usize]| BitVec::from_indices(2, bits.iter().copied());
    let a = BitMatrix::from_columns(2, &[col(&[0]), col(&[1])]);
    let s = col(&[0, 1]);
    let y0 = share_vectors(&a, &s, false);
    let y1 = share_vectors(&a, &s, true);
    let c = count(&game, sequential, &y0, &y1, 2, true);
    assert_eq!(c.many_solved * 256, 28 * c.total);
    check_claim_b3(game, 2, &a, &s);
}
