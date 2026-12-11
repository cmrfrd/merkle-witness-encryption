//! Criterion benchmarks for every layer of the scheme.
//!
//! Run all with `cargo bench`, or one group with e.g. `cargo bench -- puzzle`.
//! Inputs come from a fixed-seed RNG, so ciphertexts, and hence puzzle-solving
//! times, are identical across runs.

use std::hint::black_box;
use std::time::Duration;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use merkle_witness_encryption::circuit::{Circuit, Gate, TruthTable, Wire};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::gf2::{BitMatrix, BitVec};
use merkle_witness_encryption::oracle::{Query, RandomOracle, Sha256Oracle};
use merkle_witness_encryption::reduction::{Reduction, SdStatement, SyndromeDecoding};
use merkle_witness_encryption::syndrome::SyndromeInstance;
use merkle_witness_encryption::{Ciphertext, Params, WitnessEncryption, puzzle, sharing};
use rand_chacha::ChaCha20Rng;
use rand_core::{Rng, SeedableRng};

fn rng() -> ChaCha20Rng {
    ChaCha20Rng::seed_from_u64(0xbe0c)
}

/// A random circuit with `n` inputs and `g` gates, and an input satisfying it.
fn random_circuit(n: usize, g: usize, rng: &mut ChaCha20Rng) -> (Circuit, Vec<bool>) {
    let mut gates: Vec<Gate> = (0..g)
        .map(|i| Gate {
            table: TruthTable::new((rng.next_u32() % 16) as u8).unwrap(),
            a: Wire::new(rng.next_u32() as usize % (n + i)),
            b: Wire::new(rng.next_u32() as usize % (n + i)),
        })
        .collect();
    let input: Vec<bool> = (0..n).map(|_| rng.next_u32() & 1 == 1).collect();
    let out = n + g - 1;
    let circuit = Circuit::new(n, gates.clone(), Wire::new(out)).unwrap();
    if circuit.eval(&input).unwrap() {
        return (circuit, input);
    }
    gates.push(Gate {
        table: TruthTable::NOT_A,
        a: Wire::new(out),
        b: Wire::new(out),
    });
    (Circuit::new(n, gates, Wire::new(out + 1)).unwrap(), input)
}

/// A random syndrome decoding statement with a planted solution of weight `k`.
fn planted_sd(
    rows: usize,
    cols: usize,
    k: usize,
    rng: &mut ChaCha20Rng,
) -> (SdStatement, Vec<usize>) {
    let matrix = BitMatrix::random(rows, cols, rng);
    let witness: Vec<usize> = (0..k).map(|j| j * cols / k).collect();
    let target = matrix.sum_columns(&witness);
    let instance = SyndromeInstance::new(matrix, target).unwrap();
    (SdStatement::new(instance, k), witness)
}

fn oracle(c: &mut Criterion) {
    let mut group = c.benchmark_group("oracle");
    let mut h = Sha256Oracle::new(&[7; 32], &[0; 32]);
    group.throughput(Throughput::Elements(1));
    group.bench_function("query", |b| {
        let mut key = 0u64;
        b.iter(|| {
            key += 1;
            black_box(h.query(Query::Tag {
                index: 3,
                key,
                j: 0,
            }))
        });
    });
    group.finish();
}

fn puzzles(c: &mut Criterion) {
    let mut group = c.benchmark_group("puzzle");
    for log2 in [10u8, 14] {
        let params = Params::with_log2_keys(log2).unwrap();
        let mut h = Sha256Oracle::new(&[1; 32], &[0; 32]);
        let mut tags = vec![0u8; params.puzzle_tag_len()];
        // Worst case: the planted key is the last one tried.
        let masked =
            puzzle::generate_with_key(&mut h, params, 5, params.keys() - 1, true, &mut tags);
        group.throughput(Throughput::Elements(params.keys()));
        group.bench_with_input(
            BenchmarkId::new("solve_worst", format!("2^{log2}")),
            &params,
            |b, &p| {
                b.iter(|| black_box(puzzle::solve(&mut h, p, 5, &tags, masked)));
            },
        );
    }
    group.finish();
}

fn sharing(c: &mut Criterion) {
    let mut group = c.benchmark_group("share");
    let mut rng = rng();
    for (rows, cols) in [(256usize, 1024usize), (1024, 4096)] {
        let a = BitMatrix::random(rows, cols, &mut rng);
        let mut s = BitVec::random(rows, &mut rng);
        s.set(0, true);
        let instance = SyndromeInstance::new(a, s).unwrap();
        group.throughput(Throughput::Elements(cols as u64));
        group.bench_function(BenchmarkId::from_parameter(format!("{rows}x{cols}")), |b| {
            b.iter(|| black_box(sharing::share(&instance, true, &mut rng)));
        });
    }
    group.finish();
}

fn reduce(c: &mut Criterion) {
    let mut group = c.benchmark_group("gadget_reduce");
    let mut rng = rng();
    for gates in [256usize, 1024] {
        let (circuit, _) = random_circuit(32, gates, &mut rng);
        group.throughput(Throughput::Elements(gates as u64));
        group.bench_function(BenchmarkId::from_parameter(gates), |b| {
            b.iter(|| black_box(CircuitSat.reduce(&circuit).unwrap()));
        });
    }
    group.finish();
}

fn encrypt(c: &mut Criterion) {
    let mut group = c.benchmark_group("encrypt");
    let mut rng = rng();
    let params = Params::with_log2_keys(12).unwrap();
    for gates in [256usize, 1024] {
        let (circuit, _) = random_circuit(32, gates, &mut rng);
        let we = WitnessEncryption::new(CircuitSat, params);
        group.throughput(Throughput::Elements(CircuitSat.columns(&circuit) as u64));
        group.bench_function(BenchmarkId::new("circuit", gates), |b| {
            b.iter(|| black_box(we.encrypt(&circuit, true, &mut rng).unwrap()));
        });
    }
    let (statement, _) = planted_sd(512, 2048, 16, &mut rng);
    let we = WitnessEncryption::new(SyndromeDecoding, params);
    group.throughput(Throughput::Elements(2048));
    group.bench_function("syndrome/512x2048", |b| {
        b.iter(|| black_box(we.encrypt(&statement, true, &mut rng).unwrap()));
    });
    group.finish();
}

fn decrypt(c: &mut Criterion) {
    let mut group = c.benchmark_group("decrypt");
    group
        .sample_size(20)
        .measurement_time(Duration::from_secs(8));
    let mut rng = rng();

    let params = Params::with_log2_keys(12).unwrap();
    let (circuit, input) = random_circuit(16, 64, &mut rng);
    let we = WitnessEncryption::new(CircuitSat, params);
    let ct = we.encrypt(&circuit, true, &mut rng).unwrap();
    let k = CircuitSat.completeness_bound(&circuit) as u64;
    group.throughput(Throughput::Elements(k));
    group.bench_function("circuit/g64_d12", |b| {
        b.iter(|| black_box(we.decrypt(&circuit, &ct, &input).unwrap()));
    });

    let params = Params::with_log2_keys(16).unwrap();
    let (statement, witness) = planted_sd(256, 1024, 16, &mut rng);
    let we = WitnessEncryption::new(SyndromeDecoding, params);
    let ct = we.encrypt(&statement, true, &mut rng).unwrap();
    group.throughput(Throughput::Elements(16));
    group.bench_function("syndrome/k16_d16", |b| {
        b.iter(|| black_box(we.decrypt(&statement, &ct, &witness).unwrap()));
    });
    group.finish();
}

/// The gap reduction (Song's construction of Lemma 3.16) with the identity
/// circuit, at the smallest parameters satisfying Song's hypotheses,
/// `GapParams::toy()` (6,400 columns, 137,416 rows, 15.3 million nonzeros),
/// and at `GapParams::toy_with_gap()` (594,184 rows, 67.1 million nonzeros):
/// building the instance, the shares `Aᵀu`, decoding the honest solution,
/// and a full encrypt/decrypt over the toy.
fn gap(c: &mut Criterion) {
    use merkle_witness_encryption::circuit::CircuitBuilder;
    use merkle_witness_encryption::gap::{GapParams, GapReduction};
    use merkle_witness_encryption::reduction::Decode;

    let mut group = c.benchmark_group("gap");
    group.sample_size(20);
    let b = CircuitBuilder::new(1);
    let x = b.input(0);
    let circuit = b.build(x).unwrap();
    let gap = GapReduction::new(GapParams::toy()).unwrap();
    let with_gap = GapReduction::new(GapParams::toy_with_gap()).unwrap();
    group.bench_function("reduce/toy", |bench| {
        bench.iter(|| black_box(gap.reduce(&circuit).unwrap()));
    });
    group.bench_function("reduce/gap", |bench| {
        bench.iter(|| black_box(with_gap.reduce(&circuit).unwrap()));
    });
    let mut rng = rng();
    for (name, reduction) in [("share/toy", &gap), ("share/gap", &with_gap)] {
        let instance = reduction.reduce(&circuit).unwrap();
        group.bench_function(name, |bench| {
            bench.iter(|| black_box(sharing::share(&instance, true, &mut rng)));
        });
    }
    let support = gap.support(&circuit, &[true]).unwrap();
    group.bench_function("decode/toy", |bench| {
        bench.iter(|| black_box(gap.decode(&circuit, &support).unwrap()));
    });
    let we = WitnessEncryption::new(gap, Params::with_log2_keys(8).unwrap());
    group.bench_function("encrypt/toy", |bench| {
        bench.iter(|| black_box(we.encrypt(&circuit, true, &mut rng).unwrap()));
    });
    let ct = we.encrypt(&circuit, true, &mut rng).unwrap();
    group.bench_function("decrypt/toy", |bench| {
        bench.iter(|| black_box(we.decrypt(&circuit, &ct, &[true]).unwrap()));
    });
    group.finish();
}

fn serialization(c: &mut Criterion) {
    let mut group = c.benchmark_group("ciphertext");
    let mut rng = rng();
    let (circuit, _) = random_circuit(32, 1024, &mut rng);
    let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(12).unwrap());
    let ct = we.encrypt(&circuit, false, &mut rng).unwrap();
    let bytes = ct.to_bytes();
    group.throughput(Throughput::Bytes(bytes.len() as u64));
    group.bench_function("to_bytes", |b| b.iter(|| black_box(ct.to_bytes())));
    group.bench_function("from_bytes", |b| {
        b.iter(|| black_box(Ciphertext::from_bytes(&bytes).unwrap()));
    });
    group.finish();
}

criterion_group!(
    benches,
    gap,
    oracle,
    puzzles,
    sharing,
    reduce,
    encrypt,
    decrypt,
    serialization
);
criterion_main!(benches);
