//! A gadget reduction from circuit satisfiability to syndrome decoding.
//!
//! This reduction is not from the paper, which uses the gap reduction —
//! Song's construction of Lemma 3.16 (see [`crate::reduction`]). It is the
//! simplest reduction with a provable gap, and it is what makes the scheme
//! runnable on circuits. Every claim below is machine-checked in
//! `proofs/MerkleWE/Gadget.lean`.
//!
//! # The instance
//!
//! For a circuit with `n` inputs, `g` gates and `W = n + g` wires, there are
//! two kinds of columns, each claiming a local fact about an evaluation:
//!
//! * `wire(w, v)` for every wire `w` and value `v`: "wire `w` carries `v`";
//! * `gate(i, a, b)` for every gate `i` and `a, b ∈ {0, 1}`: "gate `i` reads
//!   `(a, b)`".
//!
//! The rows (equations over 𝔽₂ on the chosen columns) are:
//!
//! * `wire_group(w)`, target 1: `wire(w, 0) + wire(w, 1)`;
//! * `gate_group(i)`, target 1: `Σ_{a,b} gate(i, a, b)`;
//! * `cons(i, p, v)`, target 0, for each position `p ∈ {A, B, Out}` of gate
//!   `i` and value `v`: `wire(w_p, v) + Σ {gate(i, a, b) : val_p(a, b) = v}`,
//!   where `w_A, w_B` are the gate's input wires, `w_Out = n + i`,
//!   `val_A = a`, `val_B = b` and `val_Out = table(a, b)`;
//! * `pin`, target 1: `wire(out, 1)`.
//!
//! So `M = 2W + 4g` and `ℓ = W + 7g + 1 = n + 8g + 1`. Consistency rows are keyed by
//! *position*, so a gate reading one wire twice (such as `NOT`) gets separate
//! rows for `A` and `B`.
//!
//! # The gap
//!
//! Every column lies in exactly one group row, whose target is 1, so a
//! solution picks an odd number of columns from each of the `W + g` groups.
//! Hence every solution has at least `k = W + g = n + 2g` columns, and its
//! size has the parity of `k`. A solution with exactly `k` columns picks one
//! column per group. The consistency rows then force the gate columns to agree
//! with the wire columns, so the wire values form an evaluation of the
//! circuit, and the pin row makes the output 1. So:
//!
//! * **Completeness:** an honest evaluation on a satisfying input is a solution
//!   with `k` columns.
//! * **Soundness:** if the circuit is unsatisfiable, every solution has at
//!   least `K = k + 2` columns.
//! * **Decoding:** a solution with fewer than `K` columns has exactly `k`, and
//!   its input-wire columns are a satisfying input.
//!
//! `K/k` is barely above one. Lemma 3.11 then only covers adversaries with
//! about `KD/16` queries, fewer than the `kD/2` an honest decryptor needs. So
//! the gadget gives a fully working, extractable scheme, but **no meaningful
//! fine-grained security**. That requires a large-gap reduction such as
//! the gap reduction ([`crate::gap`]).

use alloc::borrow::Cow;
use alloc::vec;
use alloc::vec::Vec;

use crate::Error;
use crate::circuit::Circuit;
use crate::gf2::{BitVec, SparseBuilder, SparseMatrix};
use crate::oracle::{StatementDigest, StatementHasher};
use crate::reduction::{Decode, Reduction};
use crate::syndrome::SyndromeInstance;

/// The gadget reduction from circuit satisfiability (see the module docs).
///
/// Statements are [`Circuit`]s and witnesses are input assignments.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CircuitSat;

/// Absorbs the unambiguous encoding of a circuit shared by the circuit
/// reductions' digests: `le64(n) ‖ le64(g)`, then the gates as one byte
/// string of 9-byte records `table ‖ le32(a) ‖ le32(b)`, then `le64(out)`.
/// Wire indices fit in 32 bits by construction of [`Circuit`].
pub(crate) fn absorb_circuit(hasher: &mut StatementHasher, circuit: &Circuit) {
    let mut gates = Vec::with_capacity(9 * circuit.gates().len());
    for gate in circuit.gates() {
        gates.push(gate.table.bits());
        for wire in [gate.a, gate.b] {
            let index = u32::try_from(wire.index()).expect("wire indices fit in 32 bits");
            gates.extend_from_slice(&index.to_le_bytes());
        }
    }
    hasher
        .u64(circuit.inputs() as u64)
        .u64(circuit.gates().len() as u64)
        .bytes(&gates)
        .u64(circuit.output().index() as u64);
}

/// Index arithmetic for the gadget's columns and rows.
#[derive(Clone, Copy, Debug)]
struct Layout {
    /// Number of wires `W = n + g`.
    wires: usize,
    /// Number of gates `g`.
    gates: usize,
}

/// Positions of a gate: its two inputs and its output.
const POSITIONS: usize = 3;

impl Layout {
    fn new(circuit: &Circuit) -> Self {
        Self {
            wires: circuit.wires(),
            gates: circuit.gates().len(),
        }
    }

    const fn columns(self) -> usize {
        2 * self.wires + 4 * self.gates
    }

    const fn rows(self) -> usize {
        self.wires + self.gates + 2 * POSITIONS * self.gates + 1
    }

    const fn wire_col(wire: usize, value: bool) -> usize {
        2 * wire + value as usize
    }

    const fn gate_col(self, gate: usize, a: bool, b: bool) -> usize {
        2 * self.wires + 4 * gate + 2 * a as usize + b as usize
    }

    const fn wire_group_row(wire: usize) -> usize {
        wire
    }

    const fn gate_group_row(self, gate: usize) -> usize {
        self.wires + gate
    }

    const fn cons_row(self, gate: usize, position: usize, value: bool) -> usize {
        self.wires + self.gates + 2 * POSITIONS * gate + 2 * position + value as usize
    }

    const fn pin_row(self) -> usize {
        self.wires + self.gates + 2 * POSITIONS * self.gates
    }
}

impl Reduction for CircuitSat {
    type Statement = Circuit;
    type Witness = [bool];
    type Matrix = SparseMatrix;

    fn reduce<'x>(
        &self,
        circuit: &'x Circuit,
    ) -> Result<Cow<'x, SyndromeInstance<SparseMatrix>>, Error> {
        let layout = Layout::new(circuit);
        let n = circuit.inputs();
        let gates = circuit.gates();

        // The consistency rows of each wire, `cons(i, p, ·)` for every gate
        // `i` and position `p` that refer to it, in increasing row order.
        let mut uses = vec![0usize; layout.wires + 1];
        for (i, gate) in gates.iter().enumerate() {
            for w in [gate.a.index(), gate.b.index(), n + i] {
                uses[w + 1] += 1;
            }
        }
        for w in 0..layout.wires {
            uses[w + 1] += uses[w];
        }
        // `refs` lists, per wire, the row `cons(i, p, 0)` of each reference;
        // the row for value `v` is that row plus `v`.
        let mut fill = uses.clone();
        let mut refs = vec![0usize; 3 * layout.gates];
        for (i, gate) in gates.iter().enumerate() {
            for (p, w) in [gate.a.index(), gate.b.index(), n + i]
                .into_iter()
                .enumerate()
            {
                refs[fill[w]] = layout.cons_row(i, p, false);
                fill[w] += 1;
            }
        }

        let nonzeros = 2 * layout.wires + 6 * layout.gates + 1 + 16 * layout.gates;
        let mut a = SparseBuilder::with_capacity(layout.rows(), layout.columns(), nonzeros);
        let out = circuit.output().index();
        for w in 0..layout.wires {
            for v in [false, true] {
                a.push(Layout::wire_group_row(w));
                for &row in &refs[uses[w]..uses[w + 1]] {
                    a.push(row + usize::from(v));
                }
                if w == out && v {
                    a.push(layout.pin_row());
                }
                a.end_sorted_column();
            }
        }
        for (i, gate) in gates.iter().enumerate() {
            for x in [false, true] {
                for y in [false, true] {
                    a.push(layout.gate_group_row(i));
                    a.push(layout.cons_row(i, 0, x));
                    a.push(layout.cons_row(i, 1, y));
                    a.push(layout.cons_row(i, 2, gate.table.eval(x, y)));
                    a.end_sorted_column();
                }
            }
        }

        let mut target = BitVec::zeros(layout.rows());
        for row in (0..layout.wires + layout.gates).chain([layout.pin_row()]) {
            target.set(row, true);
        }
        SyndromeInstance::new(a.build(), target).map(Cow::Owned)
    }

    fn columns(&self, circuit: &Circuit) -> usize {
        Layout::new(circuit).columns()
    }

    /// Encodes `le64(n) ‖ le64(g)`, then the gates as one byte string of
    /// 9-byte records `table ‖ le32(a) ‖ le32(b)`, then `le64(out)`. Wire
    /// indices fit in 32 bits by construction of [`Circuit`].
    fn digest(&self, circuit: &Circuit) -> StatementDigest {
        let mut hasher = StatementHasher::new(b"circuit-sat/v1");
        absorb_circuit(&mut hasher, circuit);
        hasher.finish()
    }

    fn support(&self, circuit: &Circuit, input: &[bool]) -> Option<Vec<usize>> {
        let values = circuit.eval_wires(input).ok()?;
        if !values[circuit.output().index()] {
            return None;
        }
        let layout = Layout::new(circuit);
        let wires = values
            .iter()
            .enumerate()
            .map(|(w, &v)| Layout::wire_col(w, v));
        let gates =
            circuit.gates().iter().enumerate().map(|(i, gate)| {
                layout.gate_col(i, values[gate.a.index()], values[gate.b.index()])
            });
        Some(wires.chain(gates).collect())
    }

    /// `k = n + 2g`: one column per wire and one per gate.
    fn completeness_bound(&self, circuit: &Circuit) -> usize {
        circuit.wires() + circuit.gates().len()
    }

    /// `K = k + 2`.
    fn soundness_bound(&self, circuit: &Circuit) -> usize {
        self.completeness_bound(circuit) + 2
    }
}

impl Decode for CircuitSat {
    /// Reads the input wires off the solution: input `j` is 1 iff the
    /// column `wire(j, 1)` is chosen. Returns the assignment only if it
    /// satisfies the circuit, so every returned witness is valid.
    fn decode(&self, circuit: &Circuit, solution: &[usize]) -> Option<Vec<bool>> {
        let input: Vec<bool> = (0..circuit.inputs())
            .map(|j| solution.binary_search(&Layout::wire_col(j, true)).is_ok())
            .collect();
        circuit.eval(&input).ok()?.then_some(input)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{CircuitBuilder, Gate, TruthTable, Wire};
    use crate::gf2::{Matrix, XorBasis};

    /// All solutions of `(A, s)`, as an affine space `e₀ + ker A`, by Gaussian
    /// elimination. Returns `None` if there is no solution.
    fn all_solutions(instance: &SyndromeInstance<SparseMatrix>) -> Option<Vec<BitVec>> {
        let a = instance.matrix();
        let mut basis = XorBasis::new(a.rows());
        let mut kernel = Vec::new();
        for c in 0..a.cols() {
            let column = a.column(c);
            if let Some(dependency) = basis.representation(&column) {
                // a_c = Σ_{j ∈ dependency} a_j, so e_c + e_dependency ∈ ker A.
                kernel.push(BitVec::from_indices(
                    a.cols(),
                    dependency.into_iter().chain([c]),
                ));
            }
            basis.insert(&column);
        }
        let particular = BitVec::from_indices(a.cols(), basis.representation(instance.target())?);
        let dim = kernel.len();
        assert!(dim <= 16, "kernel too large to enumerate");
        Some(
            (0u32..1 << dim)
                .map(|mask| {
                    let mut e = particular.clone();
                    for (j, k) in kernel.iter().enumerate() {
                        if mask >> j & 1 == 1 {
                            e ^= k;
                        }
                    }
                    e
                })
                .collect(),
        )
    }

    fn inputs(n: usize) -> impl Iterator<Item = Vec<bool>> {
        (0u32..1 << n).map(move |bits| (0..n).map(|j| bits >> j & 1 == 1).collect())
    }

    /// Checks every property of the gadget on one circuit, by exhaustion.
    fn check_circuit(circuit: &Circuit) {
        let instance = CircuitSat.reduce(circuit).unwrap();
        let k = CircuitSat.completeness_bound(circuit);
        let big_k = CircuitSat.soundness_bound(circuit);
        assert_eq!(instance.columns(), CircuitSat.columns(circuit));
        assert_eq!(
            instance.columns(),
            2 * circuit.inputs() + 6 * circuit.gates().len()
        );
        assert_eq!(
            instance.rows(),
            circuit.inputs() + 8 * circuit.gates().len() + 1
        );

        // Completeness: every satisfying input gives a solution of size k.
        let mut satisfiable = false;
        for x in inputs(circuit.inputs()) {
            let sat = circuit.eval(&x).unwrap();
            satisfiable |= sat;
            match CircuitSat.support(circuit, &x) {
                Some(s) => {
                    assert!(sat);
                    assert_eq!(s.len(), k);
                    assert!(instance.is_solution(&s));
                    assert_eq!(CircuitSat.decode(circuit, &s), Some(x.clone()));
                }
                None => assert!(!sat),
            }
        }

        // Soundness and decoding, over all solutions.
        let solutions = all_solutions(&instance).unwrap_or_default();
        for e in &solutions {
            let weight = e.weight();
            assert!(weight >= k, "solution lighter than k");
            assert_eq!(weight % 2, k % 2, "solution weight has the wrong parity");
            if weight < big_k {
                let support: Vec<usize> = e.iter_ones().collect();
                let w = CircuitSat
                    .decode(circuit, &support)
                    .expect("small solution must decode");
                assert!(circuit.eval(&w).unwrap());
            }
        }
        if satisfiable {
            assert_eq!(solutions.iter().map(BitVec::weight).min(), Some(k));
        } else {
            assert!(solutions.iter().all(|e| e.weight() >= big_k));
        }
    }

    /// Exhaustive check over every circuit with at most two inputs and two
    /// gates: all 16 truth tables, all wirings and all output wires.
    /// Lean: `MerkleWE.support_isSolution`, `MerkleWE.solution_card_ge`,
    /// `MerkleWE.solution_card_parity`, `MerkleWE.decode_sound`.
    #[test]
    fn gadget_is_complete_sound_and_decodable_on_all_small_circuits() {
        let mut checked = 0;
        for n in 1..=2usize {
            for g in 0..=2usize {
                let wirings: Vec<Vec<Gate>> = (0..g).fold(vec![Vec::new()], |acc, i| {
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for table in 0..16u8 {
                            for a in 0..n + i {
                                for b in 0..n + i {
                                    let mut gates = prefix.clone();
                                    gates.push(Gate {
                                        table: TruthTable::new(table).unwrap(),
                                        a: Wire::new(a),
                                        b: Wire::new(b),
                                    });
                                    next.push(gates);
                                }
                            }
                        }
                    }
                    next
                });
                for gates in wirings {
                    for out in 0..n + g {
                        check_circuit(&Circuit::new(n, gates.clone(), Wire::new(out)).unwrap());
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 40_000, "checked only {checked} circuits");
    }

    #[test]
    fn unsatisfiable_circuit_has_only_heavy_solutions() {
        // x ∧ ¬x.
        let mut b = CircuitBuilder::new(1);
        let x = b.input(0);
        let not_x = b.not(x);
        let out = b.and(x, not_x);
        let c = b.build(out).unwrap();
        check_circuit(&c);
        assert_eq!(CircuitSat.support(&c, &[true]), None);
        assert_eq!(CircuitSat.support(&c, &[false]), None);
    }

    /// The statement encoding is pinned by a digest computed independently
    /// (Python `hashlib`) for `x0 ∧ ¬x1`: n = 2, gates `NOT_A(1, 1)` and
    /// `AND(0, 2)`, output 3.
    #[test]
    fn digest_known_answer() {
        let mut b = CircuitBuilder::new(2);
        let (x0, x1) = (b.input(0), b.input(1));
        let n = b.not(x1);
        let out = b.and(x0, n);
        let c = b.build(out).unwrap();
        let hex = CircuitSat
            .digest(&c)
            .iter()
            .fold(alloc::string::String::new(), |mut s, byte| {
                use core::fmt::Write;
                write!(s, "{byte:02x}").unwrap();
                s
            });
        assert_eq!(hex, DIGEST_KAT);
    }

    const DIGEST_KAT: &str = "b5ccacb5df8c553782eb0b3d56b30ac554ab571f4303eb5a52d27b03c3042544";

    #[test]
    fn wrong_witness_length_is_rejected() {
        let b = CircuitBuilder::new(2);
        let out = b.input(1);
        let c = b.build(out).unwrap();
        assert_eq!(CircuitSat.support(&c, &[true]), None);
        assert_eq!(CircuitSat.support(&c, &[false, true]), Some(vec![0, 3]));
    }
}
