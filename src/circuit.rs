//! Boolean circuits: the statements of circuit satisfiability
//! (Definition 3.2).
//!
//! A circuit has `n >= 1` input wires `0, …, n − 1` and `g` gates. Gate `i`
//! drives wire `n + i` and reads two earlier wires, which may coincide. Each
//! gate computes an arbitrary binary [`TruthTable`], so every Boolean function
//! of two variables, including `NOT` and constants, is a single gate.
//!
//! ```
//! use merkle_witness_encryption::circuit::CircuitBuilder;
//!
//! // x0 ∧ ¬x1
//! let mut b = CircuitBuilder::new(2);
//! let (x0, x1) = (b.input(0), b.input(1));
//! let not_x1 = b.not(x1);
//! let out = b.and(x0, not_x1);
//! let circuit = b.build(out)?;
//! assert!(circuit.eval(&[true, false])?);
//! assert!(!circuit.eval(&[true, true])?);
//! # Ok::<(), merkle_witness_encryption::Error>(())
//! ```

use alloc::vec::Vec;

use crate::Error;

/// A wire: an input or the output of a gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Wire(u32);

impl Wire {
    /// The wire with the given index.
    ///
    /// # Panics
    ///
    /// Panics if `index` does not fit in 32 bits.
    #[must_use]
    pub fn new(index: usize) -> Self {
        Self(u32::try_from(index).expect("wire index exceeds u32::MAX"))
    }

    /// The wire's index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// The truth table of a binary gate. Bit `2a + b` is the output on inputs
/// `(a, b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TruthTable(u8);

impl TruthTable {
    /// `a ∧ b`.
    pub const AND: Self = Self(0b1000);
    /// `a ∨ b`.
    pub const OR: Self = Self(0b1110);
    /// `a ⊕ b`.
    pub const XOR: Self = Self(0b0110);
    /// `¬(a ∧ b)`.
    pub const NAND: Self = Self(0b0111);
    /// `¬(a ∨ b)`.
    pub const NOR: Self = Self(0b0001);
    /// `¬(a ⊕ b)`.
    pub const XNOR: Self = Self(0b1001);
    /// `¬a`, ignoring `b`.
    pub const NOT_A: Self = Self(0b0011);

    /// The table with the given low four bits. Returns `None` if a higher bit
    /// is set.
    #[must_use]
    pub const fn new(bits: u8) -> Option<Self> {
        if bits < 16 { Some(Self(bits)) } else { None }
    }

    /// The four table bits.
    #[must_use]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// The gate's output on inputs `(a, b)`.
    #[must_use]
    #[inline]
    pub const fn eval(self, a: bool, b: bool) -> bool {
        (self.0 >> (2 * a as u8 + b as u8)) & 1 == 1
    }
}

/// A binary gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Gate {
    /// The function the gate computes.
    pub table: TruthTable,
    /// The first input wire.
    pub a: Wire,
    /// The second input wire.
    pub b: Wire,
}

/// A Boolean circuit with one output, with its gates in topological order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Circuit {
    inputs: usize,
    gates: Vec<Gate>,
    output: Wire,
}

impl Circuit {
    /// Builds a circuit from its gates. Gate `i` drives wire `inputs + i`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] if there are no inputs, if a gate
    /// reads a wire that is not earlier than its own output, if the output
    /// wire does not exist, or if there are more than `u32::MAX` wires.
    pub fn new(inputs: usize, gates: Vec<Gate>, output: Wire) -> Result<Self, Error> {
        let wires = inputs
            .checked_add(gates.len())
            .ok_or(Error::InvalidStatement)?;
        let topological = gates
            .iter()
            .enumerate()
            .all(|(i, gate)| gate.a.index() < inputs + i && gate.b.index() < inputs + i);
        if inputs == 0 || u32::try_from(wires).is_err() || !topological || output.index() >= wires {
            return Err(Error::InvalidStatement);
        }
        Ok(Self {
            inputs,
            gates,
            output,
        })
    }

    /// The number of input wires `n`.
    #[must_use]
    pub fn inputs(&self) -> usize {
        self.inputs
    }

    /// The gates, in topological order.
    #[must_use]
    pub fn gates(&self) -> &[Gate] {
        &self.gates
    }

    /// The output wire.
    #[must_use]
    pub fn output(&self) -> Wire {
        self.output
    }

    /// The number of wires, `n + g`.
    #[must_use]
    pub fn wires(&self) -> usize {
        self.inputs + self.gates.len()
    }

    /// The value of every wire on the given input.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidWitness`] if `input.len()` is not the number of
    /// inputs.
    pub fn eval_wires(&self, input: &[bool]) -> Result<Vec<bool>, Error> {
        if input.len() != self.inputs {
            return Err(Error::InvalidWitness);
        }
        let mut values = Vec::with_capacity(self.wires());
        values.extend_from_slice(input);
        for gate in &self.gates {
            let out = gate
                .table
                .eval(values[gate.a.index()], values[gate.b.index()]);
            values.push(out);
        }
        Ok(values)
    }

    /// The circuit's output on the given input.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidWitness`] if `input.len()` is not the number of
    /// inputs.
    pub fn eval(&self, input: &[bool]) -> Result<bool, Error> {
        Ok(self.eval_wires(input)?[self.output.index()])
    }
}

/// Builds a [`Circuit`] gate by gate. Gates can only read existing wires, so
/// the result is always in topological order.
#[derive(Clone, Debug)]
pub struct CircuitBuilder {
    inputs: usize,
    gates: Vec<Gate>,
}

impl CircuitBuilder {
    /// Starts a circuit with `inputs` input wires.
    #[must_use]
    pub fn new(inputs: usize) -> Self {
        Self {
            inputs,
            gates: Vec::new(),
        }
    }

    /// Input wire `i`.
    ///
    /// # Panics
    ///
    /// Panics if `i` is not less than the number of inputs.
    #[must_use]
    pub fn input(&self, i: usize) -> Wire {
        assert!(i < self.inputs, "input {i} out of range");
        Wire::new(i)
    }

    /// Adds a gate computing `table` on `(a, b)` and returns its output wire.
    ///
    /// # Panics
    ///
    /// Panics if `a` or `b` is not an existing wire.
    pub fn gate(&mut self, table: TruthTable, a: Wire, b: Wire) -> Wire {
        let next = self.inputs + self.gates.len();
        assert!(
            a.index() < next && b.index() < next,
            "gate reads a wire that does not exist yet"
        );
        self.gates.push(Gate { table, a, b });
        Wire::new(next)
    }

    /// Adds `a ∧ b`.
    pub fn and(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(TruthTable::AND, a, b)
    }

    /// Adds `a ∨ b`.
    pub fn or(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(TruthTable::OR, a, b)
    }

    /// Adds `a ⊕ b`.
    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(TruthTable::XOR, a, b)
    }

    /// Adds `¬(a ⊕ b)`.
    pub fn xnor(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(TruthTable::XNOR, a, b)
    }

    /// Adds `¬(a ∧ b)`.
    pub fn nand(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(TruthTable::NAND, a, b)
    }

    /// Adds `¬a`.
    pub fn not(&mut self, a: Wire) -> Wire {
        self.gate(TruthTable::NOT_A, a, a)
    }

    /// Finishes the circuit with the given output wire.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] under the conditions of
    /// [`Circuit::new`].
    pub fn build(self, output: Wire) -> Result<Circuit, Error> {
        Circuit::new(self.inputs, self.gates, output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn truth_tables() {
        for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
            assert_eq!(TruthTable::AND.eval(a, b), a & b);
            assert_eq!(TruthTable::OR.eval(a, b), a | b);
            assert_eq!(TruthTable::XOR.eval(a, b), a ^ b);
            assert_eq!(TruthTable::NAND.eval(a, b), !(a & b));
            assert_eq!(TruthTable::NOR.eval(a, b), !(a | b));
            assert_eq!(TruthTable::XNOR.eval(a, b), !(a ^ b));
            assert_eq!(TruthTable::NOT_A.eval(a, b), !a);
        }
        assert_eq!(TruthTable::new(16), None);
    }

    #[test]
    fn rejects_malformed_circuits() {
        let gate = |a, b| Gate {
            table: TruthTable::AND,
            a: Wire::new(a),
            b: Wire::new(b),
        };
        assert!(Circuit::new(0, vec![], Wire::new(0)).is_err(), "no inputs");
        assert!(
            Circuit::new(2, vec![gate(0, 2)], Wire::new(2)).is_err(),
            "reads itself"
        );
        assert!(
            Circuit::new(2, vec![gate(0, 1)], Wire::new(3)).is_err(),
            "missing output"
        );
        assert!(Circuit::new(2, vec![gate(0, 1), gate(2, 1)], Wire::new(3)).is_ok());
    }

    #[test]
    fn evaluates() {
        // Majority of three.
        let mut builder = CircuitBuilder::new(3);
        let (x, y, z) = (builder.input(0), builder.input(1), builder.input(2));
        let xy = builder.and(x, y);
        let yz = builder.and(y, z);
        let xz = builder.and(x, z);
        let either = builder.or(xy, yz);
        let out = builder.or(either, xz);
        let c = builder.build(out).unwrap();
        for bits in 0..8u8 {
            let input = [bits & 1 == 1, bits & 2 == 2, bits & 4 == 4];
            let majority = input.iter().filter(|&&v| v).count() >= 2;
            assert_eq!(c.eval(&input), Ok(majority));
        }
        assert_eq!(c.eval(&[true]), Err(Error::InvalidWitness));
    }
}
