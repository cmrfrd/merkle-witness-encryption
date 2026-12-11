//! The front end of paper App. A.1: from a circuit to Song's sparse
//! quadratic encoding.
//!
//! 1. **Tseitin's transformation**, one variable per wire. Gate `i` with inputs
//!    `a, b`, output wire `o` and table `t` gives, for
//!    `(α, β) = (0,0), (0,1), (1,0), (1,1)` in that order, the clause
//!    `(a ≠ α) ∨ (b ≠ β) ∨ (o = t(α, β))`. The output clause `(out)` comes
//!    last. A witness extends to the gate values by evaluating the circuit.
//! 2. **Preprocessing** (Song §3.3), clause by clause: drop tautologies
//!    (a clause with a complementary pair), drop repeated literals keeping
//!    first occurrences, and pad to three literals by appending copies of
//!    the first literal: `[l] ↦ [l, l, l]`, `[l₁, l₂] ↦ [l₁, l₂, l₁]`. Clause
//!    order and duplicate clauses are kept. Unused wires get no
//!    coordinates.
//! 3. **Sparse quadratic encoding** (Song Lemma 3.2). Coordinates
//!    `z = (z_0, z_1, …)`: `z_0` homogenizes, and clause `c` owns the
//!    occurrence coordinates `1 + 4c + t` (`t = 0, 1, 2`) and the auxiliary
//!    coordinate `1 + 4c + 3`. The falsity bit of an occurrence is
//!    `β̃_t = z_occ + z_0` for a positive literal and `z_occ` for a negated
//!    one. In order, each clause gives `A_c = z_0 z_aux + β̃_0 β̃_1` and
//!    `B_c = z_aux β̃_2`; then every occurrence coordinate `b`, in increasing
//!    order, that is not the first occurrence of its wire gives the tie
//!    `z_0 (z_first + z_b)`.
//!
//! The formula is never trivially true or false, so the fixed promise
//! instances of App. A.1 and Song §3.3 are never needed: every gate clause
//! keeps its literal on the gate's output, which differs from its inputs,
//! so no clause becomes empty, and the output clause is always present.
//!
//! ```
//! use merkle_witness_encryption::circuit::CircuitBuilder;
//! use merkle_witness_encryption::gap::front_end::Encoding;
//!
//! // NOT x0: clauses [0+, 1+, 0+], [0−, 1−, 0−] and [1+, 1+, 1+].
//! let mut b = CircuitBuilder::new(1);
//! let x = b.input(0);
//! let out = b.not(x);
//! let encoding = Encoding::new(&b.build(out)?);
//! assert_eq!(encoding.clauses().len(), 3);
//! assert_eq!(encoding.coordinates(), 12);
//! assert_eq!(encoding.forms().len(), 13);
//! let z = encoding.assignment(&[false]).unwrap();
//! assert!(encoding.forms().iter().all(|form| !form.eval(&z)));
//! assert_eq!(encoding.readback(&z), Some(vec![false]));
//! # Ok::<(), merkle_witness_encryption::Error>(())
//! ```

use alloc::vec;
use alloc::vec::Vec;

use super::quadratic::{Form, QuadraticSystem};
use crate::Error;
use crate::circuit::Circuit;

/// A literal: a wire, unnegated (`positive`) or negated. It is true iff
/// the wire's value equals `positive`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Literal {
    wire: usize,
    positive: bool,
}

impl Literal {
    /// The literal on `wire`, unnegated if `positive`.
    #[must_use]
    pub const fn new(wire: usize, positive: bool) -> Self {
        Self { wire, positive }
    }

    /// The wire.
    #[must_use]
    pub const fn wire(self) -> usize {
        self.wire
    }

    /// Returns `true` for an unnegated literal.
    #[must_use]
    pub const fn is_positive(self) -> bool {
        self.positive
    }

    /// The literal's truth value when its wire has the given value.
    #[must_use]
    pub const fn holds(self, value: bool) -> bool {
        value == self.positive
    }
}

/// Song's sparse quadratic encoding of a circuit (paper App. A.1, Song
/// §3.3 and Lemma 3.2). See the module documentation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Encoding {
    circuit: Circuit,
    clauses: Vec<[Literal; 3]>,
    /// The coordinate of the first occurrence of each wire.
    first: Vec<Option<usize>>,
    forms: Vec<Form>,
}

impl Encoding {
    /// The encoding of `circuit`.
    #[must_use]
    pub fn new(circuit: &Circuit) -> Self {
        let clauses: Vec<[Literal; 3]> = tseitin(circuit)
            .iter()
            .filter_map(|clause| preprocess(clause))
            .collect();
        let (first, forms) = forms_of(&clauses, circuit.wires());
        Self {
            circuit: circuit.clone(),
            clauses,
            first,
            forms,
        }
    }

    /// The circuit.
    #[must_use]
    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }

    /// The preprocessed clauses, in order.
    #[must_use]
    pub fn clauses(&self) -> &[[Literal; 3]] {
        &self.clauses
    }

    /// The number of coordinates besides `z_0`: four per clause.
    #[must_use]
    pub fn coordinates(&self) -> usize {
        4 * self.clauses.len()
    }

    /// The encoding forms of Lemma 3.2, in order: `A_c`, `B_c` for each
    /// clause, then the ties. Each has at most five monomials, and there
    /// are `5·#clauses − #(wires that occur)` of them.
    #[must_use]
    pub fn forms(&self) -> &[Form] {
        &self.forms
    }

    /// The coordinate of the first occurrence of `wire`, or `None` if the
    /// wire does not occur in any clause.
    #[must_use]
    pub fn first_occurrence(&self, wire: usize) -> Option<usize> {
        self.first.get(wire).copied().flatten()
    }

    /// The honest assignment `z_0, …, z_{4m}` of an input (Lemma 3.2):
    /// `z_0 = 1`, each occurrence coordinate is its wire's value, and the
    /// auxiliary coordinate of a clause is 1 iff its first two literals are
    /// false. It is a root of every form iff the input satisfies the
    /// circuit.
    ///
    /// Returns `None` if the input has the wrong length.
    #[must_use]
    pub fn assignment(&self, input: &[bool]) -> Option<Vec<bool>> {
        let values = self.circuit.eval_wires(input).ok()?;
        let mut z = Vec::with_capacity(1 + self.coordinates());
        z.push(true);
        for clause in &self.clauses {
            z.extend(clause.iter().map(|literal| values[literal.wire]));
            let [l0, l1, _] = clause.map(|literal| literal.holds(values[literal.wire]));
            z.push(!l0 && !l1);
        }
        Some(z)
    }

    /// Reads the circuit's input back from `z`: each wire is the bit at its
    /// first occurrence, or `false` if it does not occur (paper App. A.2,
    /// step 4).
    ///
    /// Returns `None` if `z` has fewer than `1 + 4m` entries.
    #[must_use]
    pub fn readback(&self, z: &[bool]) -> Option<Vec<bool>> {
        (z.len() > self.coordinates()).then(|| {
            self.first[..self.circuit.inputs()]
                .iter()
                .map(|head| head.is_some_and(|b| z[b]))
                .collect()
        })
    }

    /// The forms as a [`QuadraticSystem`] in `vars ≥ 4m` variables; the
    /// coordinates past `4m` are padding that no form mentions.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] if `vars < 4m`.
    pub fn system(&self, vars: usize) -> Result<QuadraticSystem, Error> {
        if vars < self.coordinates() {
            return Err(Error::InvalidStatement);
        }
        QuadraticSystem::new(vars, self.forms.clone())
    }
}

/// The occurrence coordinate of position `t` of clause `c`.
const fn occurrence(c: usize, t: usize) -> usize {
    1 + 4 * c + t
}

/// The auxiliary coordinate of clause `c`.
const fn auxiliary(c: usize) -> usize {
    1 + 4 * c + 3
}

/// The first occurrence of each of `wires` wires, and the encoding forms
/// of Lemma 3.2 for the given clauses, in order.
fn forms_of(clauses: &[[Literal; 3]], wires: usize) -> (Vec<Option<usize>>, Vec<Form>) {
    let mut first = vec![None; wires];
    for (c, clause) in clauses.iter().enumerate() {
        for (t, literal) in clause.iter().enumerate() {
            first[literal.wire].get_or_insert(occurrence(c, t));
        }
    }
    let mut forms = Vec::with_capacity(5 * clauses.len());
    for (c, clause) in clauses.iter().enumerate() {
        let [o0, o1, o2] = [0, 1, 2].map(|t| occurrence(c, t));
        let aux = auxiliary(c);
        let [p0, p1, p2] = clause.map(Literal::is_positive);
        // A_c = z_0 z_aux + (z_o0 + p0 z_0)(z_o1 + p1 z_0).
        let mut a = vec![(0, aux), (o0, o1)];
        if p1 {
            a.push((0, o0));
        }
        if p0 {
            a.push((0, o1));
        }
        if p0 && p1 {
            a.push((0, 0));
        }
        forms.push(Form::new(&a));
        // B_c = z_aux (z_o2 + p2 z_0).
        let mut b = vec![(o2, aux)];
        if p2 {
            b.push((0, aux));
        }
        forms.push(Form::new(&b));
    }
    for (c, clause) in clauses.iter().enumerate() {
        for (t, literal) in clause.iter().enumerate() {
            let b = occurrence(c, t);
            if let Some(head) = first[literal.wire].filter(|&head| head != b) {
                forms.push(Form::new(&[(0, head), (0, b)]));
            }
        }
    }
    (first, forms)
}

/// Tseitin's 3-CNF of a circuit, before preprocessing.
fn tseitin(circuit: &Circuit) -> Vec<Vec<Literal>> {
    let mut clauses = Vec::with_capacity(4 * circuit.gates().len() + 1);
    for (i, gate) in circuit.gates().iter().enumerate() {
        let (a, b, o) = (gate.a.index(), gate.b.index(), circuit.inputs() + i);
        for (alpha, beta) in [(false, false), (false, true), (true, false), (true, true)] {
            clauses.push(vec![
                Literal::new(a, !alpha),
                Literal::new(b, !beta),
                Literal::new(o, gate.table.eval(alpha, beta)),
            ]);
        }
    }
    clauses.push(vec![Literal::new(circuit.output().index(), true)]);
    clauses
}

/// Song's preprocessing of one nonempty clause: `None` for a tautology,
/// else its distinct literals in first-occurrence order, padded to three
/// with copies of the first.
fn preprocess(clause: &[Literal]) -> Option<[Literal; 3]> {
    let tautology = clause
        .iter()
        .any(|l| clause.contains(&Literal::new(l.wire, !l.positive)));
    if tautology {
        return None;
    }
    let mut distinct: Vec<Literal> = Vec::with_capacity(3);
    for &literal in clause {
        if !distinct.contains(&literal) {
            distinct.push(literal);
        }
    }
    let head = *distinct.first()?;
    distinct.resize(3, head);
    <[Literal; 3]>::try_from(distinct).ok()
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;
    use core::fmt::Write;

    use super::*;
    use crate::circuit::{Gate, TruthTable, Wire};

    /// `lits` in the golden format: `0+,1-,0+`.
    fn show(clause: &[Literal]) -> String {
        let mut out = String::new();
        for (t, literal) in clause.iter().enumerate() {
            let sign = if literal.is_positive() { '+' } else { '-' };
            write!(
                out,
                "{}{}{sign}",
                if t == 0 { "" } else { "," },
                literal.wire()
            )
            .unwrap();
        }
        out
    }

    /// A form's monomials as `i.j` strings.
    fn monos(form: &Form) -> Vec<String> {
        form.monomials()
            .iter()
            .map(|(i, j)| alloc::format!("{i}.{j}"))
            .collect()
    }

    fn bits(z: &[bool]) -> String {
        z.iter().map(|&b| if b { '1' } else { '0' }).collect()
    }

    fn circuit(inputs: usize, gates: &[(u8, usize, usize)], out: usize) -> Circuit {
        let gates = gates
            .iter()
            .map(|&(t, a, b)| Gate {
                table: TruthTable::new(t).unwrap(),
                a: Wire::new(a),
                b: Wire::new(b),
            })
            .collect();
        Circuit::new(inputs, gates, Wire::new(out)).unwrap()
    }

    fn id() -> Circuit {
        circuit(1, &[], 0)
    }

    fn not() -> Circuit {
        circuit(1, &[(TruthTable::NOT_A.bits(), 0, 0)], 1)
    }

    fn and() -> Circuit {
        circuit(2, &[(TruthTable::AND.bits(), 0, 1)], 2)
    }

    /// Every circuit with `inputs ∈ {1, 2}`, at most two gates of every
    /// table and wiring, and every output wire.
    fn small_circuits() -> Vec<Circuit> {
        let mut out = Vec::new();
        for inputs in 1..=2 {
            for o in 0..inputs {
                out.push(circuit(inputs, &[], o));
            }
            for t0 in 0..16u8 {
                for a0 in 0..inputs {
                    for b0 in 0..inputs {
                        let one = [(t0, a0, b0)];
                        for o in 0..=inputs {
                            out.push(circuit(inputs, &one, o));
                        }
                        for t1 in 0..16u8 {
                            for a1 in 0..=inputs {
                                for b1 in 0..=inputs {
                                    let two = [(t0, a0, b0), (t1, a1, b1)];
                                    for o in 0..=inputs + 1 {
                                        out.push(circuit(inputs, &two, o));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    fn inputs(n: usize) -> impl Iterator<Item = Vec<bool>> {
        (0u32..1 << n).map(move |bits| (0..n).map(|j| bits >> j & 1 == 1).collect())
    }

    /// Paper App. A.1, Tseitin with one variable per wire, on `id`, `not`
    /// and `and`: the raw clauses and the preprocessed ones.
    #[test]
    fn paper_app_a1_tseitin_known_answers() {
        let raw = |c: &Circuit| -> Vec<String> { tseitin(c).iter().map(|l| show(l)).collect() };
        let pre = |c: &Circuit| -> Vec<String> {
            Encoding::new(c).clauses().iter().map(|l| show(l)).collect()
        };
        assert_eq!(raw(&id()), ["0+"]);
        assert_eq!(pre(&id()), ["0+,0+,0+"]);
        assert_eq!(
            raw(&not()),
            ["0+,0+,1+", "0+,0-,1+", "0-,0+,1-", "0-,0-,1-", "1+"]
        );
        assert_eq!(pre(&not()), ["0+,1+,0+", "0-,1-,0-", "1+,1+,1+"]);
        assert_eq!(
            raw(&and()),
            ["0+,1+,2-", "0+,1-,2-", "0-,1+,2-", "0-,1-,2+", "2+"]
        );
        assert_eq!(
            pre(&and()),
            ["0+,1+,2-", "0+,1-,2-", "0-,1+,2-", "0-,1-,2+", "2+,2+,2+"]
        );
    }

    /// Song §3.3 on every small circuit: three literals per clause, all
    /// from one Tseitin clause, no complementary pair, repeats only as
    /// padding copies of literal 0, the formula is never empty, the last
    /// clause is the output's, and `4 ≤ 4m ≤ 16g + 4` coordinates.
    #[test]
    fn paper_song_section_3_3_preprocessing_invariants() {
        for c in small_circuits() {
            let encoding = Encoding::new(&c);
            let clauses = encoding.clauses();
            assert!(!clauses.is_empty(), "never trivially true");
            let out = Literal::new(c.output().index(), true);
            assert_eq!(clauses.last(), Some(&[out; 3]));
            for clause in clauses {
                for l in clause {
                    assert!(!clause.contains(&Literal::new(l.wire(), !l.is_positive())));
                }
                let [l0, l1, l2] = *clause;
                if l0 == l1 {
                    assert_eq!(l2, l0, "one literal, padded");
                } else {
                    assert!(l2 == l0 || l2 != l1, "padding repeats literal 0");
                }
            }
            // Clauses with one literal are only the output clause.
            let singles = clauses.iter().filter(|cl| cl[0] == cl[1]).count();
            assert_eq!(singles, 1);
            let raw = tseitin(&c);
            for clause in clauses {
                assert!(raw.iter().any(|r| clause.iter().all(|l| r.contains(l))));
            }
            let gates = c.gates().len();
            assert!((4..=16 * gates + 4).contains(&encoding.coordinates()));
        }
    }

    /// Lemma 3.2's forms, the first occurrences and the honest assignments
    /// for `id` and `not` (the shared known answers with the Lean side).
    #[test]
    fn paper_song_lemma_3_2_known_answers() {
        let e = Encoding::new(&id());
        let forms: Vec<Vec<String>> = e.forms().iter().map(monos).collect();
        assert_eq!(
            forms,
            [
                vec!["0.0", "0.1", "0.2", "0.4", "1.2"],
                vec!["0.4", "3.4"],
                vec!["0.1", "0.2"],
                vec!["0.1", "0.3"],
            ]
        );
        assert_eq!(e.coordinates(), 4);
        assert_eq!(bits(&e.assignment(&[true]).unwrap()), "11110");
        assert_eq!(e.first_occurrence(0), Some(1));

        let e = Encoding::new(&not());
        let forms: Vec<Vec<String>> = e.forms().iter().map(monos).collect();
        let expected: [&[&str]; 13] = [
            &["0.0", "0.1", "0.2", "0.4", "1.2"],
            &["0.4", "3.4"],
            &["0.8", "5.6"],
            &["7.8"],
            &["0.0", "0.9", "0.10", "0.12", "9.10"],
            &["0.12", "11.12"],
            &["0.1", "0.3"],
            &["0.1", "0.5"],
            &["0.2", "0.6"],
            &["0.1", "0.7"],
            &["0.2", "0.9"],
            &["0.2", "0.10"],
            &["0.2", "0.11"],
        ];
        assert_eq!(forms, expected);
        assert_eq!(e.coordinates(), 12);
        assert_eq!(
            (e.first_occurrence(0), e.first_occurrence(1)),
            (Some(1), Some(2))
        );
        assert_eq!(e.first_occurrence(2), None);
        assert_eq!(bits(&e.assignment(&[false]).unwrap()), "1010001001110");
        assert_eq!(e.assignment(&[]), None);
        assert_eq!(e.system(11), Err(Error::InvalidStatement));
        assert_eq!(e.system(12).unwrap().forms().len(), 13);
        assert_eq!(e.readback(&[true; 12]), None, "too short");
    }

    /// Lemma 3.2's clause gadget: for each of the 8 sign patterns and all 16
    /// assignments of `(o_0, o_1, o_2, aux)` with `z_0 = 1`, the pair
    /// `A_c, B_c` has a root for some `aux` iff the clause is satisfied.
    #[test]
    fn paper_song_lemma_3_2_clause_gadget_exhaustive() {
        for signs in 0..8u8 {
            // A clause on three distinct wires 0, 1, 2 with these signs, as
            // the first clause of a hand-built encoding.
            let clause = [0, 1, 2].map(|w| Literal::new(w, signs >> w & 1 == 1));
            let encoding = gadget(clause);
            let [a, b] = [&encoding[0], &encoding[1]];
            for values in 0..8u8 {
                let occ = [0, 1, 2].map(|w| values >> w & 1 == 1);
                let satisfied = (0..3).any(|t| clause[t].holds(occ[t]));
                let solvable = [false, true].into_iter().any(|aux| {
                    let z = [true, occ[0], occ[1], occ[2], aux];
                    !a.eval(&z) && !b.eval(&z)
                });
                assert_eq!(
                    solvable, satisfied,
                    "signs {signs:03b}, values {values:03b}"
                );
            }
        }
    }

    /// The two clause forms of a single clause.
    fn gadget(clause: [Literal; 3]) -> Vec<Form> {
        let (_, forms) = forms_of(&[clause], 3);
        forms[..2].to_vec()
    }

    /// Lemma 3.2: every form of every small circuit has at most five
    /// monomials, hence at most `v + 2` for any `v ≥ 4m ≥ 4`, each monomial
    /// `(i, j)` has `i ≤ j ≤ 4m`, none cancels, and the count is
    /// `5·#clauses − #(wires that occur)`.
    #[test]
    fn paper_song_lemma_3_2_at_most_five_monomials() {
        for c in small_circuits() {
            let e = Encoding::new(&c);
            assert!(e.forms().iter().all(|f| f.monomials().len() <= 5));
            assert!(
                e.forms()
                    .iter()
                    .all(|f| f.monomials().len() <= e.coordinates() + 2)
            );
            for f in e.forms() {
                assert!(
                    f.monomials()
                        .iter()
                        .all(|&(i, j)| i <= j && j <= e.coordinates())
                );
            }
            let occurring = (0..c.wires())
                .filter(|&w| e.first_occurrence(w).is_some())
                .count();
            assert_eq!(e.forms().len(), 5 * e.clauses().len() - occurring);
            let expected: usize = e
                .clauses()
                .iter()
                .map(|cl| {
                    let [p0, p1, p2] = cl.map(Literal::is_positive);
                    2 + usize::from(p0)
                        + usize::from(p1)
                        + usize::from(p0 && p1)
                        + 1
                        + usize::from(p2)
                })
                .sum::<usize>()
                + 2 * (e.forms().len() - 2 * e.clauses().len());
            let total: usize = e.forms().iter().map(|f| f.monomials().len()).sum();
            assert_eq!(total, expected, "no monomial cancels");
        }
    }

    /// The roots `x` of a system with `z = (1, x)`, by depth-first search
    /// over the coordinates, pruning a form as soon as all its variables are
    /// assigned. It knows nothing about clauses.
    fn roots(forms: &[Form], vars: usize) -> Vec<Vec<bool>> {
        fn go(forms: &[Form], z: &mut Vec<bool>, vars: usize, out: &mut Vec<Vec<bool>>) {
            let assigned = z.len();
            let violated = forms
                .iter()
                .any(|f| f.monomials().iter().all(|&(_, j)| j < assigned) && f.eval(z));
            if violated {
                return;
            }
            if assigned == vars + 1 {
                out.push(z[1..].to_vec());
                return;
            }
            for bit in [false, true] {
                z.push(bit);
                go(forms, z, vars, out);
                z.pop();
            }
        }
        let mut out = Vec::new();
        go(forms, &mut vec![true], vars, &mut out);
        out
    }

    /// Lemma 3.2 with App. A.1's Tseitin step, on every small circuit
    /// (about 40,000): Tseitin's CNF is satisfiable iff the circuit is, and
    /// preprocessing keeps its value under every wire assignment; the
    /// forms have a root with `z_0 = 1` iff the circuit is satisfiable,
    /// also after padding to more variables. The honest assignment of every
    /// satisfying input is a root, the roots are in bijection with the
    /// satisfying assignments of the wires that occur, and every root reads
    /// back to a satisfying input.
    #[test]
    fn paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits() {
        let mut count = 0;
        for c in small_circuits() {
            count += 1;
            let e = Encoding::new(&c);
            let found = roots(e.forms(), e.coordinates());
            let satisfying: Vec<Vec<bool>> =
                inputs(c.inputs()).filter(|x| c.eval(x).unwrap()).collect();
            // CNF satisfiability over wire assignments, before and after
            // preprocessing.
            let raw = tseitin(&c);
            let mut cnf_models = 0;
            let mut raw_models = 0;
            for bits in 0u32..1 << c.wires() {
                let value = |w: usize| bits >> w & 1 == 1;
                let holds = |cl: &[Literal]| cl.iter().any(|l| l.holds(value(l.wire())));
                let preprocessed = e.clauses().iter().all(|cl| holds(cl));
                assert_eq!(preprocessed, raw.iter().all(|cl| holds(cl)));
                cnf_models += usize::from(preprocessed);
                raw_models += usize::from(raw.iter().all(|cl| holds(cl)));
            }
            assert_eq!(!satisfying.is_empty(), raw_models > 0, "Tseitin");
            assert_eq!(!satisfying.is_empty(), cnf_models > 0);
            assert_eq!(!satisfying.is_empty(), !found.is_empty());
            let occurring = (0..c.wires())
                .filter(|&w| e.first_occurrence(w).is_some())
                .count();
            // Each CNF model restricted to occurring wires is one root.
            assert_eq!(found.len() << (c.wires() - occurring), cnf_models);
            // Padding: no form mentions the extra variables, which are zero
            // in the honest assignment.
            let padded = e.system(e.coordinates() + 3).unwrap();
            for x in &satisfying {
                let z = e.assignment(x).unwrap();
                assert!(e.forms().iter().all(|f| !f.eval(&z)), "honest root");
                let mut root: Vec<bool> = z[1..].to_vec();
                root.resize(e.coordinates() + 3, false);
                assert!(padded.is_root(&root));
                let back = e.readback(&z).unwrap();
                for (w, &value) in x.iter().enumerate() {
                    let expected = value && e.first_occurrence(w).is_some();
                    assert_eq!(back[w], expected, "readback of wire {w}");
                }
            }
            for x in found {
                let z: Vec<bool> = core::iter::once(true).chain(x).collect();
                let input = e.readback(&z).unwrap();
                assert_eq!(c.eval(&input), Ok(true), "roots read back to witnesses");
            }
        }
        assert!(count > 30_000, "{count} circuits");
    }
}
