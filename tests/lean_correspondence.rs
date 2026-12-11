//! Ties the implementation to the Lean 4 formalization in `proofs/`.
//!
//! 1. **Golden matrices.** `proofs/golden/gadget.txt` is printed by
//!    `proofs/MerkleWE/Export.lean` from the definitions that the theorems in
//!    `RustLayout.lean` are about (`rust_entry_iff`, `rust_target_iff`). The
//!    gadget reduction must produce exactly these matrices and targets.
//! 2. **The Lean predicate, transcribed.** `lean_mem` below transcribes
//!    `MerkleWE.Mem` (`Gadget.lean`) through the numbering `rustCol` and
//!    `rustRow` (`RustLayout.lean`). It must agree with the Rust reduction on
//!    every entry, for many random circuits.
//! 3. **The gap reduction (Lemma 3.16).** `proofs/golden/gap.txt`,
//!    `gap_lift.txt` and `gap_frontend.txt` are printed by
//!    `proofs/MerkleWE/Lemma316/Export*.lean` from the Lean definitions of
//!    Lemma 3.16's parameters, Song's budgets, the bounded lift and the front
//!    end (Tseitin, Song's preprocessing and Lemma 3.2). `crate::gap` must
//!    reproduce every value. The matrix itself has no golden file (Lean's
//!    fields are noncomputable); the unit tests in `src/gap/` check it
//!    against an independent field-level evaluation of the seven families.
//! 4. **Theorem inventory.** Every Lean theorem that a Rust test relies on
//!    exists, and the Lean sources, including every file of the Lemma 3.16
//!    section, contain no `sorry`, `admit`, `native_decide` or `axiom`.
//!
//! Regenerate the golden files with
//! `cd proofs && lake env lean MerkleWE/Export.lean > golden/gadget.txt`, and
//! likewise `Lemma316/ExportParams.lean > golden/gap.txt`,
//! `Lemma316/ExportLift.lean > golden/gap_lift.txt` and
//! `Lemma316/ExportFrontEnd.lean > golden/gap_frontend.txt`.

use merkle_witness_encryption::Error;
use merkle_witness_encryption::circuit::{Circuit, CircuitBuilder, Gate, TruthTable, Wire};
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::gap::front_end::{Encoding, Literal};
use merkle_witness_encryption::gap::{GapParams, lift};
use merkle_witness_encryption::gf2::{Matrix, SparseMatrix};
use merkle_witness_encryption::reduction::Reduction;
use merkle_witness_encryption::syndrome::SyndromeInstance;
use merkle_witness_encryption::theorem::{
    Epsilon, GapThresholds, Pow2Multiple, Theorem41, Theorem41Inputs, choose_b, choose_r, degree,
};
use rand_chacha::ChaCha8Rng;
use rand_core::{Rng, SeedableRng};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

const GOLDEN: &str = include_str!("../proofs/golden/gadget.txt");
const GOLDEN_THEOREM_41: &str = include_str!("../proofs/golden/theorem41.txt");
const GOLDEN_GAP: &str = include_str!("../proofs/golden/gap.txt");
const GOLDEN_GAP_LIFT: &str = include_str!("../proofs/golden/gap_lift.txt");
const GOLDEN_GAP_FRONTEND: &str = include_str!("../proofs/golden/gap_frontend.txt");

/// The three circuits of `Export.lean`, by name.
fn golden_circuit(name: &str) -> Circuit {
    match name {
        "not" => {
            let mut b = CircuitBuilder::new(1);
            let x = b.input(0);
            let out = b.not(x);
            b.build(out).unwrap()
        }
        "and" => {
            let mut b = CircuitBuilder::new(2);
            let (x0, x1) = (b.input(0), b.input(1));
            let out = b.and(x0, x1);
            b.build(out).unwrap()
        }
        "xor_nand" => {
            let mut b = CircuitBuilder::new(2);
            let (x0, x1) = (b.input(0), b.input(1));
            let g0 = b.xor(x0, x1);
            let out = b.nand(g0, x0);
            b.build(out).unwrap()
        }
        other => panic!("unknown golden circuit {other}"),
    }
}

/// The rows of `A`, each as its sorted nonzero columns.
fn rows_of(instance: &SyndromeInstance<SparseMatrix>) -> Vec<Vec<usize>> {
    let a = instance.matrix();
    let mut rows = vec![Vec::new(); a.rows()];
    for c in 0..a.cols() {
        for &r in a.column_rows(c) {
            rows[r as usize].push(c);
        }
    }
    rows
}

#[test]
fn reduction_matches_lean_golden_matrices() {
    let mut circuits = 0;
    let mut lines = GOLDEN.lines().peekable();
    while let Some(line) = lines.next() {
        let name = line
            .strip_prefix("circuit ")
            .expect("block starts with `circuit`");
        let circuit = golden_circuit(name);
        let instance = CircuitSat.reduce(&circuit).unwrap();
        let dims: Vec<usize> = lines
            .next()
            .unwrap()
            .strip_prefix("dims ")
            .unwrap()
            .split(' ')
            .map(|x| x.parse().unwrap())
            .collect();
        assert_eq!(
            dims,
            [instance.rows(), instance.columns()],
            "{name}: dimensions"
        );

        let target: String = instance
            .target()
            .iter()
            .map(|b| if b { '1' } else { '0' })
            .collect();
        assert_eq!(
            lines.next().unwrap(),
            format!("target {target}"),
            "{name}: target"
        );

        let rows = rows_of(&instance);
        for (r, columns) in rows.iter().enumerate() {
            let expected: Vec<usize> = lines
                .next()
                .unwrap()
                .split(' ')
                .skip(1)
                .map(|x| x.parse().unwrap())
                .collect();
            assert_eq!(expected[0], r, "{name}: row order");
            assert_eq!(&expected[1..], columns.as_slice(), "{name}: row {r}");
        }
        circuits += 1;
    }
    assert_eq!(circuits, 3);
}

/// `MerkleWE.Mem (rowOfIdx r) (colOfIdx c)`, transcribed from `Gadget.lean`
/// with the numbering of `RustLayout.lean`.
/// `c · 2^e` in decimal, by repeated doubling in base 10⁹.
fn decimal(x: Pow2Multiple) -> String {
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u64> = Vec::new();
    let mut c = x.coeff();
    while c > 0 {
        limbs.push(u64::try_from(c % u128::from(BASE)).unwrap());
        c /= u128::from(BASE);
    }
    for _ in 0..x.exp() {
        let mut carry = 0;
        for limb in &mut limbs {
            let doubled = *limb * 2 + carry;
            *limb = doubled % BASE;
            carry = doubled / BASE;
        }
        if carry > 0 {
            limbs.push(carry);
        }
    }
    let mut out = limbs.last().unwrap().to_string();
    for limb in limbs.iter().rev().skip(1) {
        write!(out, "{limb:09}").unwrap();
    }
    out
}

fn pow2(exp: u64) -> Pow2Multiple {
    Pow2Multiple::new(1, exp)
}

/// `golden/theorem41.txt` is printed by `ExportTheorem41.lean` from the Lean
/// definitions of `Theorem41.lean`. The Rust module must reproduce every
/// value, including those with hundreds of digits.
#[test]
fn theorem_41_parameters_match_lean_golden() {
    let mut rows = 0;
    for line in GOLDEN_THEOREM_41.lines() {
        let mut words = line.split(' ');
        let kind = words.next().unwrap();
        let fields: HashMap<&str, &str> = words.map(|w| w.split_once('=').unwrap()).collect();
        let num = |key: &str| fields[key].parse::<u64>().unwrap();
        let small = |key: &str| u32::try_from(num(key)).unwrap();
        match kind {
            "theorem41" => {
                let inputs = Theorem41Inputs {
                    v: num("v"),
                    n: num("n"),
                    r: small("r"),
                    b: small("B"),
                    a: small("a"),
                    tag_bits: small("lam"),
                    word_bits: small("w"),
                };
                let t = Theorem41::new(inputs).unwrap();
                let s = t.thresholds();
                let check = |key: &str, value: Pow2Multiple| {
                    assert_eq!(decimal(value), fields[key], "{key} for {inputs:?}");
                };
                check("d", pow2(s.log2_d()));
                check("q", pow2(s.log2_q()));
                check("M", s.columns());
                check("k", s.completeness_bound());
                check("K", s.soundness_bound());
                check("T", t.running_time());
                check("D", pow2(t.log2_keys()));
                check("budget", t.query_budget());
                assert_eq!(t.hashes(), num("h"));
                assert_eq!(t.key_test_cost(), num("tau"));
                let (eta_num, eta_den) = t.eta();
                assert_eq!(fields["eta"], format!("{eta_num}/{eta_den}"));
                for (key, (n, d)) in [
                    ("cert_1_2", (1, 2)),
                    ("cert_1_4", (1, 4)),
                    ("cert_9_10", (9, 10)),
                ] {
                    let expected = fields[key] == "1";
                    assert_eq!(
                        t.covers(Epsilon::new(n, d).unwrap()),
                        expected,
                        "{key} for {inputs:?}"
                    );
                }
            }
            "choose" => {
                let (eps_num, eps_den) = fields["eps"].split_once('/').unwrap();
                let eps = Epsilon::new(eps_num.parse().unwrap(), eps_den.parse().unwrap()).unwrap();
                let exponent = small("a");
                let rounds = choose_r(eps, exponent);
                assert_eq!(u64::from(rounds), num("r"));
                let chosen =
                    choose_b(eps, exponent, rounds).map_or("none".to_string(), |b| b.to_string());
                assert_eq!(chosen, fields["B"]);
            }
            "mindegree" => {
                let half = Epsilon::new(1, 2).unwrap();
                let best = (1..=30)
                    .filter_map(|r| choose_b(half, 1, r).map(|b| degree(r, b, 1)))
                    .min();
                assert_eq!(best, Some(num("degree")));
            }
            other => panic!("unknown golden row {other}"),
        }
        rows += 1;
    }
    assert!(rows >= 20, "golden file too short");
}

/// `key=value` fields of a golden line, after its leading words.
fn fields<'a>(words: impl Iterator<Item = &'a str>) -> HashMap<&'a str, &'a str> {
    words.map(|w| w.split_once('=').unwrap()).collect()
}

/// `golden/gap.txt` is printed by `Lemma316/ExportParams.lean` from the
/// Lean definitions of Lemma 3.16's parameters (`Lemma316/Params.lean`) and
/// of Song's budgets (`Lemma316/Basic.lean`).
///
/// * Every `gap` line `(v, r, B)` is checked through `GapThresholds`
///   (`d`, `q`, `M`, `k`, `K`, `c`), and through `GapParams::lemma_3_16`
///   whenever `M` fits a `usize`, which is the only reason it may refuse.
///   Lean's numbers also satisfy, line by line, the inequalities
///   `Params.lean` proves for valid inputs: `K < R₀`, `12 W_deg < q`,
///   `κ ≥ v + 1`, `c ≥ 1` and `c log₂ q ≥ v`.
/// * Every `system` line `(n, q, c, d, r)` that satisfies Song's hypotheses
///   is checked through `GapParams::new`; exactly three do. All eight are
///   checked through `GapParams::relaxed` by the unit test
///   `gap::tests::paper_song_definition_3_5_matches_lean_golden`.
#[test]
// Short names mirror the papers' notation.
#[allow(clippy::many_single_char_names)]
fn gap_parameters_match_lean_golden() {
    let mut built = Vec::new();
    let mut valid = Vec::new();
    let mut gap_lines = 0;
    for line in GOLDEN_GAP.lines() {
        let mut words = line.split(' ');
        let kind = words.next().unwrap();
        let f = fields(words);
        let num = |key: &str| f[key].parse::<u128>().unwrap();
        let wide = |x: usize| u128::try_from(x).unwrap();
        match kind {
            "gap" => {
                gap_lines += 1;
                let v = u64::try_from(num("v")).unwrap();
                let (r, b) = (
                    u32::try_from(num("r")).unwrap(),
                    u32::try_from(num("B")).unwrap(),
                );
                let t = GapThresholds::new(v, r, b).unwrap();
                assert_eq!(decimal(pow2(t.log2_d())), f["d"], "d in `{line}`");
                assert_eq!(decimal(pow2(t.log2_q())), f["q"], "q in `{line}`");
                assert_eq!(decimal(t.columns()), f["M"], "M in `{line}`");
                assert_eq!(decimal(t.completeness_bound()), f["k"], "k in `{line}`");
                assert_eq!(decimal(t.soundness_bound()), f["K"], "K in `{line}`");
                assert_eq!(u128::from(t.ext_degree()), num("c"), "c in `{line}`");
                assert!(num("K") < num("R0"));
                assert!(12 * num("Wdeg") < num("q"));
                assert!(num("kappa") > num("v"));
                assert!(num("c") >= 1);
                assert!(num("c") * u128::from(t.log2_q()) >= num("v"));
                match GapParams::lemma_3_16(v, r, b) {
                    Ok(p) => {
                        let rust = [
                            ("q", p.field_order()),
                            ("d", p.radix()),
                            ("kappa", p.kappa()),
                            ("Wsyn", p.w_syn()),
                            ("Wiso", p.w_iso()),
                            ("Wind", p.w_ind()),
                            ("Wdeg", p.w_deg()),
                            ("Pmax", p.digits() - 1),
                            ("M", p.columns()),
                            ("k", p.completeness_bound()),
                            ("R0", p.soundness_bound()),
                        ];
                        for (key, value) in rust {
                            assert_eq!(wide(value), num(key), "{key} in `{line}`");
                        }
                        assert_eq!(u128::from(p.ext_degree()), num("c"));
                        built.push((v, r, b));
                    }
                    Err(e) => {
                        assert_eq!(e, Error::InvalidParameters);
                        assert!(num("M") > wide(usize::MAX), "refused `{line}`");
                    }
                }
            }
            "system" => {
                let size = |key: &str| usize::try_from(num(key)).unwrap();
                let log2 = |x: usize| {
                    assert!(x.is_power_of_two());
                    x.trailing_zeros()
                };
                let (n, q, d, r) = (size("n"), size("q"), size("d"), size("r"));
                let c = u32::try_from(num("c")).unwrap();
                if let Ok(p) = GapParams::new(n, log2(q), c, log2(d), r) {
                    let rust = [
                        ("kappa", p.kappa()),
                        ("Wsyn", p.w_syn()),
                        ("Wiso", p.w_iso()),
                        ("Wind", p.w_ind()),
                        ("Wdeg", p.w_deg()),
                        ("Pmax", p.digits() - 1),
                        ("M", p.columns()),
                        ("R1", p.completeness_bound()),
                        ("R0", p.soundness_bound()),
                    ];
                    for (key, value) in rust {
                        assert_eq!(wide(value), num(key), "{key} in `{line}`");
                    }
                    valid.push((n, q, c, d, r));
                }
            }
            other => panic!("unknown golden row {other}"),
        }
    }
    assert_eq!(gap_lines, 7);
    assert_eq!(built, [(4, 1, 3), (4, 2, 3), (5, 1, 3), (8, 1, 4)]);
    // Song-valid: the two toys and the smallest instance with c = 2.
    assert_eq!(
        valid,
        [(4, 16, 1, 8, 1), (4, 16, 1, 32, 1), (4, 256, 2, 8, 1)]
    );
}

/// `golden/gap_lift.txt` is printed by `Lemma316/ExportLift.lean` from the
/// Lean bounded lift (`Lemma316/Basic.lean`, Song's Definition 3.1):
/// `gap::lift` reproduces every line, which cover every `a ≤ J(d^r − 1)`
/// for five `(J, d, r)`, and four points (Song's Figure 2 among them) for
/// `(3, 8, 3)`. Just past the range, the lift is undefined.
#[test]
// Short names mirror the papers' notation.
#[allow(clippy::many_single_char_names)]
fn gap_lift_matches_lean_golden() {
    let mut counts: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    for line in GOLDEN_GAP_LIFT.lines() {
        let mut words = line.split(' ');
        assert_eq!(words.next(), Some("lift"));
        let f = fields(words);
        let num = |key: &str| f[key].parse::<usize>().unwrap();
        let p: Vec<usize> = f["p"].split(',').map(|x| x.parse().unwrap()).collect();
        let (j, d, r) = (num("J"), num("d"), num("r"));
        assert_eq!(lift(d, r, j, num("a")), Some(p), "`{line}`");
        *counts.entry((j, d, r)).or_default() += 1;
    }
    assert_eq!(counts.values().sum::<usize>(), 273);
    assert_eq!(counts.len(), 6);
    for ((j, d, r), count) in counts {
        let top = j * (d.pow(u32::try_from(r).unwrap()) - 1);
        assert_eq!(lift(d, r, j, top + 1), None);
        let expected = if (j, d, r) == (3, 8, 3) { 4 } else { top + 1 };
        assert_eq!(count, expected, "(J, d, r) = ({j}, {d}, {r})");
    }
}

/// A clause in the golden format, `0+,1-,0+`.
fn show_clause(clause: &[Literal]) -> String {
    clause
        .iter()
        .map(|l| format!("{}{}", l.wire(), if l.is_positive() { '+' } else { '-' }))
        .collect::<Vec<_>>()
        .join(",")
}

fn show_bits(bits: &[bool]) -> String {
    bits.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

/// `golden/gap_frontend.txt` is printed by `Lemma316/ExportFrontEnd.lean`
/// from the Lean front end (`Lemma316/FrontEnd/`: `tseitin`, `gapCNF`,
/// `rawForms`, `rawEncode`, `rawDecode`). Each circuit is built from its
/// `circuit` line, and `gap::front_end::Encoding` must reproduce its
/// preprocessed clauses, its number of coordinates, every form's sorted
/// monomials in order, and, for every input in increasing order, whether it
/// satisfies the circuit, the honest assignment `z_1, …, z_{4m}` and its
/// readback.
#[test]
fn gap_front_end_matches_lean_golden() {
    let mut names = Vec::new();
    let mut lines = GOLDEN_GAP_FRONTEND.lines();
    while let Some(header) = lines.next() {
        let mut words = header.split(' ');
        assert_eq!(words.next(), Some("circuit"));
        let name = words.next().unwrap();
        let f = fields(words);
        let inputs: usize = f["inputs"].parse().unwrap();
        let gates: Vec<Gate> = f["gates"]
            .split(';')
            .filter(|g| !g.is_empty())
            .map(|g| {
                let parts: Vec<usize> = g.split(':').map(|x| x.parse().unwrap()).collect();
                Gate {
                    table: TruthTable::new(u8::try_from(parts[0]).unwrap()).unwrap(),
                    a: Wire::new(parts[1]),
                    b: Wire::new(parts[2]),
                }
            })
            .collect();
        let out = Wire::new(f["out"].parse().unwrap());
        let circuit = Circuit::new(inputs, gates, out).unwrap();
        let encoding = Encoding::new(&circuit);
        let (mut clauses, mut forms, mut assigns) = (0, 0, 0usize);
        for line in lines.by_ref() {
            if line == "end" {
                break;
            }
            let (kind, rest) = line.split_once(' ').unwrap();
            let f = fields(rest.split(' ').filter(|w| w.contains('=')));
            match kind {
                "clause" => {
                    assert_eq!(f["c"].parse::<usize>().unwrap(), clauses);
                    let clause = &encoding.clauses()[clauses];
                    assert_eq!(show_clause(clause), f["lits"], "{name}: `{line}`");
                    clauses += 1;
                }
                "vars" => assert_eq!(rest.parse::<usize>().unwrap(), encoding.coordinates()),
                "form" => {
                    assert_eq!(f["mu"].parse::<usize>().unwrap(), forms);
                    let monos: Vec<String> = encoding.forms()[forms]
                        .monomials()
                        .iter()
                        .map(|(i, j)| format!("{i}.{j}"))
                        .collect();
                    assert_eq!(monos.join(","), f["monos"], "{name}: `{line}`");
                    forms += 1;
                }
                "assign" => {
                    // Increasing order, input 0 as the most significant bit.
                    assert_eq!(f["x"], format!("{assigns:0inputs$b}"));
                    let input: Vec<bool> = f["x"].chars().map(|ch| ch == '1').collect();
                    let sat = circuit.eval(&input).unwrap();
                    assert_eq!(f["sat"], if sat { "1" } else { "0" }, "{name}: `{line}`");
                    if sat {
                        let z = encoding.assignment(&input).unwrap();
                        assert_eq!(f["z"], show_bits(&z[1..]), "{name}: `{line}`");
                        let back = encoding.readback(&z).unwrap();
                        assert_eq!(f["back"], show_bits(&back), "{name}: `{line}`");
                    } else {
                        assert_eq!((f["z"], f["back"]), ("-", "-"));
                    }
                    assigns += 1;
                }
                other => panic!("unknown golden row {other}"),
            }
        }
        assert_eq!(clauses, encoding.clauses().len(), "{name}");
        assert_eq!(forms, encoding.forms().len(), "{name}");
        assert_eq!(assigns, 1 << inputs, "{name}");
        names.push(name);
    }
    assert_eq!(
        names,
        ["id", "id2", "not", "and", "xor_nand", "contra", "and_same"]
    );
}

/// `MerkleWE.Col`, decoded by `colOfIdx`.
enum Col {
    Wire(usize, bool),
    Gate(usize, bool, bool),
}

/// `MerkleWE.Row`, decoded by `rowOfIdx`.
enum Row {
    WireGroup(usize),
    GateGroup(usize),
    Cons(usize, usize, bool),
    Pin,
}

// Short names mirror the notation of the Lean definitions.
#[allow(clippy::many_single_char_names)]
fn lean_mem(circuit: &Circuit, r: usize, c: usize) -> bool {
    let (n, g) = (circuit.inputs(), circuit.gates().len());
    let w_count = n + g;
    // colOfIdx
    let col = if c < 2 * w_count {
        Col::Wire(c / 2, c % 2 == 1)
    } else {
        let k = c - 2 * w_count;
        Col::Gate(k / 4, (k % 4) / 2 == 1, k % 2 == 1)
    };
    // rowOfIdx
    let row = if r < w_count {
        Row::WireGroup(r)
    } else if r < w_count + g {
        Row::GateGroup(r - w_count)
    } else if r < w_count + 7 * g {
        let k = r - w_count - g;
        Row::Cons(k / 6, (k % 6) / 2, k % 2 == 1)
    } else {
        Row::Pin
    };
    let gates = circuit.gates();
    // Pos.wire and Pos.val.
    let pos_wire = |i: usize, p: usize| [gates[i].a.index(), gates[i].b.index(), n + i][p];
    let pos_val = |i: usize, p: usize, a: bool, b: bool| [a, b, gates[i].table.eval(a, b)][p];
    match (row, col) {
        (Row::WireGroup(w), Col::Wire(w2, _)) => w2 == w,
        (Row::GateGroup(i), Col::Gate(i2, _, _)) => i2 == i,
        (Row::Cons(i, p, v), Col::Wire(w, v2)) => w == pos_wire(i, p) && v2 == v,
        (Row::Cons(i, p, v), Col::Gate(i2, a, b)) => i2 == i && pos_val(i, p, a, b) == v,
        (Row::Pin, Col::Wire(w, v)) => w == circuit.output().index() && v,
        _ => false,
    }
}

/// `rustTarget_eq`: the target is 1 exactly on the group rows and the pin.
fn lean_target(circuit: &Circuit, r: usize) -> bool {
    let (w, g) = (circuit.wires(), circuit.gates().len());
    r < w + g || r == w + 7 * g
}

#[test]
fn reduction_matches_transcribed_lean_predicate() {
    let mut rng = ChaCha8Rng::seed_from_u64(0x1ea4);
    for _ in 0..200 {
        let n = 1 + rng.next_u32() as usize % 4;
        let g = rng.next_u32() as usize % 8;
        let gates: Vec<Gate> = (0..g)
            .map(|i| Gate {
                table: TruthTable::new((rng.next_u32() % 16) as u8).unwrap(),
                a: Wire::new(rng.next_u32() as usize % (n + i)),
                b: Wire::new(rng.next_u32() as usize % (n + i)),
            })
            .collect();
        let out = Wire::new(rng.next_u32() as usize % (n + g));
        let circuit = Circuit::new(n, gates, out).unwrap();
        let instance = CircuitSat.reduce(&circuit).unwrap();
        let a = instance.matrix();
        for r in 0..instance.rows() {
            assert_eq!(instance.target().get(r), lean_target(&circuit, r));
            for c in 0..instance.columns() {
                assert_eq!(a.get(r, c), lean_mem(&circuit, r, c), "entry ({r}, {c})");
            }
        }
    }
}

const LEAN_SOURCES: &[(&str, &str)] = &[
    (
        "Theorem41",
        include_str!("../proofs/MerkleWE/Theorem41.lean"),
    ),
    ("ClaimB3", include_str!("../proofs/MerkleWE/ClaimB3.lean")),
    (
        "MainTheorem",
        include_str!("../proofs/MerkleWE/MainTheorem.lean"),
    ),
    ("ClaimB2", include_str!("../proofs/MerkleWE/ClaimB2.lean")),
    (
        "RepeatedGuesses",
        include_str!("../proofs/MerkleWE/RepeatedGuesses.lean"),
    ),
    (
        "Lemma311ROM",
        include_str!("../proofs/MerkleWE/Lemma311ROM.lean"),
    ),
    ("Bounds", include_str!("../proofs/MerkleWE/Bounds.lean")),
    ("Circuit", include_str!("../proofs/MerkleWE/Circuit.lean")),
    (
        "Construction",
        include_str!("../proofs/MerkleWE/Construction.lean"),
    ),
    ("Examples", include_str!("../proofs/MerkleWE/Examples.lean")),
    ("Gadget", include_str!("../proofs/MerkleWE/Gadget.lean")),
    ("Guessing", include_str!("../proofs/MerkleWE/Guessing.lean")),
    (
        "Partition",
        include_str!("../proofs/MerkleWE/Partition.lean"),
    ),
    ("Puzzle", include_str!("../proofs/MerkleWE/Puzzle.lean")),
    (
        "RustLayout",
        include_str!("../proofs/MerkleWE/RustLayout.lean"),
    ),
    ("Scheme", include_str!("../proofs/MerkleWE/Scheme.lean")),
    ("Sharing", include_str!("../proofs/MerkleWE/Sharing.lean")),
    ("Lemma316", include_str!("../proofs/MerkleWE/Lemma316.lean")),
    (
        "Lemma316/Atomization",
        include_str!("../proofs/MerkleWE/Lemma316/Atomization.lean"),
    ),
    (
        "Lemma316/Basic",
        include_str!("../proofs/MerkleWE/Lemma316/Basic.lean"),
    ),
    (
        "Lemma316/Bridge",
        include_str!("../proofs/MerkleWE/Lemma316/Bridge.lean"),
    ),
    (
        "Lemma316/Change",
        include_str!("../proofs/MerkleWE/Lemma316/Change.lean"),
    ),
    (
        "Lemma316/Charging",
        include_str!("../proofs/MerkleWE/Lemma316/Charging.lean"),
    ),
    (
        "Lemma316/Completeness",
        include_str!("../proofs/MerkleWE/Lemma316/Completeness.lean"),
    ),
    (
        "Lemma316/Decoding",
        include_str!("../proofs/MerkleWE/Lemma316/Decoding.lean"),
    ),
    (
        "Lemma316/ExportFrontEnd",
        include_str!("../proofs/MerkleWE/Lemma316/ExportFrontEnd.lean"),
    ),
    (
        "Lemma316/ExportLift",
        include_str!("../proofs/MerkleWE/Lemma316/ExportLift.lean"),
    ),
    (
        "Lemma316/ExportParams",
        include_str!("../proofs/MerkleWE/Lemma316/ExportParams.lean"),
    ),
    (
        "Lemma316/Fields",
        include_str!("../proofs/MerkleWE/Lemma316/Fields.lean"),
    ),
    (
        "Lemma316/Isolation",
        include_str!("../proofs/MerkleWE/Lemma316/Isolation.lean"),
    ),
    (
        "Lemma316/Lift",
        include_str!("../proofs/MerkleWE/Lemma316/Lift.lean"),
    ),
    (
        "Lemma316/LowRank",
        include_str!("../proofs/MerkleWE/Lemma316/LowRank.lean"),
    ),
    (
        "Lemma316/Minors",
        include_str!("../proofs/MerkleWE/Lemma316/Minors.lean"),
    ),
    (
        "Lemma316/Params",
        include_str!("../proofs/MerkleWE/Lemma316/Params.lean"),
    ),
    (
        "Lemma316/Security",
        include_str!("../proofs/MerkleWE/Lemma316/Security.lean"),
    ),
    (
        "Lemma316/Soundness",
        include_str!("../proofs/MerkleWE/Lemma316/Soundness.lean"),
    ),
    (
        "Lemma316/System",
        include_str!("../proofs/MerkleWE/Lemma316/System.lean"),
    ),
    (
        "Lemma316/FrontEnd/CNF",
        include_str!("../proofs/MerkleWE/Lemma316/FrontEnd/CNF.lean"),
    ),
    (
        "Lemma316/FrontEnd/Encoding",
        include_str!("../proofs/MerkleWE/Lemma316/FrontEnd/Encoding.lean"),
    ),
    (
        "Lemma316/FrontEnd/Examples",
        include_str!("../proofs/MerkleWE/Lemma316/FrontEnd/Examples.lean"),
    ),
    (
        "Lemma316/FrontEnd/Forms",
        include_str!("../proofs/MerkleWE/Lemma316/FrontEnd/Forms.lean"),
    ),
];

/// Which Lean theorems back which Rust tests.
const CORRESPONDENCE: &[(&str, &str, &str)] = &[
    (
        "sharing::tests::solutions_reconstruct_the_bit",
        "Sharing",
        "share_sum_of_solution",
    ),
    (
        "sharing::tests::unqualified_sets_hide_the_bit",
        "Sharing",
        "card_shares_eq",
    ),
    (
        "sharing::tests::unqualified_sets_hide_the_bit",
        "Sharing",
        "share_distribution_indep",
    ),
    (
        "sharing::tests::sampler_is_two_to_one_onto_the_hyperplane",
        "Sharing",
        "sampler_fiber_card",
    ),
    (
        "sharing::tests::sampled_secrets_lie_on_the_hyperplane",
        "Sharing",
        "sampler_correct",
    ),
    (
        "puzzle::tests::paper_lemma_3_10_query_counts",
        "Puzzle",
        "solveQueries_le",
    ),
    (
        "puzzle::tests::paper_lemma_3_10_error_rate",
        "Puzzle",
        "collision_card",
    ),
    (
        "puzzle::tests::paper_lemma_3_10_error_rate",
        "Puzzle",
        "solve_error_prob",
    ),
    (
        "puzzle::tests::solve_finds_the_planted_key",
        "Puzzle",
        "findKey_planted",
    ),
    (
        "params::tests::bounds (Params::max_queries)",
        "Bounds",
        "lemma_3_11_final",
    ),
    (
        "lemma_3_11::paper_claim_b3_*",
        "Guessing",
        "guessing_tail_adaptive",
    ),
    (
        "lemma_3_11::paper_claim_b3_*",
        "Guessing",
        "guessing_tail_nonadaptive",
    ),
    (
        "lemma_3_11::paper_claim_b3_*",
        "Bounds",
        "choose_div_pow_lt_half_pow",
    ),
    (
        "gadget::tests::gadget_is_complete_sound_and_decodable_on_all_small_circuits",
        "Gadget",
        "support_isSolution",
    ),
    (
        "gadget::tests::gadget_is_complete_sound_and_decodable_on_all_small_circuits",
        "Gadget",
        "support_card",
    ),
    (
        "gadget::tests::gadget_is_complete_sound_and_decodable_on_all_small_circuits",
        "Gadget",
        "solution_card_ge",
    ),
    (
        "gadget::tests::gadget_is_complete_sound_and_decodable_on_all_small_circuits",
        "Gadget",
        "solution_card_parity",
    ),
    (
        "gadget::tests::gadget_is_complete_sound_and_decodable_on_all_small_circuits",
        "Gadget",
        "decode_sound",
    ),
    (
        "gadget::tests::unsatisfiable_circuit_has_only_heavy_solutions",
        "Gadget",
        "unsat_solution_card",
    ),
    (
        "we::tests::paper_section_4_3_correctness_*",
        "Construction",
        "dec_correct",
    ),
    (
        "we::tests::paper_section_4_3_correctness_circuit",
        "RustLayout",
        "rust_scheme_correct",
    ),
    (
        "extractor::unsatisfiable_statements_hide_the_bit_below_k_puzzles",
        "Construction",
        "not_mem_span_of_card_lt",
    ),
    (
        "extractor::unsatisfiable_statements_hide_the_bit_below_k_puzzles",
        "RustLayout",
        "rust_scheme_privacy",
    ),
    (
        "extractor::unsatisfiable_statements_hide_the_bit_below_k_puzzles",
        "RustLayout",
        "rust_scheme_sound",
    ),
    (
        "extractor::witness_holder_yields_a_witness",
        "Construction",
        "mem_span_iff_subset_sum",
    ),
    (
        "extractor::witness_holder_yields_a_witness",
        "RustLayout",
        "rust_scheme_extract",
    ),
    (
        "lean_correspondence::reduction_matches_*",
        "RustLayout",
        "rust_entry_iff",
    ),
    (
        "lean_correspondence::reduction_matches_*",
        "RustLayout",
        "rust_target_iff",
    ),
    ("lemma_3_11::paper_claim_b3_*", "ClaimB3", "claim_b3"),
    ("lemma_3_11::paper_claim_b3_*", "ClaimB3", "adv_le_rev"),
    ("lemma_3_11::paper_claim_b3_*", "ClaimB3", "tail_le"),
    (
        "extractor::unsatisfiable_statements_hide_the_bit_below_k_puzzles",
        "ClaimB3",
        "scheme_security",
    ),
    (
        "theorem::tests::paper_lemma_3_16_thresholds",
        "Theorem41",
        "qExp_eq",
    ),
    (
        "theorem::tests::paper_lemma_3_16_thresholds",
        "Theorem41",
        "K_eq",
    ),
    (
        "theorem::tests::paper_section_4_1_parameters",
        "Theorem41",
        "DExp_eq",
    ),
    (
        "theorem_4_1::paper_section_4_2_rounding_of_d",
        "Theorem41",
        "T_le_kτD",
    ),
    (
        "theorem_4_1::paper_section_4_2_rounding_of_d",
        "Theorem41",
        "kτD_lt_two_T",
    ),
    (
        "theorem_4_1::paper_lemma_3_16_soundness_below_columns",
        "Theorem41",
        "K_le_M",
    ),
    (
        "theorem_4_1::paper_section_4_4_certificate_is_sound",
        "Theorem41",
        "rpow_le_of_certificate",
    ),
    (
        "theorem_4_1::paper_section_4_4_certificate_is_sound",
        "Theorem41",
        "query_bound_of_certificate",
    ),
    (
        "theorem::tests::paper_section_4_4_choice",
        "Theorem41",
        "chooseR_spec",
    ),
    (
        "theorem::tests::paper_section_4_4_choice",
        "Theorem41",
        "chooseR_least",
    ),
    (
        "theorem::tests::paper_section_4_4_choice",
        "Theorem41",
        "chooseB_spec",
    ),
    (
        "theorem::tests::paper_section_4_4_choice",
        "Theorem41",
        "chooseB_least",
    ),
    (
        "theorem::tests::paper_intro_degree_72",
        "Theorem41",
        "min_degree_half",
    ),
    (
        "theorem::tests::paper_intro_degree_72",
        "Theorem41",
        "min_degree_half_tight",
    ),
    (
        "lean_correspondence::theorem_41_parameters_match_lean_golden",
        "MainTheorem",
        "theorem_4_1_security",
    ),
    (
        "extractor::solved_set_predicate::*",
        "ClaimB2",
        "solved_guesser",
    ),
    (
        "extractor::witness_holder_yields_a_witness",
        "ClaimB2",
        "simView_history",
    ),
    (
        "extractor::witness_holder_yields_a_witness",
        "ClaimB2",
        "claim_b2",
    ),
    (
        "extractor::extraction_rate_tracks_the_advantage",
        "Lemma311ROM",
        "lemma_3_11_rom",
    ),
    (
        "extractor::unsatisfiable_statements_hide_the_bit_below_k_puzzles",
        "Lemma311ROM",
        "scheme_security_rom",
    ),
    (
        "lemma_3_11::paper_claim_b3_*",
        "RepeatedGuesses",
        "claim_b3_rep",
    ),
    (
        "lemma_3_11::paper_claim_b3_bound_is_tight",
        "RepeatedGuesses",
        "card_tail_rep",
    ),
    (
        "lean_correspondence::theorem_41_parameters_match_lean_golden",
        "MainTheorem",
        "theorem_4_1_security_rom",
    ),
    (
        "gap::index::tests::paper_song_definition_3_1_figure_2",
        "Lemma316/Basic",
        "lift_figure2_d4",
    ),
    (
        "gap::index::tests::paper_song_definition_3_1_figure_2",
        "Lemma316/Basic",
        "lift_figure2_d8",
    ),
    (
        "gap::index::tests::paper_song_definition_3_1_bounded_lift",
        "Lemma316/Lift",
        "lift_spec",
    ),
    (
        "gap::index::tests::paper_song_definition_3_1_bounded_lift",
        "Lemma316/Lift",
        "ind_add",
    ),
    (
        "gap::index::tests::paper_song_definitions_3_6_3_9_admissible_set",
        "Lemma316/Lift",
        "ind_le_Wind",
    ),
    (
        "gap::index::tests::paper_song_definitions_3_6_3_9_admissible_set",
        "Lemma316/Lift",
        "rep_mem_Padm",
    ),
    (
        "gap::index::tests::paper_song_definitions_3_6_3_9_admissible_set",
        "Lemma316/Lift",
        "ind_rep",
    ),
    (
        "gap::index::tests::paper_song_definitions_3_6_3_9_admissible_set",
        "Lemma316/Lift",
        "liftW_add_mem",
    ),
    (
        "lean_correspondence::gap_lift_matches_lean_golden",
        "Lemma316/Lift",
        "lift_spec",
    ),
    (
        "lean_correspondence::gap_lift_matches_lean_golden",
        "Lemma316/Basic",
        "lift_figure2_d4",
    ),
    (
        "lean_correspondence::gap_lift_matches_lean_golden",
        "Lemma316/Basic",
        "lift_figure2_d8",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_M_eq",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_R1_eq_k",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_K_lt_R0",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_K_le_R0",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_twelve_Wdeg_lt_q",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_kappa_ge",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gap_c_mul_qExp_ge",
    ),
    (
        "gap::paper_lemma_3_16_parameters_match_gap_thresholds",
        "Lemma316/Params",
        "gapC_pos",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_M_eq",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_cells_eq_M",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_R1_eq_k",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_K_lt_R0",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_twelve_Wdeg_lt_q",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_kappa_ge",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gap_c_mul_qExp_ge",
    ),
    (
        "lean_correspondence::gap_parameters_match_lean_golden",
        "Lemma316/Params",
        "gapC_pos",
    ),
    (
        "gap::front_end::tests::paper_song_section_3_3_preprocessing_invariants",
        "Lemma316/FrontEnd/CNF",
        "gapCNF_no_compl",
    ),
    (
        "gap::front_end::tests::paper_song_section_3_3_preprocessing_invariants",
        "Lemma316/FrontEnd/CNF",
        "gapCNF_ne_nil",
    ),
    (
        "gap::front_end::tests::paper_song_section_3_3_preprocessing_invariants",
        "Lemma316/FrontEnd/CNF",
        "gapCNF_shape",
    ),
    (
        "gap::front_end::tests::paper_song_section_3_3_preprocessing_invariants",
        "Lemma316/FrontEnd/Encoding",
        "gapVars_le",
    ),
    (
        "gap::front_end::tests::paper_song_section_3_3_preprocessing_invariants",
        "Lemma316/FrontEnd/Encoding",
        "four_le_gapVars",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_clause_gadget_exhaustive",
        "Lemma316/FrontEnd/Encoding",
        "lemma_3_2",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_at_most_five_monomials",
        "Lemma316/FrontEnd/Encoding",
        "rawForms_card_le",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_at_most_five_monomials",
        "Lemma316/FrontEnd/Encoding",
        "rawForms_bound",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_at_most_five_monomials",
        "Lemma316/FrontEnd/Forms",
        "gapForms_card_le",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/CNF",
        "tseitin_sat_iff",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/CNF",
        "gapCNF_eval_iff",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/Encoding",
        "lemma_3_2",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/Encoding",
        "rawForms_sat_iff",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/Encoding",
        "rawEncode_spec",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/Encoding",
        "rawDecode_spec",
    ),
    (
        "gap::front_end::tests::paper_song_lemma_3_2_equisatisfiable_on_all_small_circuits",
        "Lemma316/FrontEnd/Forms",
        "gapForms_sat_iff",
    ),
    (
        "lean_correspondence::gap_front_end_matches_lean_golden",
        "Lemma316/FrontEnd/Encoding",
        "rawForms_sat_iff",
    ),
    (
        "lean_correspondence::gap_front_end_matches_lean_golden",
        "Lemma316/FrontEnd/Encoding",
        "rawEncode_spec",
    ),
    (
        "lean_correspondence::gap_front_end_matches_lean_golden",
        "Lemma316/FrontEnd/Encoding",
        "rawDecode_spec",
    ),
    (
        "gap::tests::paper_song_lemma_3_12_matrix_matches_checker",
        "Lemma316/Bridge",
        "isSolution_iff_residual_eq_zero",
    ),
    (
        "gap::tests::paper_song_lemma_3_12_matrix_matches_checker",
        "Lemma316/Bridge",
        "residual_affine",
    ),
    (
        "gap::tests::paper_song_lemma_3_12_matrix_matches_checker",
        "Lemma316/Bridge",
        "exists_represents",
    ),
    (
        "gap::tests::paper_song_lemma_3_12_columns_match_checker_at_c2",
        "Lemma316/Bridge",
        "exists_represents",
    ),
    (
        "gap::tests::paper_song_lemma_6_2_exhaustive_solution_spaces",
        "Lemma316/Change",
        "isSolution_iff_isSolutionOriginal",
    ),
    (
        "gap::tests::paper_song_lemma_3_3_and_3_4_axis_polynomials",
        "Lemma316/Completeness",
        "lemma_3_4",
    ),
    (
        "gap::tests::paper_song_lemma_3_3_and_3_4_axis_polynomials",
        "Lemma316/Completeness",
        "axisPoly_unique",
    ),
    (
        "gap::tests::paper_song_lemma_3_13_completeness",
        "Lemma316/Completeness",
        "honest_isSolution",
    ),
    (
        "gap::tests::paper_song_lemma_3_13_completeness",
        "Lemma316/Completeness",
        "honest_weight",
    ),
    (
        "gap::tests::paper_song_lemma_3_13_completeness",
        "Lemma316/Completeness",
        "honest_weight_le",
    ),
    (
        "gap::tests::paper_song_lemma_3_13_completeness_one_gate_checker_only",
        "Lemma316/Completeness",
        "honest_isSolution",
    ),
    (
        "gap::tests::paper_app_a2_decodes_honest_tables",
        "Lemma316/Completeness",
        "u_honest",
    ),
    (
        "gap::tests::paper_song_lemma_6_2_exhaustive_solution_spaces",
        "Lemma316/Soundness",
        "soundness",
    ),
    (
        "gap::tests::paper_song_lemma_6_2_exhaustive_solution_spaces",
        "Lemma316/Decoding",
        "decode_spec",
    ),
    (
        "gap::tests::paper_app_a2_berlekamp_massey_is_the_least_window_annihilator",
        "Lemma316/Decoding",
        "annihilates_iff",
    ),
    (
        "gap::tests::paper_app_a2_berlekamp_massey_is_the_least_window_annihilator",
        "Lemma316/Decoding",
        "decode_atoms",
    ),
    (
        "gap::tests::paper_app_a2_decodes_sums_of_three_honest_tables",
        "Lemma316/Decoding",
        "annihilates_iff",
    ),
    (
        "gap::paper_lemma_3_16_reduction_contract_on_identity_circuits",
        "Lemma316/Security",
        "lemma_3_16_completeness",
    ),
    (
        "gap::paper_construction_4_2_gap_round_trip",
        "Lemma316/Security",
        "lemma_3_16_completeness",
    ),
];

/// Removes `--` line comments and (nested) `/- … -/` block comments, which
/// include doc comments.
fn strip_comments(source: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut chars = source.chars().peekable();
    while let Some(ch) = chars.next() {
        match (ch, chars.peek()) {
            ('/', Some('-')) => {
                chars.next();
                depth += 1;
            }
            ('-', Some('/')) if depth > 0 => {
                chars.next();
                depth -= 1;
            }
            ('-', Some('-')) if depth == 0 => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        out.push('\n');
                        break;
                    }
                }
            }
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

#[test]
fn lean_theorems_backing_the_tests_exist() {
    for &(test, file, theorem) in CORRESPONDENCE {
        let source = LEAN_SOURCES
            .iter()
            .find(|(name, _)| *name == file)
            .unwrap()
            .1;
        let code = strip_comments(source);
        let declared = code.lines().any(|line| {
            let line = line.trim_start();
            ["theorem ", "lemma "].iter().any(|kw| {
                line.strip_prefix(kw)
                    .is_some_and(|rest| rest.split_whitespace().next() == Some(theorem))
            })
        });
        assert!(
            declared,
            "{test}: theorem {theorem} not found in {file}.lean"
        );
    }
}

#[test]
fn lean_sources_have_no_escape_hatches() {
    for (file, source) in LEAN_SOURCES {
        let code = strip_comments(source);
        for token in code.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
            assert!(
                !matches!(token, "sorry" | "admit" | "native_decide" | "axiom"),
                "{file}.lean uses `{token}`"
            );
        }
    }
}

/// `LEAN_SOURCES` lists exactly the files of the Lemma 3.16 section on disk
/// (`proofs/MerkleWE/Lemma316.lean` and `proofs/MerkleWE/Lemma316/**`), so
/// the escape-hatch scan covers all of them, and every listed source is
/// the file on disk.
#[test]
fn lean_sources_cover_the_lemma_3_16_section() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("proofs/MerkleWE");
    let mut on_disk = vec!["Lemma316".to_string()];
    let mut stack = vec![root.join("Lemma316")];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "lean") {
                let name = path.strip_prefix(&root).unwrap().with_extension("");
                on_disk.push(name.to_str().unwrap().replace('\\', "/"));
            }
        }
    }
    on_disk.sort();
    let mut listed: Vec<String> = LEAN_SOURCES
        .iter()
        .map(|(name, _)| (*name).to_string())
        .filter(|name| name.starts_with("Lemma316"))
        .collect();
    listed.sort();
    assert_eq!(listed, on_disk);
    for (name, source) in LEAN_SOURCES {
        let path = root.join(format!("{name}.lean"));
        assert_eq!(&std::fs::read_to_string(path).unwrap(), source, "{name}");
    }
}
