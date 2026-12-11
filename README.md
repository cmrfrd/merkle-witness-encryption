# merkle-witness-encryption

A Rust implementation of [*Witness Encryption from Merkle
Puzzles*](https://eprint.iacr.org/2026/3124) (Ziyi Guan and Eylon Yogev, IACR
ePrint 2026/3124), with a Lean 4 formalization of its main proofs.

> **Research code.** It is not audited and must not protect real data. The
> parameters that give meaningful security are far too large to run; see
> [Limitations](#limitations).

## What it does

Witness encryption locks a message under a *statement* instead of a key, for
example "this circuit has a satisfying input" or "143 = a·b with 1 < a, b < 16".
Anyone who knows an answer (a *witness*) can decrypt. If the statement is
false, the message stays hidden. The encryptor needs no answer, no recipient
keys and no trusted setup.

This scheme builds it from a hash function alone, SHA-256 modelled as a random
oracle:

1. **Reduce** the statement to syndrome decoding: a binary matrix `A` and a
   target `s`, where a witness gives a small set of columns that adds up to `s`.
2. **Share** the bit `b` linearly: pick a random `u` with `⟨u, s⟩ = b`, and give
   column `i` the share `yᵢ = ⟨u, aᵢ⟩`. The shares of any set of columns that
   adds up to `s` add up to `b`.
3. **Lock** each share in a Merkle puzzle that costs about `D` hash calls to
   open.

An honest decryptor opens at most `k` puzzles, about `kD` hash calls. On a
false statement, fewer than `K` shares reveal nothing, and an attacker with at
most `KD/16` hash calls has advantage below `2^-K` (Lemma 3.11). The scheme is
also extractable: an attacker that decrypts effectively knows a witness (§4.5).

## Quick start

```toml
[dependencies]
merkle-witness-encryption = { git = "https://github.com/cmrfrd/merkle-witness-encryption" }
getrandom = { version = "0.4", features = ["sys_rng"] }
```

```rust
use merkle_witness_encryption::circuit::CircuitBuilder;
use merkle_witness_encryption::gadget::CircuitSat;
use merkle_witness_encryption::{Error, Params, WitnessEncryption};

fn main() -> Result<(), Error> {
    // Statement: "I know x0, x1 with x0 ∧ ¬x1".
    let mut b = CircuitBuilder::new(2);
    let (x0, x1) = (b.input(0), b.input(1));
    let not_x1 = b.not(x1);
    let out = b.and(x0, not_x1);
    let circuit = b.build(out)?;

    // D = 2^10 keys per puzzle.
    let we = WitnessEncryption::new(CircuitSat, Params::with_log2_keys(10)?);
    let mut rng = getrandom::SysRng;
    let ciphertext = we.encrypt(&circuit, true, &mut rng)?;
    assert!(we.decrypt(&circuit, &ciphertext, &[true, false])?);
    Ok(())
}
```

More in `examples/`:

```sh
cargo run --release --example factoring          # anyone who can factor 143 decrypts
cargo run --release --example syndrome_decoding  # a low-weight syndrome decoding solution decrypts
cargo run --release --example one_bit_argument   # the one-bit argument for NP of §1.2
cargo run --release --example theorem_4_1        # Theorem 4.1's parameters
cargo run --release --example gap                # the gap reduction (Lemma 3.16) end to end
```

## What's here

| Path | Contents |
|---|---|
| `src/` | the scheme: oracle, puzzles, sharing, syndrome decoding, reductions, encryption, extractor, Theorem 4.1's parameters |
| `src/gap/` | Song's gap reduction (Lemma 3.16): circuits → quadratic forms → a binary system with a weight gap, and its decoder |
| `proofs/` | Lean 4 + Mathlib: correctness, privacy and extraction; Lemmas 3.10, 3.11, 3.13 and 3.16; Theorem 4.1's security in the random-oracle model |
| `tests/` | the paper's claims checked directly, Lean ↔ Rust golden data, property tests |
| `benches/`, `docs/performance.md` | Criterion benchmarks and 40 measured optimization cycles |
| `docs/mutations.md` | mutation testing of the gap reduction |
| `AGENTS.md` | detailed status, conventions, deviations from the paper and a notation map |

## Limitations

- **The runnable reduction has no real gap.** The circuit gadget
  (`CircuitSat`) is exact and machine-checked, but `K = k + 2`: an attacker
  opens only two more puzzles than an honest decryptor. It demonstrates
  correctness and extraction, not security.
- **The reduction with a real gap is enormous.** Song's construction
  (`gap::GapReduction`) makes `K/k` grow with the instance, but a 4-variable
  system already needs about 6.7·10⁹ columns for `K/k ≈ 1.92`, and the
  guarantee at `ε = ½` needs honest work of polynomial degree at least 72. The
  crate builds toy instances only. Theorem 4.1 is a feasibility result.
- **Security is fine-grained.** Breaking costs about `T^{2−ε}` hash calls
  against honest work `T`: at best quadratic, as with Merkle's original
  puzzles.
- **One bit per ciphertext**, and the analysis covers classical adversaries in
  the random-oracle model.

## Building

```sh
cargo test                                # also: --features parallel
cargo clippy --all-targets -- -D warnings
cargo bench --bench scheme
(cd proofs && lake exe cache get && lake build)
```

The crate is `no_std` + `alloc`, needs Rust 1.88 or later, and has one
optional feature, `parallel` (rayon).

## References

- Ziyi Guan and Eylon Yogev. *Witness Encryption from Merkle Puzzles.* IACR
  ePrint 2026/3124. <https://eprint.iacr.org/2026/3124>
- Zhao Song. *Hardness of Euclidean Closest Vector within n^{1/2−ε} and Binary
  Nearest Codeword within n^{1−ε}.* IACR ePrint 2026/1655.
  <https://eprint.iacr.org/2026/1655>

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT) at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this work by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.
