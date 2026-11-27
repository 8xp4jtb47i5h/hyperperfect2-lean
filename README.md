# A 2-hyperperfect number not of the form 3^m (3^(m+1) − 2)

A number `n > 1` is 2-hyperperfect if `n = 1 + 2·(s(n) − 1)`, where `s(n)` is the sum of the
proper divisors of `n`. All numbers `3^m (3^(m+1) − 2)` with `3^(m+1) − 2` prime are
2-hyperperfect. This repository proves the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) statement
`HyperperfectNumber.two_hyperperfect_characterization`
(`FormalConjectures/Wikipedia/HyperperfectNumber.lean`): not every 2-hyperperfect number has
this form.

## The witness

`N = 3^16 · 129140227 · 256572153302107 · 225205396855537107298933866373`, found by
A. Violette (June 2026, [OEIS A007593](https://oeis.org/A007593)).

## The proof

1. The three large factors are prime. Each is proved by Lucas's test (`lucas_primality`) from a
   factorization of `p − 1` and a witness `a`. Large primes in those factorizations
   (137002507849 and 153174091919) get certificates of their own; smaller ones use `norm_num`.
   Modular powers are computed by `powModF`, a square-and-multiply function proved equal to
   `b^e % m`, and checked with `decide +kernel`.
2. `σ(N) = σ(3^16)·(p + 1)(q + 1)(r + 1)` by multiplicativity of `σ`, which gives `s(N)` and
   the identity `N = 1 + 2·(s(N) − 1)`.
3. `N ≠ 3^m (3^(m+1) − 2)`: a finite check for `m < 130`, and `3^m > N` otherwise.

## Repository map

- `Challenge.lean`: the definition and statement, copied verbatim from Formal Conjectures.
  This is the file to audit.
- `Solution.lean`: the same declaration, proved.
- `HP2/Defs.lean`: the same definition, for the proof development.
- `HP2/Proof.lean`: certificates and the proof.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The Lean code was written by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of
the maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line
by a human. See `formalization.yaml`.

This project is prepared for the [Palomar registry](https://palomar-registry.org/).

## Licence

Apache License 2.0. See `LICENSE`.
