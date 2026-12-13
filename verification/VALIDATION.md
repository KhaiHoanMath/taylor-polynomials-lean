# Validation record — 13 December 2026

The following checks passed for the December formalization update. This records
the checked source scope and proof dependencies; the [coverage report](DECEMBER.md)
separately records the mathematical hypotheses and remaining work.

## Pinned environment

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

## Results

| Check | Result |
| --- | --- |
| `python3 verification/check_imports.py` | All 492 project source modules are imported exactly once |
| `lake build` | Passed; 4,547 build jobs |
| `lake env lean verification/Audit.lean` | Passed; 10,270 declarations, including 8,962 theorem declarations, in 493 modules |
| `lake env lean verification/Statements.lean` | Passed |
| `lake env lean verification/Examples.lean` | Passed |
| `python3 verification/check_tables.py` | Passed |
| `git diff --check` | Passed |

The module count in the axiom audit includes the root `TaylorGalois` aggregate
in addition to the 492 source modules beneath `TaylorGalois/`. The declaration
counts include private and generated declarations; they are not counts of
distinct mathematical results.

The complete transitive axiom set reported by Lean was:

```text
[Quot.sound, Classical.choice, propext]
```

The audit rejects any other axiom, including `sorryAx`. Mathematical hypotheses
such as `PolylogPrimes` and `FourPrimeEstimate` are still hypotheses in the
relevant theorem types; passing the audit does not prove those inputs.

## Executable and independent checks

The Lean examples include the existing multiplication-table certificates and
invalid-input rejection checks. The new examples evaluate the bounded-alphabet
continuation, prove the symmetric Galois image of `Polylog.L 1 1 9`, and apply
the exact irreducibility criterion to `Tail.positive 8 4 100`.

The independent Python checks verify:

- 28 central full-cycle witnesses by polynomial gcd;
- 2,000 modulo-three and 600 modulo-five quotient tests and both tail bounds;
- 60 Catalan squarefree-reduction checks;
- 25 Catalan packets covering degrees 33 through 17,325;
- four exact discriminants and their listed inertia primes;
- both degree-six factorization types `(1, 2, 3)`;
- the degree-ten reciprocal factorization type `(1, 2, 7)` modulo 29.

These calculations supplement the kernel proofs. No external computation is
accepted as a Lean proof. GitHub Actions repeats the source coverage, build,
axiom audit, statement, example and finite-table checks.
