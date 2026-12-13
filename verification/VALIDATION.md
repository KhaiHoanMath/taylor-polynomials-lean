# Validation record — 13 December 2026

All checks below passed for the completed continuation update. This records
checked sources and proof dependencies. The [coverage report](DECEMBER.md)
records the exact mathematical scope and the work still remaining.

## Pinned environment

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Siegel–Walfisz development | `BombieriVinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` |

The remaining analytic dependency revisions and their source attribution are
recorded in [NOTICE.md](NOTICE.md) and the Lake manifest.

## Results

| Check | Result |
| --- | --- |
| `python3 verification/check_imports.py` | All 550 project source modules are imported exactly once |
| `python3 verification/check_analytic_sources.py` | Verified 753 analytic source files and four pinned repository revisions |
| `lake build` | Passed; 5,511 build jobs |
| `lake env lean verification/Audit.lean` | Passed; 12,119 declarations, including 10,777 theorem declarations, in 551 modules |
| `lake env lean verification/Statements.lean` | Passed |
| `lake env lean verification/Examples.lean` | Passed |
| `python3 verification/check_tables.py` | Passed |
| `python3 verification/generate_uniform_witnesses.py` | Reproduced both generated Fourier source files byte for byte |
| `git diff --check HEAD` | Passed |

The audit's module count includes the root `TaylorGalois` aggregate in addition
to the 550 source modules beneath `TaylorGalois/`. Declaration counts include
private and generated declarations and finite certificates; they are not counts
of distinct mathematical results.

The complete transitive axiom set reported by Lean was:

```text
[Quot.sound, Classical.choice, propext]
```

The audit rejects every other axiom, including `sorryAx`. It checks all project
declarations by their module of origin, including the entire Schinzel proof and
the newly imported prime-distribution theorem as used by the project.

`UniformPNT`, `PolylogPrimes`, the generic signed irreducibility criterion, and
both positive-`N=1` and signed frequency formulas now have proofs with no
remaining analytic, irreducibility, or Galois-group input. The precise field and
parameter conditions remain visible in their types. `FourPrimeEstimate` and
the eventual-symmetry hypotheses for the remaining larger multipliers are still
mathematical hypotheses; an axiom audit does not discharge them.

## Fresh kernel replay

An additional local check ran

```bash
lake env leanchecker --fresh -v TaylorGalois.LogSavingComplete
```

It completed successfully with `CHECKS COMPLETE`, replaying the safe
declarations in the analytic import closure in a fresh Lean kernel environment.
The pinned analytic proof sources were also rebuilt through Lake. The
transitive-axiom audit of `BombieriVinogradov.SiegelWalfisz.siegel_walfisz` and
the assembled logarithmic-saving conclusions reports only the three standard
axioms listed above. This records the proof closure actually used here.

## Examples and finite arithmetic

The Lean examples include the existing multiplication-table certificates and
invalid-input rejection checks. New examples exercise the positive-family
classification for first, even and odd indices; a generic signed degree outside
the power-of-two subfamily; the signed linear case; rejection of both signed
degree-six exceptions; and the uniform Fourier theorem for an interval of
length one million.

The uniform Fourier witnesses use exact integer square-root bounds. Their
inequalities and divisor/shift sums are checked by Lean kernel reduction. The
Python generator only proposes the witness integers. The reduced half-integral
certificates likewise prove the finite range inside Lean, covering 45,000
admissible numerator/degree pairs through 130 prime-pair bands, 12 singleton
indices and 14 two-prime bands.

The independent Python checks verify:

- 28 central full-cycle witnesses by polynomial gcd;
- 2,000 modulo-three and 600 modulo-five quotient tests and both tail bounds;
- 60 Catalan squarefree-reduction checks;
- 25 Catalan packets covering degrees 33 through 17,325;
- four exact discriminants and their listed inertia primes;
- both degree-six factorization types `(1, 2, 3)`;
- the degree-ten reciprocal factorization type `(1, 2, 7)` modulo 29.

These calculations supplement the kernel proofs. No external computation is
accepted as a Lean proof. GitHub Actions repeats the source coverage, source
provenance, witness reproduction, full build, axiom audit, statement, example
and finite-table checks.
