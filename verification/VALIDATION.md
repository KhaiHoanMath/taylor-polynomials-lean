# Validation record — 14 December 2026

This continuation adds 195 source modules to the previously verified
961-module project. The [whole-manuscript scope](MANUSCRIPT_SCOPE.md)
distinguishes completed results from assertions that retain mathematical
hypotheses. The revised manuscript is not yet completely formalized.

## Pinned environment

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Siegel–Walfisz development | `BombieriVinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Local-different source | `tianyipeng/fermats-last-theorem` at `9e5f05a13048588eeef806e16f4cb2161801bc8a` |
| Poitou–Odlyzko source | `ImperialCollegeLondon/FLT` at `01370b013e55c83f1994af814cd31cb8fb2ef653` |
| Mahler-measure source | `ckkogler/odlyzko-poonen-lean` at `e79540e23d591907eed55268f1ada10340d1de69` |
| Sylvester–Schur source | `Coder-Osman/mathlib4` at `33991b2bbe6c0bd192b7c789bbd0b1db33d8e456` |

Original licenses, source mappings, reversible adaptation patches and
hashes are retained. [NOTICE.md](NOTICE.md) identifies the sources and
distinguishes imported proofs from new project arguments.

## Checks for this continuation

| Check | Result |
| --- | --- |
| `python3 verification/check_imports.py` | Passed: all 1,156 project source modules imported exactly once |
| `python3 verification/check_analytic_sources.py` | Passed: 753 files and four pinned repository revisions |
| `python3 verification/check_local_different.py` | Passed: eight adapted files and attribution records |
| `python3 verification/check_odlyzko.py` | Passed: 208 files, reconstructed hashes, patch and license |
| `python3 verification/check_odlyzko_poonen.py` | Passed: 57 files, reconstructed upstream bytes and Git blobs, patch and license |
| `python3 verification/check_sylvester_schur.py` | Passed: eleven files, reconstructed upstream bytes and Git blobs, patch and Apache-2.0 license |
| `python3 verification/check_tables.py` | Passed |
| Uniform Fourier witness reproduction | Both generated sources reproduced byte for byte |
| Half-integral certificate reproduction | All fifteen generated sources reproduced byte for byte |
| All 195 added source modules | Passed with pinned Lean 4.33.1 |
| Recovered-source replay | All 127 files freshly checked; successful records match current source hashes |
| Combined `TaylorGalois` import | Passed |
| `lake build` | Passed: 6,338 jobs completed successfully |
| `verification/Audit.lean` | Passed: 28,382 declarations, including 25,422 theorem declarations, in 1,157 modules |
| `verification/Statements.lean` | Passed, including the new unconditional theorem types and printed axiom dependencies |
| `verification/Examples.lean` | Passed, including the new integer-polynomial regression examples |
| `git diff --check HEAD` | Passed |

This table records this checkout's checks. The preceding commit
[`2562b9c`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/2562b9c6a9311fad74edf27f4ad92cf7b010df9f)
also has a successful complete GitHub Actions run. Its former counts of
6,006 build jobs and 21,081 audited declarations describe that preceding
revision, not the enlarged library in this continuation.

The all-source audit selects declarations by originating module, including
private and generated declarations and imported proofs that retain their
original namespaces. It rejects every transitive axiom except `propext`,
`Classical.choice` and `Quot.sound`; in particular, `sorryAx` is forbidden.
Declaration counts include generated infrastructure and certificates and
are not a count of distinct mathematical results.

The audited module count includes the root aggregate in addition to the
1,156 source modules. The complete transitive axiom set printed by this
revision was `[Quot.sound, Classical.choice, propext]`.

## Statement-level scope

The substantial new closed endpoints include signed factorial-power
irreducibility for `n>k≥1`, its exact number-field alternating threshold,
and the first unit-multiplier Mittag–Leffler family for every positive
step. The automatic procedures construct their rational limiting
projection and decide convergence and endpoints without a supplied limit.
The coefficient-program reductions now concern the rational coefficients
themselves and retain positivity, entire-function and order-zero promises.

The certified random laws have unconditional rational-irreducibility
estimates, and the reduced half-integral threshold has infinite-range
irreducibility and full symmetric groups in prime degrees. Rational
irreducibility does not discharge the full random Galois probability
estimate: `FourPrimeEstimate` remains explicit in its applications.

The general bounded/shifted Mittag–Leffler assertions, composite
half-integral degrees beyond the finite range, the numerical prime-loss
onset, two particular automatic-theorem formulations and the unrestricted
attainable-frequency converse have the precise boundaries recorded in
[MANUSCRIPT_SCOPE.md](MANUSCRIPT_SCOPE.md). An axiom audit does not remove
hypotheses from a theorem type. [Statements.lean](Statements.lean) displays
the unconditional endpoints and reusable conditional interfaces.

## Executable and independent checks

[AutomaticExamples](../TaylorGalois/AutomaticExamples.lean) checks exact
projection certificates for averaging, periodic, transient and multiple
recurrent-class matrices, rejects an invalid certificate, and computes
the actual mean limits `some (1/3)` and `some (1/2)`. Finite certificate
proofs use kernel reduction. No efficiency guarantee for the exhaustive
decision procedures is asserted.

The integer-polynomial examples check irreducible and reducible monic
polynomials, constants, zero, nonmonic inputs and redundant trailing zeros.
The checker theorem recognizes monicity together with irreducibility of
the decoded integer polynomial over the rationals.

The independent arithmetic verifier checks the central and Catalan
examples, quotient tests, squarefree reductions, discriminants,
factorization types and cycle certificates. The Fourier and half-integral
generators only propose finite data; Lean separately proves the arithmetic
and primality claims. No Python or external computer-algebra computation
is accepted as a mathematical axiom.

[GitHub Actions](../.github/workflows/lean.yml) repeats the source checks,
generated-data reproduction, full build, all-source axiom audit, statement
audit and executable examples. The two new provenance checkers are
included in that workflow.
