# Validation record — 15 December 2026, second continuation

This continuation adds **43 Lean source modules** to the published baseline
[`c387d36`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/c387d36fbd7f52fb2eefdcfedd901c611822d083).
The complete Lake build, all-source transitive-axiom audit, statement audit
and executable examples passed against one frozen proof-source tree.
The last gate finished at `2026-12-15T14:42:42.900936+08:00` (Asia/Shanghai).

The [machine-readable record](continuation_checks_2026-12-15_round2.json)
contains the source digest, gate times, commands, exit codes, log hashes,
and output summaries. All 23 final gates passed. Earlier failed
or resource-limited attempts are excluded from this evidence.

The five main Theorems A–E were already complete at the baseline and remain
complete. A separate [main endpoint interface review](MAIN_ENDPOINT_REVIEW_2026-12-15.md)
checks that unresolved analytic or group-theoretic premises are not hidden
in their public statements. The entire revised manuscript is still **not
completely formalized**: two quantitative analytic inputs remain, as stated
below and in [MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md).

## Pinned environment and adapted sources

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| PrimeNumberTheoremAnd | `0f15a38c619298b5cd786d39a84dd4bb8997324c` |
| BombieriVinogradov | `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Finite Dusart certificates and verifier | `teorth/IEANTN` PR 415 at `76d46d717cc0b32ce3f303d683d663336e384e40` |
| Weighted large-sieve and arithmetic proof sources | `facebookresearch/atlas-lean` at `2e04be24f8f987230120bb39cf7448a51cb2217a` |

The compiler and dependency pins are unchanged. The two new proof ports
retain their original licenses, attribution, exact upstream hashes and
reversible adaptation patches. Their provenance checks reconstruct the
original bytes and verify their hashes and Git blob identifiers. See
[NOTICE](NOTICE.md), [finite Dusart provenance](dusart_finite/SOURCE.md),
and [Atlas sieve provenance](atlas_bt/SOURCE.md).

The finite Dusart import deliberately ends at the unconditional finite
ladder. It does not import the upstream conditional analytic tail.
The previously adapted local-different, Poitou–Odlyzko, Mahler-measure,
Sylvester–Schur, Schur exponential, Nagura and coprime Hensel proofs retain
their separate pinned provenance records and checks.

## Completed final gates

| Check | Observed result |
| --- | --- |
| Complete source coverage | All 1,595 project source modules imported exactly once |
| Complete `lake build`, including the aggregate | Passed: 6,882 jobs |
| Whole-library `verification/Audit.lean` | Passed: 169,529 declarations, including 165,277 theorem declarations, in 1,596 modules |
| Full `verification/Statements.lean` | Passed, including the new actual-polynomial endpoints and printed axiom dependencies |
| Full `verification/Examples.lean` | Passed, including a nonintegral prime-interval argument and arbitrary bounded rows of degree one million |
| Frozen proof-source comparison | Passed before and after every final gate across 1,602 selected source/configuration files |
| All analytic and adapted-source provenance checks | Passed, including the finite Dusart and Atlas sieve sources |
| Finite arithmetic tables | Passed |
| Uniform Fourier witnesses | Both generated sources reproduced byte for byte |
| Earlier half-integral certificates | All fifteen generated sources reproduced byte for byte |
| Twin-prime coverage | All 92 certificate modules and the dispatcher reproduced for 368 blocks |
| Upper-window factorial kernels | All 52 generated Lean files reproduced exactly; their finite assertions and unbounded tails were checked by Lean |
| First factorial prime-power certificate | Reproduced: 3,076 endpoint rows, 4,214 intervals, 5,723 prime-power witnesses |
| Shifted factorial prime-power certificate | Reproduced: 3,076 endpoint rows, 3,464 intervals, 3,925 prime-power witnesses |
| `git diff --check HEAD` | Passed |

The complete transitive axiom set is exactly
`[Quot.sound, Classical.choice, propext]`. The audit selects declarations
by originating module, including private and generated declarations and
adapted proofs retaining their original namespaces. Any other axiom,
including `sorryAx`, causes failure. The module count includes the root
aggregate. Declaration and source-module counts include certificates and
infrastructure; they are not counts of distinct mathematical results.

The frozen proof-source digest is
`3d743e17feea77bc261f396f4979a661cfd626bfbdf1a3f40571dc2f041942fe`.
It is SHA-256 of the UTF-8 concatenation of each relative path, a NUL byte,
its SHA-256 hex digest, and a newline. Paths are ordered by their POSIX
components, as in Python `pathlib.PurePosixPath`; this matches the original
runner's `pathlib.Path` ordering on Linux. The file set contains
every project Lean source, the aggregate, the three Lean verification
programs, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.
Documentation and this validation report are outside that proof-source
digest.

## Mathematical scope of this continuation

The new unconditional results include:

- The real-variable prime interval `x < p ≤ x(1 + 1/(log x)^3)` for
  `89693 ≤ x < 110007371`, proved from 26,502 certified prime witnesses.
- The exact second Mittag–Leffler numerical Galois cutoff for every step
  `m ≥ 2`, throughout the degrees `n < 220014742` satisfying its original
  lower cutoff and stated exceptional-set condition. For `m ≥ 3`, no
  exceptional-set condition is needed. Rational and relative
  irreducibility and both discriminant classifications concern the actual
  polynomials. See [FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md).
- The coefficient-two interval Brun–Titchmarsh upper estimate whenever
  `y/q ≥ 15000`, with all weighted large-sieve and numerical-denominator
  ingredients proved. See [NUMERICAL_LOSS_SIEVE](NUMERICAL_LOSS_SIEVE.md).
- Every upper-loss estimate used by the block and short-cycle tests,
  together with the actual-index construction and numerical applicability
  checks in the original prime-loss onset. The existence of surviving
  primes also uses the packet lower bound described below.

The new **conditional** endpoint completes the actual number-field Galois
deduction from the explicitly displayed progression theta estimates. It
constructs the required reduced class, checks the original piecewise BMOR
domain, and derives irreducibility, alternating containment and full
symmetry in odd degree. The theta estimate remains an argument of the
theorem. See [NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md).

The remaining mathematical inputs are therefore:

1. A Lean proof of the explicit BMOR progression theta estimate itself,
   for the numerical prime-loss corollary at its stated onset.
2. A Lean proof of the unbounded short-prime-interval tail needed by the
   original general-step second Mittag–Leffler numerical group cutoff,
   beyond the new finite range and outside the previously completed
   unbounded steps `2,3,4,6,12`.

The earlier all-degree half-integral cutoff, bounded-alphabet
`FourPrimeEstimate`, main Theorems A–E, and eventual all-step Galois-frequency
results are preserved. An axiom audit does not discharge an explicit
hypothesis still present in a theorem type.

The [analytic input source review](ANALYTIC_INPUT_REVIEW_2026-12-15.md)
records why the inspected asymptotic endpoints and conditional upstream
numerical theorems do not discharge these remaining fixed-onset inputs.

## Historical evidence and remote CI

| Published revision | Source modules | Build jobs | Audited declarations / theorems / modules |
| --- | ---: | ---: | --- |
| [4cf5ce1](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/4cf5ce1c95fa563adbb2e71e6f5f6daf94216bbb) | 1,156 | 6,338 | 28,382 / 25,422 / 1,157 |
| [2f5532a](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/2f5532ac647ae81803badc7128a3deead7aec004) | 1,307 | 6,516 | 164,053 / 160,579 / 1,308 |
| [197c88e](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/197c88e55cf20addd15d7287049d66d5913f9e2c) | 1,407 | 6,636 | 165,263 / 161,689 / 1,408 |
| [c387d36](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/c387d36fbd7f52fb2eefdcfedd901c611822d083) | 1,552 | 6,837 | 167,597 / 163,790 / 1,553 |

Each historical row had successful local builds and all three Lean
verification gates. The baseline's original frozen-source evidence is
preserved in [the first continuation record](continuation_checks_2026-12-15.json).
Observed successful GitHub Actions runs include
[2f5532a](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49244759088),
[197c88e](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49272672979),
and [c387d36](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49361330506).
Those remote successes belong to their stated revisions. The current
continuation's evidence above is its frozen-source local record; the
[workflow page](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)
shows the separate remote checks for the published revision.

## Reproduction and resource handling

[GitHub Actions](../.github/workflows/lean.yml) repeats source coverage,
provenance, generated-data reproduction, full build, axiom audit, statements
and examples. Exact final commands are in the machine-readable record.

Every final gate was restarted with the unchanged pinned compiler under
one exclusive resource gate, using `-j1 -M8500` for every compiler invocation.
Lake scheduled with eight threads; the exclusive gate allowed only one
compiler process at a time, and per-source locks prevented simultaneous
writes to the same compiler output. The successful aggregate build used
genuine Lake dependency tracking and could reuse previously checked genuine
objects. This is not a claim that every object was rebuilt from scratch
under the larger memory ceiling.

The earlier full-build attempt finished at
`2026-12-15T14:34:14.372148+08:00` (Asia/Shanghai) with build exit code
`1`. Its
5 reported target failures were Lean
`memory_exception` failures under the ordinary `-M4200` ceiling. The proof
sources were unchanged. Its complete record and logs were archived, and its
summary is retained separately in the machine-readable record as excluded
evidence. No gate from that incomplete attempt is substituted for the
restarted final gates.

Historical cache preparation used ordinary `-j1 -M4200` compilers with
concurrency adjusted between one and three, and exclusive `-j1 -M8500`
compilers for selected large checks. That scheduling history is retained
separately from the successful final-run policy. A separate auxiliary Lake
builder for `AlphabetComplete` and `HalfHighGroup` was stopped with observed
exit code `130` to reduce competing import working sets. Its partial run is
also excluded from passed verification gates. The complete aggregate build
and all restarted final gates are the verification evidence; no build traces
or proof objects were synthesized. No external arithmetic computation is
accepted as a mathematical axiom.

To avoid exhausting disk space during these builds, completed generated
`.setup.json` compiler-input metadata was removed only after the corresponding
checked object and build trace existed and were at least one minute old.
The source files, checked proof objects and build traces were retained.
Lake regenerates this metadata when needed. The machine-readable record
lists the cleanup counts and reclaimed bytes.
