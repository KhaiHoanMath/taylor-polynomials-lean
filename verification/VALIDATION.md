# Validation record — 14 December 2026

The current continuation adds **100 Lean source modules** to the published
baseline `2f5532a`. Its complete build, all-source transitive-axiom audit,
statement audit and executable examples passed against one frozen
proof-source tree. The last gate finished at
`2026-12-14T19:05:57.387483+08:00` (Asia/Shanghai).

The [machine-readable record](continuation_checks_2026-12-14.json) includes
the source digest, gate times, exit codes and log hashes. Historical
counts are separate below. The revised manuscript is still **not completely
formalized**; [MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md) lists the boundaries.

## Pinned environment

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| PrimeNumberTheoremAnd, including Mertens | `0f15a38c619298b5cd786d39a84dd4bb8997324c` |
| Siegel–Walfisz development | `BombieriVinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Local-different source | `tianyipeng/fermats-last-theorem` at `9e5f05a13048588eeef806e16f4cb2161801bc8a` |
| Poitou–Odlyzko source | `ImperialCollegeLondon/FLT` at `01370b013e55c83f1994af814cd31cb8fb2ef653` |
| Mahler-measure source | `ckkogler/odlyzko-poonen-lean` at `e79540e23d591907eed55268f1ada10340d1de69` |
| Sylvester–Schur source | `Coder-Osman/mathlib4` at `33991b2bbe6c0bd192b7c789bbd0b1db33d8e456` |
| Schur exponential source | `anatoliiohorodnyk/lean-fc-proofs` at `83f95df1123bfdc7937bb7358bb65f658c30d554` |

Original licenses, source mappings, reversible adaptation patches and
hashes are retained. [NOTICE.md](NOTICE.md) identifies the sources and
distinguishes imported proofs from new project arguments.


Toolchain and dependency revisions are unchanged. The analytic manifest
now includes the already pinned Mertens module used in the new
random-partition estimates.

## Completed gates for this continuation

| Check | Observed result |
| --- | --- |
| Complete source coverage | All 1,407 project source modules imported exactly once |
| Complete `lake build`, including the aggregate | Passed: 6,636 jobs |
| Whole-library `verification/Audit.lean` | Passed: 165,263 declarations, including 161,689 theorem declarations, in 1,408 modules |
| Full `verification/Statements.lean` | Passed, including the unconditional endpoints and printed axiom dependencies |
| Full `verification/Examples.lean` | Passed |
| Frozen proof-source comparison | Passed before and after every final gate, across 1,414 selected source/configuration files |
| Analytic provenance | Passed: 754 files at four pinned repository revisions |
| Local-different provenance | Passed: eight adapted files and attribution records |
| Poitou–Odlyzko provenance | Passed: 208 files, reconstructed upstream hashes, patch and license |
| Mahler-measure provenance | Passed: 57 files, reconstructed upstream bytes and Git blobs, patch and license |
| Sylvester–Schur provenance | Passed: eleven adapted files, reconstructed upstream bytes and Git blobs, patch and license |
| Schur exponential provenance | Passed: ten adapted modules, reconstructed upstream bytes and Git blob, patch and license |
| Finite arithmetic tables | Passed |
| Uniform Fourier witnesses | Both generated sources reproduce byte for byte |
| Earlier half-integral certificates | All fifteen generated sources reproduce byte for byte |
| Twin-prime coverage | All 92 certificate modules and the dispatcher reproduce for 368 blocks |
| `git diff --check HEAD` | Passed |

The complete transitive axiom set is exactly
`[Quot.sound, Classical.choice, propext]`. The audit selects declarations
by originating module, including private and generated declarations and
adapted proofs retaining their original namespaces. Every other axiom,
including `sorryAx`, causes failure. Its module count includes the root
aggregate. Declaration counts include certificates and infrastructure;
they are not counts of distinct mathematical results.

The source digest is
`34758f0701c3773e250119ea145b5525cf7b39c1bb655f3d4ee6d96e72e8f22b`.
It is SHA-256 of the UTF-8 concatenation of each sorted relative path,
a NUL byte, its SHA-256 hex digest, and a newline. The file set contains
every project Lean source, the aggregate, the three Lean verification
programs, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.
Documentation updates do not alter that proof tree.

## Statement-level scope

The original `FourPrimeEstimate` definition is proved in
[RandomGaloisProbability](../TaylorGalois/RandomGaloisProbability.lean).
Its actual Galois-failure probability is eventually bounded by
`A*n^(-1/2048000000)` under the stated positive normalized law and Fourier
test. [AlphabetComplete](../TaylorGalois/AlphabetComplete.lean) discharges
the probability hypothesis in the measure/category, uniform-law,
effective continuation, full oscillation and displayed-program
nonsemidecidability endpoints.

[HalfPolynomialReduced](../TaylorGalois/HalfPolynomialReduced.lean)
proves the polynomial-weight reduced half-integral appendix cutoff in
every degree over every number field, under its exact hypotheses.
Both bounded Mittag–Leffler families have their full other-frequency-zero
conclusions; [FACTORIAL_FAMILIES_COMPLETION](FACTORIAL_FAMILIES_COMPLETION.md)
also records the explicit first-family cutoff and eventual every-degree
second-family result for steps at least three.

Every fixed nonnegative factorial shift has density-one rational
irreducibility. Every positive shift has alternating containment in
density one and other frequency zero; every odd shift has the full
rational frequency triple `(1,0,0)`. The actual inertia cycles, group
assembly and frequency deductions are included in the audit; see
[FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md).

The remaining assertions are the unrestricted exact positive-margin
`2C` refinement, the explicit numerical prime-loss onset, the universal
sharp Mittag–Leffler starting degrees, and symmetric density one for
even positive factorial shifts. An axiom audit does not discharge
hypotheses still displayed in a theorem type.

## Historical evidence

| Published revision | Source modules | Build jobs | Audited declarations / theorems / modules |
| --- | ---: | ---: | --- |
| [4cf5ce1](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/4cf5ce1c95fa563adbb2e71e6f5f6daf94216bbb) | 1,156 | 6,338 | 28,382 / 25,422 / 1,157 |
| [2f5532a](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/2f5532ac647ae81803badc7128a3deead7aec004) | 1,307 | 6,516 | 164,053 / 160,579 / 1,308 |

Both historical rows had successful complete local builds and all three
Lean verification gates. The `2f5532a` baseline also has an observed
successful [GitHub Actions run](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49244759088).
That remote success belongs to the baseline. The current continuation's
evidence is the frozen-source local gate record above.

## Reproduction and resource handling

[GitHub Actions](../.github/workflows/lean.yml) repeats source checks,
generated-data reproduction, complete build, axiom audit, statements and
examples. The commands are also in the machine-readable record.

The local checks used the pinned compiler, with at most two ordinary
compiler processes at `-j4 -M4200` and exclusive `-j1 -M8500` runs for
large imports and aggregate checks. Earlier resource-limited attempts
are not counted as successful gates. Completed-build `.setup.json`
inputs were removed before the final run to reclaim disk space; Lake
regenerates them as needed. Proof sources, checked objects and build
traces were retained. No external arithmetic computation is accepted
as a mathematical axiom.
