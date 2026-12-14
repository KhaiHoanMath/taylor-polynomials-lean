# Validation record — 15 December 2026

This continuation adds **145 Lean source modules** to the
published baseline `197c88e`. Its complete Lake build, all-source
transitive-axiom audit, statement audit and executable examples passed
against one frozen proof-source tree. The last gate finished at
`2026-12-15T02:07:11.044088+08:00` (Asia/Shanghai).

The [machine-readable record](continuation_checks_2026-12-15.json) contains
the source digest, gate times, exit codes and log hashes. Only successful
final gates are counted below. The entire revised manuscript is still
**not completely formalized**; [MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md)
identifies the remaining mathematical inputs.

## Pinned environment

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| PrimeNumberTheoremAnd | `0f15a38c619298b5cd786d39a84dd4bb8997324c` |
| BombieriVinogradov | `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Adapted Nagura proof | `thisisanameforsure/open_proof_network_graph` at `0f4918bc3e35f6e7f70be8d8cc917694577b4995` |
| Adapted coprime Hensel lifting | `n-yamaguchi-0729/NYLL` at `62bbd45d58434d117905b0afd54fd487db8dd101` |

The compiler and package pins are unchanged. The new adapted proofs have
their original licenses, exact upstream hashes and reversible adaptation
patches. [NOTICE](NOTICE.md), [Nagura provenance](nagura/SOURCE.md), and
[Hensel provenance](shift_hensel/SOURCE.md) give the attribution and source
mapping. The previously adapted local-different, Poitou–Odlyzko,
Mahler-measure, Sylvester–Schur and Schur exponential proofs retain their
separate pinned provenance records and checks.

## Completed final gates

| Check | Observed result |
| --- | --- |
| Complete source coverage | All 1,552 project source modules imported exactly once |
| Complete `lake build`, including the aggregate | Passed: 6,837 jobs |
| Whole-library `verification/Audit.lean` | Passed: 167,597 declarations, including 163,790 theorem declarations, in 1,553 modules |
| Full `verification/Statements.lean` | Passed, including the new actual-polynomial endpoints and printed axiom dependencies |
| Full `verification/Examples.lean` | Passed |
| Frozen proof-source comparison | Passed before and after every final gate across 1,559 selected source/configuration files |
| All analytic and adapted-source provenance checks | Passed, including the new Nagura and coprime Hensel sources |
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
`9bc65505bdf67c8d69b30c21ddf6ee6c317d277cd01103ba3d373eb450989430`.
It is SHA-256 of the UTF-8 concatenation of each sorted relative path,
a NUL byte, its SHA-256 hex digest, and a newline. The file set contains
every project Lean source, the aggregate, the three Lean verification
programs, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.
Documentation and this validation report are outside that proof-source
digest.

## Mathematical scope of this continuation

Theorems A–E and `FourPrimeEstimate` were already complete on the baseline.
This continuation preserves and audits them. Its principal additions are:

- The exact all-degree half-integral `2C` margin, including discriminant
  classification and coefficient-row applications; see
  [HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md).
- An explicit logarithmic exception budget for the full upper prime
  window, distinct from the original narrower-window numerical corollary;
  see [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md).
- The first bounded Mittag–Leffler family's original numerical cutoff,
  sharp rational irreducibility for the second, and its full group ranges
  for steps `2,3,4,6,12`; see
  [FACTORIAL_SHARP_CUTOFFS](FACTORIAL_SHARP_CUTOFFS.md).
- The complete rational Galois-frequency triple `(1,0,0)` for every
  fixed positive factorial shift, including all positive even shifts; see
  [FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md) and the
  [elementary density proof](FACTORIAL_SHIFT_DENSITY.md).
- Actual zero-mod-four discriminant-pair constraints, fixed-gap extraction,
  uniform finite square-class multiplicity bounds, arbitrary-power prime
  amplification and the resulting density-zero square-discriminant theorem;
  see [FACTORIAL_SQUARE_CLASS_FIBERS](FACTORIAL_SQUARE_CLASS_FIBERS.md).

The original numerical prime-loss onset and the general second-family
numerical group cutoff outside the five listed steps remain. An axiom audit does
not discharge a hypothesis still present in a theorem type.

## Historical evidence and remote CI

| Published revision | Source modules | Build jobs | Audited declarations / theorems / modules |
| --- | ---: | ---: | --- |
| [4cf5ce1](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/4cf5ce1c95fa563adbb2e71e6f5f6daf94216bbb) | 1,156 | 6,338 | 28,382 / 25,422 / 1,157 |
| [2f5532a](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/2f5532ac647ae81803badc7128a3deead7aec004) | 1,307 | 6,516 | 164,053 / 160,579 / 1,308 |
| [197c88e](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/197c88e55cf20addd15d7287049d66d5913f9e2c) | 1,407 | 6,636 | 165,263 / 161,689 / 1,408 |

All three historical rows had successful local builds and all three Lean
verification gates. Observed successful GitHub Actions runs include
[2f5532a](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49244759088)
and [197c88e](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/runs/49272672979).
Those remote successes belong to their stated revisions. The current
continuation's evidence above is its frozen-source local record; the
[workflow page](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)
shows the separately running remote checks.

## Reproduction and resource handling

[GitHub Actions](../.github/workflows/lean.yml) repeats source coverage,
provenance, generated-data reproduction, full build, axiom audit, statements
and examples. Exact final commands are also in the machine-readable record.

The local checks used the pinned compiler with at most two ordinary
`-j4 -M4200` compiler processes or one exclusive `-j1 -M8500` process for
large imports and certificates. Nagura's large finite reduction required
the exclusive resource setting in the Lake build. The successful final
build uses genuine Lake dependency tracking and compiler outputs; no
build traces or proof objects were synthesized. Earlier failed or
resource-limited attempts are not counted as successful gates. No external
arithmetic computation is accepted as a mathematical axiom. Completed
generated `.setup.json` compiler inputs were removed before the final run
to reclaim disk space; source files, checked objects and build traces were
retained, and Lake regenerates those inputs when needed.
