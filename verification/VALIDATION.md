# Validation record — 14 December 2026

This record separates the completed checks of the published baseline
[`4cf5ce1`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/4cf5ce1c95fa563adbb2e71e6f5f6daf94216bbb)
from the completed checks of the enlarged current continuation. Its complete
build, all-source axiom audit, statement audit and executable examples have
passed. Historical build and declaration counts are retained separately.
The [whole-manuscript scope](MANUSCRIPT_SCOPE.md) distinguishes completed
results from assertions that retain mathematical hypotheses. The revised
manuscript is not yet completely formalized.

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
| Schur exponential source | `anatoliiohorodnyk/lean-fc-proofs` at `83f95df1123bfdc7937bb7358bb65f658c30d554` |

Original licenses, source mappings, reversible adaptation patches and
hashes are retained. [NOTICE.md](NOTICE.md) identifies the sources and
distinguishes imported proofs from new project arguments.

## Completed checks of the published baseline

The baseline `4cf5ce1` added 195 source modules to the preceding
961-module project. The following numerical evidence is retained for
that published revision only.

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

This table records the checks completed for `4cf5ce1`, not the current
continuation. The earlier commit
[`2562b9c`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/2562b9c6a9311fad74edf27f4ad92cf7b010df9f)
also has a successful complete GitHub Actions run. Its former counts of
6,006 build jobs and 21,081 audited declarations describe that preceding
revision, not the 1,156-source baseline or the enlarged current library.

The all-source audit selects declarations by originating module, including
private and generated declarations and imported proofs that retain their
original namespaces. It rejects every transitive axiom except `propext`,
`Classical.choice` and `Quot.sound`; in particular, `sorryAx` is forbidden.
Declaration counts include generated infrastructure and certificates and
are not a count of distinct mathematical results.

The baseline's audited module count includes the root aggregate in
addition to its 1,156 source modules. Its complete transitive axiom set
was `[Quot.sound, Classical.choice, propext]`.

## Completed checks of the current continuation

The enlarged tree contains 1,307 project source modules, 151 more than
the published baseline. Of the new modules, 92 contain the finite twin-prime
certificates. Declaration and module counts include supporting infrastructure
and generated certificates; they are not counts of distinct mathematical results.

The complete build and all three subsequent Lean verification gates passed
on the same source contents. SHA-256 hashes of the aggregate and every project
Lean module were recorded before the final build and checked again after the
axiom, statement and executable-example audits. The last gate finished at
`2026-12-14T16:28:56.620341+08:00` (Asia/Shanghai).

| Current integration gate | Observed result |
| --- | --- |
| All 151 added Lean modules | Passed individually with the pinned Lean compiler |
| Complete `lake build`, including the combined `TaylorGalois` import | Passed: 6,516 jobs completed successfully |
| Whole-library `verification/Audit.lean` | Passed: 164,053 declarations, including 160,579 theorem declarations, in 1,308 modules |
| Full `verification/Statements.lean` | Passed, including the new unconditional endpoints and their transitive axiom lists |
| Full `verification/Examples.lean` | Passed |
| `python3 verification/check_imports.py` | Passed: all 1,307 project sources imported exactly once |
| Twin-prime source reproduction | Passed: all 92 certificate modules and the balanced coverage dispatcher reproduce for 368 blocks |
| Schur exponential provenance | Passed: ten adapted modules, reconstructed upstream bytes and Git blob, compatibility patch and Apache-2.0 license |
| Other pinned-source and arithmetic checks | Passed again; analytic, local-different, Poitou–Odlyzko, Mahler-measure, Sylvester–Schur and finite-table checks |
| Earlier generated sources | Both uniform Fourier sources and all fifteen earlier half-block sources reproduce with no Git diff |

The current all-source transitive axiom set is exactly
`[Quot.sound, Classical.choice, propext]`. The audit includes private and
generated declarations and imported proofs that retain their original
namespaces, by selecting declarations according to their originating module.
Its module count includes the root aggregate in addition to the 1,307
source modules. It rejects every other axiom, including `sorryAx`.

During verification, some existing analytic modules exceeded the selected
compiler memory cap. The first build pass also exhausted disk space while
retaining generated module setup inputs. The already-extracted compiler download and
setup inputs belonging to completed builds were removed. Lake regenerates
these inputs when necessary; source files, checked artifacts and build records
were retained, and the affected targets were rebuilt. Two compiled dependencies, the Galois model and one finite prime certificate,
also failed import-only checks after the disk-space failure. Rebuilding them
from unchanged source restored their imports and downstream proof checks.
The proof sources were unchanged by the resource corrections and artifact recovery.
The successful
final checks used up to four compiler threads per ordinary process with
memory limit `-M4200`, and one thread with the exclusive limit `-M8500`
for the affected modules and largest aggregate
checks. The recorded successful final build and audits, rather than the initial
resource-limited pass, are the evidence for the current tree.

The selected automatic, exponential, computational and half-integral endpoint
audits also passed earlier. These selected checks are supplementary; the table
above records the completed whole-library gates.

## Statement-level scope

The closed automatic endpoints now use the exact period `lcm(1,...,s)`,
prove both recurrent-state graph tests, and identify the executable
certificate matrix with the canonical limit. The rational attainable-value
converse is also proved for actual coefficient programs. The extended
computational development supplies exact group order for nonzero rational
polynomials, all three labels, and realizations below arbitrary effective
positive bounds. Its converse is over the rational base field; the
forward bounded realization uses one program for every fixed number field.

Schur's unshifted exponential sections have their exact rational
classification and discriminants, and their eventual number-field
classification and frequency formula. The signed factorial-power and
first unit-multiplier Mittag–Leffler results of the baseline remain in
place. The new full reduced half-integral binomial and zero-margin row
endpoints, positive-margin variants, examples and selected transitive-axiom
checks have passed, together with the whole-library integration gates
recorded above.

The certified random laws have unconditional rational-irreducibility
estimates. Rational irreducibility does not discharge the full random
Galois probability estimate: `FourPrimeEstimate` remains explicit in its
applications.

The remaining mathematical scope includes the unrestricted exact
positive-margin and polynomial-weight reduced half-integral refinements,
the numerical prime-loss onset, the general bounded/shifted
Mittag–Leffler assertions, and Weinbaum's fixed positive factorial
shifts of the exponential sections. Their precise boundaries are recorded in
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
audit and executable examples. The workflow also includes the Schur
exponential provenance checker and twin-prime cover source-reproduction
check. Their presence in CI specifies required gates; the current local
completion status is recorded separately above.
