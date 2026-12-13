# Validation record — 13 December 2026

All local checks below passed for this continuation. The
[coverage report](DECEMBER.md) records the exact mathematical scope and the
work still remaining. The complete revised manuscript is not yet fully
formalized.

## Pinned environment

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Siegel–Walfisz development | `BombieriVinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| Local-different source | `tianyipeng/fermats-last-theorem` at `9e5f05a13048588eeef806e16f4cb2161801bc8a` |
| Poitou–Odlyzko proof source | `ImperialCollegeLondon/FLT` at `01370b013e55c83f1994af814cd31cb8fb2ef653` |

The remaining analytic revisions and licenses are recorded in
[NOTICE.md](NOTICE.md), the provenance manifests, and the Lake manifest.

## Results

| Check | Result |
| --- | --- |
| `python3 verification/check_imports.py` | All 961 project source modules imported exactly once |
| `python3 verification/check_analytic_sources.py` | 753 analytic source files and four pinned repository revisions verified |
| `python3 verification/check_local_different.py` | Eight adapted source files and their attribution records verified |
| `python3 verification/check_odlyzko.py` | All 208 imported source files, reconstructed upstream hashes, patch and license verified |
| `lake build` | Passed; 6,006 build jobs |
| `lake env lean verification/Audit.lean` | Passed; 21,081 declarations, including 18,486 theorem declarations, in 962 modules |
| `lake env lean verification/Statements.lean` | Passed |
| `lake env lean verification/Examples.lean` | Passed |
| `python3 verification/check_tables.py` | Passed |
| `python3 verification/generate_uniform_witnesses.py` | Both generated Fourier sources reproduced byte for byte |
| `python3 verification/generate_half_blocks.py` | All 15 generated half-integral certificate sources reproduced byte for byte |
| `git diff --check HEAD` | Passed |

The audit includes the root aggregate in addition to the 961 source
modules beneath `TaylorGalois/`. Counts include private and generated
declarations and finite certificates; they do not count distinct mathematical
results. Declaration selection is by source module, including the imported
Poitou–Odlyzko modules with their original mathematical namespaces.

The complete transitive axiom set was:

```text
[Quot.sound, Classical.choice, propext]
```

The audit rejects every other axiom, including `sorryAx`. It does not remove
hypotheses from a theorem's type; the statement audit displays the actual
assumptions of both unconditional and conditional results.

## Completed proof scope

`UniformPNT`, `PolylogPrimes`, the generic signed irreducibility criterion,
the positive-`N=1` and signed frequency formulas, and uniform large-gap
irreducibility for every positive multiplier retain no unproved analytic,
irreducibility or Galois-group input.

This update completes the symmetric-group classification for every multiplier
in `{2,3,4,6,8,16}` and every positive even index, with the sufficient cutoff
`n > 8*k+(99999+200*k²)*(k-1)` and unconditional totient frequencies.
The sharper existing multiplier-two and multiplier-four cutoffs, the complete
multiplier-three/index-four classification, and the stated multiplier-eleven
result remain available. See [SMALL_MULTIPLIERS.md](SMALL_MULTIPLIERS.md).

The actual averaged divisor discrepancy decays faster than every power through
`floor(n/2)+floor(n/2000)` and at every cutoff `floor(n/2)+ceil(n^θ)` with
real `θ<1`. One certified positive law works for every such exponent and every
decay power on each alphabet of at least 26 letters; the uniform law works
from 35. The finite polynomial sieve, Euler-product bounds, distinct-factor
moments, rational-factor reductions, X-adic tails and the exact iid/Taylor
probability bridge are included in the build and audit. For the same certified laws, simultaneous four-field avoidance of unit-constant
irreducibles through degree `floor(sqrt(n/96))` has a proved inverse-square
probability bound. Their precise scope
is recorded in [RANDOM_POLYNOMIALS.md](RANDOM_POLYNOMIALS.md).

The period-two classification for `(a+bX)/(1-cX²)` with nonzero rational
parameters `a,b,c` is proved from degree three. For periodic
rational series `P/(1-X^d)` with `d ≥ 3` and `deg P = d-1`, the complete-block
factorization and `liminf o_f(N) ≥ 1/d` are also proved.

`FourPrimeEstimate` remains an explicit mathematical hypothesis of the full
bounded-alphabet measure, category and effective-oscillation conclusions.
The reduced half-integral threshold is proved through degree 1,036,784;
its infinite range and the explicit onset of the numerical-loss theorem
remain unfinished. The general-denominator polynomial-weight threshold
with the manuscript's `100J` prefix term is already proved.

The additional factorial-family propositions, exponential applications,
automatic-sequence limit construction and numbered-program computability
boundaries are recorded in [MANUSCRIPT_SCOPE.md](MANUSCRIPT_SCOPE.md).
They are not counted as completed by this validation record.

## Source attribution and proof replay

The prime-three local-different proof is an attributed compatibility port.
The prime-five and arbitrary-prime versions are separately checked adaptations;
they are not upstream theorems silently reused at different primes. The
arbitrary-prime parameter record contains only a prime and its primality proof,
and the public theorem constructs it. See
[local_different/PRIME_ADAPTATION.md](local_different/PRIME_ADAPTATION.md).

The 208-module analytic import closure was rebuilt under this project's exact
Lean and Mathlib versions. Its adaptation changes the import prefix and
supplies explicit arguments in one trace-pairing call. The source checker
reverses those changes and reproduces every recorded upstream source hash.
The original copyright headers and license are preserved. See
[odlyzko/SOURCE.md](odlyzko/SOURCE.md).

The public numerical discriminant bound and the assembled six-multiplier
classification retain no analytic discriminant-bound assumption. The entire
supporting proof slice and the project assembly are included in the audit.
The local complete build was serialized and used a 7,500 MB Lean allocation
limit. The build retains inherited style and deprecation warnings from pinned
and adapted sources, plus a harmless unused section instance in a finite-sieve
module; no warning represents an admitted proof.

The earlier analytic update
[`e0a3afd`](https://github.com/KhaiHoanMath/taylor-polynomials-lean/commit/e0a3afd6cffef72faffd990d05fa6252342911b6)
also ran `lake env leanchecker --fresh -v TaylorGalois.LogSavingComplete`
with result `CHECKS COMPLETE`. That Siegel–Walfisz proof closure and its pins
are unchanged. The new Poitou–Odlyzko sources are covered by this update's
complete source rebuild and axiom audit.

## Examples and independent arithmetic

The new checked examples give full symmetric groups for
`(N,k,n)=(3,12,1500000)`, `(6,14,1900000)`, `(8,6,600000)` and
`(16,34,11000000)`, and reject the noncoprime degree `(6,14,1900001)`.
They exercise the dyadic, coefficient-prime-three and general-prime branches.
The earlier examples for the signed exceptions, large-gap cores, sharper
cutoffs, Fourier laws, multiplication tables and invalid inputs also pass.

The uniform Fourier and half-integral generators only propose finite data;
Lean checks their arithmetic and primality certificates by kernel reduction.
The half-integral extension contains 73 degree blocks, 10,540 smooth-difference
prime pairs and 2,708 short-window prime entries. The independent Python
checks verify the existing cycle witnesses, quotient tests, squarefree
reductions, exact discriminants and factorization types. They supplement the
Lean proofs and are not accepted as external proof certificates.

[GitHub Actions](../.github/workflows/lean.yml) repeats the source checks,
witness reproduction, full build, axiom audit, statement and example checks.
It builds the general local-different module before the full library to limit
concurrent memory use, and allows three hours for the enlarged dependency graph.
