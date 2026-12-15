# Source acknowledgements

## Finite Dusart ladder and the weighted large sieve

The finite Dusart prime-gap certificate and checker under
`TaylorGalois/DusartFinite/` adapt Joshua Pinckard's solution in
[IEANTN pull request 415](https://github.com/teorth/IEANTN/pull/415), pinned at
`76d46d717cc0b32ce3f303d683d663336e384e40`. Terence Tao's prime-gap vocabulary
is included with its original notice. The original Apache-2.0 license and
exact source attribution are retained in
[dusart_finite/SOURCE.md](dusart_finite/SOURCE.md). Only the unconditional
finite range is imported; the upstream analytic tail retains mathematical
inputs that this project does not assume.

Seven supporting modules under `TaylorGalois/SharpBrunTitchmarsh/` adapt
the weighted large-sieve development in
[facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean),
revision `2e04be24f8f987230120bb39cf7448a51cb2217a`. They retain the Meta
copyright notices, logarithm-source attribution, and complete upstream
license. [atlas_bt/SOURCE.md](atlas_bt/SOURCE.md) gives the exact mapping,
adaptation patch and source hashes. The arbitrary-real-interval translation,
Newton-index counting applications, and all-step finite Mittag–Leffler
classification are project contributions. No formalization priority is
claimed for the attributed upstream proofs.

## Original project inputs

The interval proof in [Primes.lean](../TaylorGalois/Primes.lean) uses and modifies the argument in [Mathlib.NumberTheory.Bertrand](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean), by Patrick Stevens and Bolton Bailey. The original copyright is held by Patrick Stevens, 2020. Those portions are covered by the [Apache License 2.0](Apache-2.0.txt). We modify the small-prime count, allow more exceptions above the midpoint and check new finite intervals.

The discriminant proof in [GaloisSign.lean](../TaylorGalois/GaloisSign.lean) adapts [Khai-Hoan Nguyen-Dang’s Laguerre formalization](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/blob/c363daf4b1200772b7f1cc3b0663be3fdde23c89/Laguerre/GaloisSign.lean) to an arbitrary nonzero leading coefficient.

The mathematical reference for the section numbers and finite data is Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, manuscript dated 24 October 2026 and revised 13 December 2026.

## Additional mathlib adaptations

[SekiLucas](../TaylorGalois/SekiLucas.lean) adapts the order criterion from Mathlib.NumberTheory.LucasPrimality, copyright 2020 Bolton Bailey. It checks explicit modular exponentiation certificates.

[MarksLatticeCone](../TaylorGalois/MarksLatticeCone.lean) uses portions of Mathlib.Algebra.Module.ZLattice.Covolume, copyright 2024 Xavier Roblot. [MarksLatticeMixed](../TaylorGalois/MarksLatticeMixed.lean) and [PrimeSupplyClasses](../TaylorGalois/PrimeSupplyClasses.lean) adapt the ideal-class counting identities from Mathlib.NumberTheory.NumberField.Ideal.Asymptotics, copyright 2025 Xavier Roblot. The adaptations carry quantitative errors through the lattice and ideal counts.

[TauberianWienerIkehara](../TaylorGalois/TauberianWienerIkehara.lean) is a backport of Mathlib.NumberTheory.LSeries.WienerIkehara, copyright 2026 The PrimeNumberTheoremAnd contributors. [TauberianCompact](../TaylorGalois/TauberianCompact.lean) is a backport of Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport, copyright 2026 Terence Tao. [TauberianAux](../TaylorGalois/TauberianAux.lean) includes the supporting lemmas needed for the pinned Lean and mathlib versions. The source headers record the contributors, source paths, and Git blob identifiers.

The adapted mathlib sources retain their notices and are distributed under the [Apache License 2.0](Apache-2.0.txt).


## Siegel–Walfisz dependency

[UniformAP](../TaylorGalois/UniformAP.lean) uses the proved character-form Siegel–Walfisz theorem in Jonas Whidden's [Bombieri–Vinogradov in Lean](https://github.com/kimihiro64/bombieri-vinogradov). The project is pinned to commit `7a1748306e026825ed6a5555516cc2f28989b2ac`. The imported theorem is `BombieriVinogradov.SiegelWalfisz.siegel_walfisz` in `BombieriVinogradov.Assembly.SiegelWalfisz.Main`.

The dependency chain uses the following exact revisions, all with Apache-2.0 repository licenses:

| Dependency | Revision |
| --- | --- |
| [BombieriVinogradov](https://github.com/kimihiro64/bombieri-vinogradov) | `7a1748306e026825ed6a5555516cc2f28989b2ac` |
| [PrimeNumberTheoremAnd](https://github.com/kimihiro64/PrimeNumberTheoremAnd) | `0f15a38c619298b5cd786d39a84dd4bb8997324c` |
| [Robin1984](https://github.com/kimihiro64/Robin1984) | `bfa72aec0c25c8ee29cefe4449d778ff30412bee` |
| [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) | `d9013cc08bd2b5483e837368dfa4cc7ead92a5c2` |

These are imported dependencies, not new proofs authored by this project. The local contribution is the bridge from their character sum theorem to the exact `UniformPNT` and `PolylogPrimes` statements used here, followed by the unconditional extremal and polylogarithm bounds in [LogSavingComplete](../TaylorGalois/LogSavingComplete.lean). The statement and transitive-axiom audits include this bridge. The asymptotic constants retain the usual ineffectivity of the Siegel step.

[analytic_sources.json](analytic_sources.json) records the external source files in the analytic proof import closures. [check_analytic_sources.py](check_analytic_sources.py) verifies their SHA-256 hashes and the four repository revisions; GitHub Actions runs that check before compiling the project. The common mathlib revision remains pinned separately in the Lake manifest.

## Local different bounds at arbitrary rational primes

[TailThreeLocalDifferent](../TaylorGalois/TailThreeLocalDifferent.lean) exposes a
proved local different bound from the Apache-2.0 development
[tianyipeng/fermats-last-theorem](https://github.com/tianyipeng/fermats-last-theorem),
revision `9e5f05a13048588eeef806e16f4cb2161801bc8a`. The upstream repository's
copyright notice identifies Anthropic, PBC and the contributing FLT and Mathlib
authors. The complete upstream [license](local_different/LICENSE),
[NOTICE](local_different/NOTICE), and [attribution](local_different/ATTRIBUTION.md)
are retained. [SOURCE.md](local_different/SOURCE.md) records the exact proof
slice, source hashes, compatibility changes and theorem scope.

The vendored proof includes the completion, Witt-vector, residue-generator,
derivative and trace arguments needed for the local different theorem. Its
public endpoint has no additional mathematical hypothesis. The port changes
the imports and explicit proof witnesses for this repository's pinned Mathlib;
it preserves the theorem statements. The project contribution is the modern
ramification-index wrapper, the local-to-global discriminant identity and
budget, and their application to the actual positive-section root fields.

[TailFiveLocalDifferent](../TaylorGalois/TailFiveLocalDifferent.lean) gives a
separately checked prime-five adaptation. This endpoint is a new adaptation
in this project, rather than an imported prime-five theorem. Its exact
mathematical changes, source patch, hashes and audit are recorded in
[FIVE_ADAPTATION.md](local_different/FIVE_ADAPTATION.md). The original
prime-three proof remains unchanged. Both proof slices are included in the
whole-library transitive-axiom audit and the CI source-hash check.

[TailLocalDifferent](../TaylorGalois/TailLocalDifferent.lean) extends the
argument to an arbitrary rational prime. The internal parameter record
contains only the prime and its primality proof; the public endpoint
constructs that record and has no additional mathematical assumption.
The proof includes the general prime-binomial Frobenius congruence and
primitive-element perturbation. The exact changes and source hashes are
recorded in [PRIME_ADAPTATION.md](local_different/PRIME_ADAPTATION.md).
The prime-three and prime-five versions are retained with their original
provenance. This generalization is a project adaptation, not a theorem
claimed to have appeared verbatim in the upstream source.

## Poitou--Odlyzko discriminant estimate

The complete analytic proof slice under
[TaylorGalois/Odlyzko](../TaylorGalois/Odlyzko/) is adapted from
[The FLT Project](https://github.com/ImperialCollegeLondon/FLT), revision
`01370b013e55c83f1994af814cd31cb8fb2ef653`. The 208 source modules retain
their upstream authorship and copyright notices and are distributed under
the original [Apache-2.0 license](odlyzko/LICENSE).
[The source record](odlyzko/SOURCE.md) gives the complete import closure,
the pinned toolchains, compatibility changes, and source-to-port mapping.
The CI hash check covers every source in that directory and the exact
adaptation patch.

The imported proof establishes the explicit-formula estimate used here.
The project contribution in
[TailOdlyzkoIntegral](../TaylorGalois/TailOdlyzkoIntegral.lean),
[TailOdlyzkoNumerics](../TaylorGalois/TailOdlyzkoNumerics.lean), and
[TailOdlyzko](../TaylorGalois/TailOdlyzko.lean) supplies a numerical
specialization and the degree bound needed for the positive Taylor
families. The estimate is unconditional and concerns the actual number-field
discriminant. No discriminant table or GRH statement is supplied as an axiom.

## Mathematical input kept as a hypothesis

The rational irreducibility component now has closed law statements in
[RandomIrreducibility](../TaylorGalois/RandomIrreducibility.lean): uniform
laws from 35 letters and constructed positive laws from 26 letters have
an eventual polynomial saving. The alternating-or-symmetric Galois probability
bound is now proved in [RandomGaloisProbability](../TaylorGalois/RandomGaloisProbability.lean).
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) records the complete
partition-anatomy and primitive-group proof.

[AlphabetMain](../TaylorGalois/AlphabetMain.lean) gives the reusable `FourPrimeEstimate` interface for the one-degree estimate of L. Bary-Soroker, D. Koukoulopoulos and G. Kozma, *Irreducibility of random polynomials: general measures*, Invent. Math. **233** (2023), 1041–1120, [arXiv:2007.14567](https://arxiv.org/abs/2007.14567), Theorem 8 and (2.9). The interface now has a project proof in `RandomPolynomial.fourPrimeEstimate`; [AlphabetComplete](../TaylorGalois/AlphabetComplete.lean) assembles its unconditional consequences.

[ExtremalLog](../TaylorGalois/ExtremalLog.lean) retains its earlier conditional interfaces for reuse. Their prime-supply inputs have proofs in [UniformAP](../TaylorGalois/UniformAP.lean). [AlphabetUniform](../TaylorGalois/AlphabetUniform.lean) proves the uniform-law Fourier condition, and [AlphabetComplete](../TaylorGalois/AlphabetComplete.lean) supplies the probability conclusion from the proved four-prime estimate.


## Schinzel's signed irreducibility argument

[SchinzelFull](../TaylorGalois/SchinzelFull.lean) and its supporting modules give a new Lean formalization of the coprime signed-quotient argument in A. Schinzel, *Solution d'un problème de K. Zarankiewicz sur les suites de puissances consécutives de nombres irrationnels*, Colloquium Mathematicum **9** (1962), 291–296, [doi:10.4064/cm-9-2-291-296](https://doi.org/10.4064/cm-9-2-291-296), together with the correction, **12** (1964), 289, [doi:10.4064/cm-12-2-289](https://doi.org/10.4064/cm-12-2-289). The original paper and correction were both checked. The coefficient identities in the exceptional six-term analysis are proved directly in Lean, including the sign affected by the correction.

The proof uses Thomas Browning's Mathlib criterion `Polynomial.irreducible_of_mirror` and the mirror/trinomial infrastructure, under Mathlib's Apache-2.0 license. The new contribution is the coefficient-square dichotomy, symbolic support-parity classification, exceptional sign calculation, quotient–mirror coprimality, and assembly for the actual signed Taylor sections. [TailSignedFull](../TaylorGalois/TailSignedFull.lean) combines this with the local Galois argument to prove the exact irreducibility and symmetric-group classifications and unconditional frequency formula.

## The positive large-gap argument

The `LargeGap` modules follow the reciprocal-product and coefficient-norm
method in W. Sawin, M. Shusterman and M. Stoll, *Irreducibility of
polynomials with a large gap*, Acta Arithmetica **192** (2020), 111–139,
Section 4, [doi:10.4064/aa180526-12-6](https://doi.org/10.4064/aa180526-12-6),
[arXiv:1803.10811](https://arxiv.org/abs/1803.10811). The specialized
two-unit coefficient-energy estimate, the uniform cutoff `n ≥ 8k`,
and the application to the entire noncyclotomic core are proved here.
No Schinzel or large-gap theorem is retained as an assumption. The
final irreducibility step uses Mathlib's proved
`Polynomial.irreducible_of_mirror`. [LARGE_GAP.md](LARGE_GAP.md) explains
the argument and its correspondence with the Lean modules.

## Random-polynomial Fourier and sieve ingredients

The `Random` modules give Lean proofs of finite Fourier inversion,
power-basis mixing, rational-function separation, polynomial large-sieve
bounds and four-field averaging steps, following Sections 5–6 of the
Bary-Soroker–Koukoulopoulos–Kozma paper cited above. The finite Brun sieve,
prime-polynomial Euler bounds and distinct-factor moments formalize further
ingredients corresponding to selected arguments in Sections 8–9. Exact
finite/iid identities and rational-factor reduction lemmas connect these
estimates to the actual Taylor sections. Selected additive statistics,
partition anatomy and the quantitative primitive-group theorem complete
the proof of `FourPrimeEstimate`. No theorem from that paper is supplied
as a new axiom. The group argument follows Babai's orbital-graph method;
its source and the strengthened block-count argument are described in
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md).

## Quantitative Mahler-measure input

The 57 source modules under
[TaylorGalois/OdlyzkoPoonen](../TaylorGalois/OdlyzkoPoonen/) are adapted
from [Constantin Kogler's Odlyzko–Poonen formalization](https://github.com/ckkogler/odlyzko-poonen-lean),
commit `e79540e23d591907eed55268f1ada10340d1de69`, under its retained
[BSD Zero Clause license](odlyzko_poonen/LICENSE). The exact source mapping,
compatibility patch and original/adapted hashes are recorded in
[the provenance note](odlyzko_poonen/SOURCE.md). The checker reconstructs
each original source and verifies its SHA-256 and Git blob hash.

The imported endpoint is the quantitative logarithmic Mahler gap for
monic noncyclotomic integer polynomials irreducible over the rationals.
The interval-law concentration and small-factor estimates are proved
in the new project modules. The upstream binary-law probability results
are not substituted for the probability laws of this manuscript.

## New factorial, automatic and program proofs

The eleven modules under
[TaylorGalois/SylvesterSchur](../TaylorGalois/SylvesterSchur/) are an
attributed compatibility port of
[Coder-Osman's Sylvester–Schur development](https://github.com/Coder-Osman/mathlib4/tree/33991b2bbe6c0bd192b7c789bbd0b1db33d8e456/Mathlib/NumberTheory/SylvesterSchur),
commit `33991b2bbe6c0bd192b7c789bbd0b1db33d8e456`. The retained license is
[Apache 2.0](sylvester_schur/LICENSE). The original source hashes and
reversible compatibility patch are checked by
[`check_sylvester_schur.py`](check_sylvester_schur.py); see
[the source record](sylvester_schur/SOURCE.md). The proof follows
P. Erdős, *A theorem of Sylvester and Schur*, J. London Math. Soc.
**s1-9** (1934), 282–288,
[doi:10.1112/jlms/s1-9.4.282](https://doi.org/10.1112/jlms/s1-9.4.282).
The finite certificates are checked by Lean's kernel. No unproved
Sylvester–Schur theorem is introduced as an axiom.

The factorial-power modules prove the manuscript's Newton-edge and
factor-degree arguments directly. They reuse the attributed local
arithmetic, Jordan and prime-supply infrastructure already identified above.
The automatic-limit construction uses finite support relations and
contraction on the range of `I-P`; rationality follows from rational
linear algebra. The numbered-program arithmetic and certificate-search
modules use Mathlib's `Primrec`, `Partrec` and standard program numbering.
These additions introduce no new mathematical axioms.

## Schur exponential polynomials

The complete rational irreducibility and group classification is adapted
from the Formal Conjectures Authors' proof in
[anatoliiohorodnyk/lean-fc-proofs](https://github.com/anatoliiohorodnyk/lean-fc-proofs/blob/83f95df1123bfdc7937bb7358bb65f658c30d554/Proofs/T_SchurTruncatedExponential_schur_truncatedExp_galoisGroup_equiv.lean),
pinned at `83f95df1123bfdc7937bb7358bb65f658c30d554`, under Apache2.0.
The ten modules preserve the original copyright headers. The original
license, source hashes and reversible adaptation are recorded in
[schur_exponential/SOURCE.md](schur_exponential/SOURCE.md) and verified by
[check_schur_exponential.py](check_schur_exponential.py). The project adds
exact discriminant identities, equality of the actual rational root-action
image, and the complete number-field frequency formula; see
[EXPONENTIAL_FIELD.md](EXPONENTIAL_FIELD.md).

## Mertens input to the random-partition proof

[RandomNaturalSmoothMean](../TaylorGalois/RandomNaturalSmoothMean.lean) uses
`Mertens.E₃.bound'` and the finite Euler-product identity in
`PrimeNumberTheoremAnd.IEANTN.Mertens`. This is the existing dependency at
`0f15a38c619298b5cd786d39a84dd4bb8997324c`, listed above. Its proofs remain
upstream imports, with their original source and license. The selected
harmonic mass, factor-count probability bounds, orbital-graph argument,
and final Galois/frequency assembly are project proofs. The endpoint
axiom audit includes the Mertens dependency transitively.

## Nagura's explicit prime interval

`FactorialNagura.lean` adapts the complete proof contributed by
`ameghrao` to the Open Proof Network, pinned at
`0f4918bc3e35f6e7f70be8d8cc917694577b4995` in
[`thisisanameforsure/open_proof_network_graph`](https://github.com/thisisanameforsure/open_proof_network_graph).
The result gives a prime `x<p<6*x/5` for every integer `x≥25`.
The upstream source, Apache-2.0 license, notice, exact source hashes and
reversible adaptation are documented in [nagura/SOURCE.md](nagura/SOURCE.md)
and checked by [check_nagura.py](check_nagura.py).

The unused upstream context file is omitted; its separate unproved
Schoenfeld statement is not part of the imported proof or dependency
closure. The project uses Nagura's actual proof and exposes its four
floor-factorial logarithm estimates. The upper-window factorial kernels,
their prime-product and residue-avoidance arguments, and the sharp
bounded-multiplier finite reductions are project proofs. All arithmetic
certificate data are checked by Lean's kernel.

## Coprime Hensel factor lifting

`FactorialShiftDiscriminantHensel.lean` adapts three proofs from Naganori
Yamaguchi's [NYLL](https://github.com/n-yamaguchi-0729/NYLL), pinned at
`62bbd45d58434d117905b0afd54fd487db8dd101`, under Apache-2.0. The adapted
proof lifts coprime monic residue factors over a Henselian local ring.
The upstream author and assistance credit, original license, exact
source hashes, and reversible compatibility patch are retained in
[shift_hensel/SOURCE.md](shift_hensel/SOURCE.md) and checked by
[check_shift_hensel.py](check_shift_hensel.py). The factorial-section
specialization and discriminant calculations are project proofs.
