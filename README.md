# Galois groups of Taylor polynomials

[![Lean](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)

Lean 4 proofs of **Theorems A–E** of Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, with further results from the **13 December 2026 revision**. Theorem B now has the uniform sharp $O(\sqrt X)$ exceptional bound.

The [December coverage report](verification/DECEMBER.md) distinguishes complete proofs from results with explicit remaining hypotheses. The entire revised manuscript is **not yet fully formalized**: the quantitative logarithmic saving, the random-polynomial input for the full bounded-alphabet theorem, and parts of the rational-family Galois classification remain open in Lean.

The [proof guide](verification/REVIEW.md) explains how the formal arguments fit together and where they differ from the paper. The [statement audit](verification/Statements.lean) exposes the hypotheses, the definitions of the conclusions and the axiom dependencies.

The [validation record](verification/VALIDATION.md) reports the successful full build, all-source axiom audit, executable examples and independent arithmetic checks for this update.

## Main results

All five declarations are in the `TaylorGalois` namespace. Each link opens the module containing the assembled proof.

| Theorem | Lean declaration | Conclusion |
| --- | --- | --- |
| A | [`Prescription.theorem_A`](TaylorGalois/PrescribeMain.lean) | Prescribed symmetric and pointed groups, negative simple zeros, order zero, full symmetric groups of proper segments, total reality and joint linear disjointness |
| B | [`Reciprocal.theorem_B_sharp`](TaylorGalois/SieveSharpMain.lean) | Irreducibility and alternating containment at the explicit threshold, symmetry in odd degree, uniform $O(\sqrt X)$ exceptional count and limiting frequencies |
| C | [`Binomial.CountField.theorem_C`](TaylorGalois/BinomialMain.lean) | Binomial Galois classification, $c_{s,F}\sqrt X+O(1)$ exceptional count, positivity and vanishing criteria and frequency triple |
| D | [`Central.theorem_D`](TaylorGalois/MarksNatural.lean) | Central-binomial groups in every positive degree, the number-field statement, and the irreducible-reduction criterion with relative natural density $1/n$ |
| E | [`Catalan.theorem_E`](TaylorGalois/CatFrobMain.lean) | Symmetric groups for Catalan sections over the rationals and over number fields at the ramification cutoff, and the frequency triple |

## Reading the statements

The groups act on the roots in a splitting field or an algebraic closure. [Letters](TaylorGalois/Letters.lean) transports each action to `Fin n`, including the point stabilizer in A. The symbol $\top$ denotes the full permutation group. Alternating containment and exact equality are separate conclusions. The [threshold module](TaylorGalois/PrimeSupplyThreshold.lean) uses the least positive bound above which every rational prime is unramified, so $R_{\mathbb Q}=1$.

* **A.** The construction realizes each required transposition independently. The [effective construction](TaylorGalois/EffectiveMain.lean) produces exact rational coefficients and certifies uniform approximation on closed disks. [PrescribeFrequency](TaylorGalois/PrescribeFrequency.lean) derives the frequency consequences after base change.
* **B.** The [weighted sieve](TaylorGalois/SieveWeightedMoment.lean) and [small-class estimate](TaylorGalois/SieveSmall.lean) remove the logarithmic loss from the earlier cubic argument. [`theorem_B_sharp`](TaylorGalois/SieveSharpMain.lean) proves the integer and real-cutoff bounds with the constant quantified before the entire multiplier array. [WeightedClassBound](TaylorGalois/WeightedClassBound.lean) also proves the character-test lemma with a $19/20$ success proportion. The explicit threshold uses $\exp(\max(60,Q/5))$.
* **C.** The [coefficient identity](TaylorGalois/BinomialSeries.lean) identifies the sections of $(1-X)^{-s}$. From a multiplication table of an integral basis, [the evaluator](TaylorGalois/CountFieldEnumerate.lean) computes the signed square classes and approximates $c_{s,F}$ with certified error. [A separate test](TaylorGalois/CountFieldDecision.lean) decides eventual symmetry exactly.
* **D.** The [group calculation](TaylorGalois/InertiaAll.lean) covers the full degree range. In nonexceptional degrees the density proof uses [fixed-coset counts](TaylorGalois/MarksField.lean) and a [prime ideal theorem](TaylorGalois/TauberianPrimeIdeal.lean). The [Dirichlet density](TaylorGalois/MarksDirichlet.lean) is also proved.
* **E.** [Catalan irreducibility](TaylorGalois/Seki.lean) and the [large-block exclusion](TaylorGalois/CatTraceGlobal.lean) are both proved in the project.

## Further results in the December revision

| Result | Formal status | Main module |
| --- | --- | --- |
| Sharp reciprocal exceptional count, uniform over arrays | Complete | [SieveSharpMain](TaylorGalois/SieveSharpMain.lean) |
| Weighted quadratic tests with a $19/20$ success proportion | Complete in the finite prime-set formulation | [WeightedClassBound](TaylorGalois/WeightedClassBound.lean) |
| Extremal leading constant and attainment by binomial sections | Complete in the stated same-field cases; uniform $o(\sqrt X)$ comparison | [ExtremalConclusions](TaylorGalois/ExtremalConclusions.lean) |
| Comparison after at most a quadratic extension | Complete for the uniform $o(\sqrt X)$ comparison | [ExtremalConclusions](TaylorGalois/ExtremalConclusions.lean) |
| Logarithm and higher polylogarithms | Eventual alternating containment, $O(\sqrt X)$ exceptional bound, even-weight eventual symmetry, and qualitative higher-weight saving complete | [LogMain](TaylorGalois/LogMain.lean), [PolylogSymmetric](TaylorGalois/PolylogSymmetric.lean) |
| Logarithmic discriminant and root-of-unity product identities | Complete, including singular cases | [PolylogResultant](TaylorGalois/PolylogResultant.lean) |
| Rational 2-adic obstruction for logarithmic odd-square degrees | Complete outside the specified dyadic interval | [PolylogTwo](TaylorGalois/PolylogTwo.lean) |
| Polynomial weights and losses of witness primes | Eventual group and sharp-count conclusions complete; exact effective scope in the report | [PrimeSupplyCorollaries](TaylorGalois/PrimeSupplyCorollaries.lean), [PrimeSupplyBudgetMain](TaylorGalois/PrimeSupplyBudgetMain.lean), [SliceMain](TaylorGalois/SliceMain.lean) |
| Four-prime Fourier test | Exact optimal alphabet length $26$, positive laws and strict margins proved | [FourierKernel](TaylorGalois/FourierKernel.lean) |
| Computable upper other-frequency endpoint, preserving any prefix | Complete for every nonempty alphabet and every characteristic-zero field | [BoundedAlphabetUpper](TaylorGalois/BoundedAlphabetUpper.lean) |
| Rational-family irreducibility and inertia ingredients | Prime and prime-power criteria, specified examples, Swan formula, orbit fields, inertia transpositions, and 2-adic field-discriminant obstruction proved | [TailIrreducible](TaylorGalois/TailIrreducible.lean), [TailTrinomialInertia](TaylorGalois/TailTrinomialInertia.lean), [TailMinkowskiQuadratic](TaylorGalois/TailMinkowskiQuadratic.lean) |

The stronger $O(\sqrt X/(1+\log X)^B)$ comparisons in [ExtremalLog](TaylorGalois/ExtremalLog.lean) and [LogSaving](TaylorGalois/LogSaving.lean) still assume `PolylogPrimes`. The full measure/category bounded-alphabet conclusions in [AlphabetMain](TaylorGalois/AlphabetMain.lean) still assume `FourPrimeEstimate`. These are explicit mathematical hypotheses, not project axioms. See [the coverage report](verification/DECEMBER.md) for their definitions and the remaining rational-family and threshold work.

## Executable results

* [`coefficientsQ`](TaylorGalois/PrescribeEffective.lean) takes a Boolean membership program and a rational approximation program for the positive bounds. A proof certifies the input. The search terminates, but the enumeration in degrees above two can be prohibitively slow.
* [`approximateDisk`](TaylorGalois/EffectiveMain.lean) returns a rational polynomial within $2^{-k}$ of the entire function throughout the closed disk of rational radius $R$.
* [`effective_interval`](TaylorGalois/EffectiveFrequency.lean) realizes the exact frequency cluster set $\{(t,0,1-t):\alpha\le t\le\beta\}$ from two rational sequences converging to the endpoints.
* [`evaluate`](TaylorGalois/CountFieldEnumerate.lean) returns a rational lower approximation with error at most $1/(N+1)$. [`vanishes`](TaylorGalois/CountFieldDecision.lean) uses the finite congruences to detect a zero constant.

The [executable examples](verification/Examples.lean) include a certificate over $\mathbb Q(\sqrt2)$, two deliberately invalid inputs, and sample multiplication tables.

## Reproducing the checks

The project pins Lean 4.33.1 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With Git, elan and Python 3.10 or later installed, run

```bash
git clone https://github.com/KhaiHoanMath/taylor-polynomials-lean.git
cd taylor-polynomials-lean
lake exe cache get
python3 verification/check_imports.py
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

[GitHub Actions](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules. The [source coverage check](verification/check_imports.py) ensures every project module is included in the build and audit. The [audit](verification/Audit.lean) checks the transitive axioms of all declarations originating in the project modules, including private and generated declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of conditional results are visible in their types. The [Python checks](verification/check_tables.py) are independent of the Lean proofs and use only the standard library.

## Related developments

The project follows the author's [binomial power sums](https://github.com/KhaiHoanMath/binomial-power-sums), [generalized Laguerre](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials), and [Jacobi](https://github.com/KhaiHoanMath/arithmetic-of-jacobi-polynomials) repositories. See [source acknowledgements](verification/NOTICE.md) for the adapted proofs.
