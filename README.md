# Galois groups of Taylor polynomials

[![Lean](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)

Lean 4 proofs of **Theorems A–E** of Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, with further results from the **13 December 2026 revision**. Theorem B now has the uniform sharp $O(\sqrt X)$ exceptional bound.

The [December coverage report](verification/DECEMBER.md) distinguishes complete proofs from results with explicit remaining hypotheses. **Arbitrary logarithmic savings are unconditional in Lean.** The positive `N=1` and signed rational families have their complete classifications for `n ≥ k ≥ 1`. The eventual symmetric-group classifications for **all six multipliers `N ∈ {2,3,4,6,8,16}`** are proved for every positive even index, with an explicit common cutoff and unconditional totient frequencies. The multiplier-three/index-four classification is complete in every degree from two. The general-denominator polynomial-weight group theorem has the manuscript's explicit cutoff.

The **14 December continuation** closes the automatic theorem with its exact least-common-multiple period and graph criterion, the rational attainable-frequency equivalence for actual coefficient programs, the full reduced half-integral binomial group cutoff, and Schur's exponential classification with its number-field frequency formula.

The latest proof extension closes the bounded-alphabet Galois probability theorem, the measure/category conclusions, and the effective zero-frequency and oscillating continuations. The proof supplies `FourPrimeEstimate`; it is no longer an additional mathematical hypothesis. The polynomial-weight reduced cutoff is now complete in every degree, and both bounded Mittag–Leffler families have their full other-frequency-zero conclusions. For every fixed positive factorial shift, alternating containment has rational density one; every odd shift has the full symmetric frequency triple `(1,0,0)`.

The **15 December continuation** completes the exact positive-margin half-integral cutoff in every degree, including its discriminant classification. It also completes the first bounded Mittag–Leffler family at its original numerical cutoff and sharp rational irreducibility for the second family, with exact group cutoffs for steps `2,3,4,6,12`. Every fixed positive factorial shift now has the complete rational Galois-frequency triple `(1,0,0)`, including all positive even shifts. The degree-zero-modulo-four density argument is proved using the actual local discriminants, square-class multiplicity bounds and arbitrary-power quadratic-character amplification.

The entire revised manuscript is **not yet fully formalized**: the original numerical prime-loss onset and the second Mittag–Leffler family's numerical group cutoff for the remaining steps remain. A separate half-integral theorem now permits an explicit logarithmic prime-loss budget in the full upper window. The [whole-manuscript scope audit](verification/MANUSCRIPT_SCOPE.md) records the exact boundaries.

The noncyclotomic core is now proved irreducible for **every positive multiplier `N` once `n ≥ 8k`**, with a cutoff independent of `N`. The full positive section is irreducible exactly in the coprime degrees beyond this cutoff, so its irreducibility density is `φ(k)/k`. The [large-gap proof note](verification/LARGE_GAP.md) explains the coefficient-energy argument.

The [proof guide](verification/REVIEW.md) explains how the formal arguments fit together and where they differ from the paper. The [statement audit](verification/Statements.lean) exposes the hypotheses, the definitions of the conclusions and the axiom dependencies.

The [validation record](verification/VALIDATION.md) identifies the source revision and results of each recorded complete build, all-source axiom audit, statement audit and executable-example gate. Historical baseline counts are kept separately; individual target checks do not assert that a whole-project gate has passed.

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
| Arbitrary logarithmic savings for extremal excess and polylogarithm residual counts | Complete; full exceptional counts for weights $k\ge2$, with `UniformPNT` and `PolylogPrimes` proved | [UniformAP](TaylorGalois/UniformAP.lean), [LogSavingComplete](TaylorGalois/LogSavingComplete.lean) |
| Logarithm and higher polylogarithms | Eventual alternating containment, $O(\sqrt X)$ exceptional bound, even-weight eventual symmetry, and qualitative higher-weight saving complete | [LogMain](TaylorGalois/LogMain.lean), [PolylogSymmetric](TaylorGalois/PolylogSymmetric.lean) |
| Logarithmic discriminant and root-of-unity product identities | Complete, including singular cases | [PolylogResultant](TaylorGalois/PolylogResultant.lean) |
| Rational 2-adic obstruction for logarithmic odd-square degrees | Complete outside the specified dyadic interval | [PolylogTwo](TaylorGalois/PolylogTwo.lean) |
| Polynomial weights and losses of witness primes | Eventual group and sharp-count conclusions complete; exact effective scope in the report | [PrimeSupplyCorollaries](TaylorGalois/PrimeSupplyCorollaries.lean), [PrimeSupplyBudgetMain](TaylorGalois/PrimeSupplyBudgetMain.lean), [SliceMain](TaylorGalois/SliceMain.lean) |
| Polynomial-weight group theorem at the general appendix cutoff | Complete for every denominator $b\ge2$, with the $100J$ prefix term | [PrimeSupplyBudgetPolynomialTail](TaylorGalois/PrimeSupplyBudgetPolynomialTail.lean) |
| Reduced half-integral cutoff | Complete for every nonnegative margin at exactly `ceil(max(100|a|,2C,R_F))`: irreducibility, alternating containment, odd-degree symmetry and discriminant classification, in every degree | [HalfHighGroup](TaylorGalois/HalfHighGroup.lean), [HalfHighClassification](TaylorGalois/HalfHighClassification.lean), [proof](verification/HALF_HIGH_MARGIN.md) |
| Explicit logarithmic losses in the full half-integral upper window | Complete from `n≥2^80`, with `(floor(log₂(2n))+1)*card(E)≤floor(n/2000)`; distinct from the manuscript's narrower-window corollary | [HalfHighLoss](TaylorGalois/HalfHighLoss.lean), [exact scope](verification/NUMERICAL_PRIME_LOSS.md) |
| Polynomial weights at the reduced half-integral cutoff | Complete in every degree under exactly the appendix hypotheses, over every number field; irreducibility, alternating containment and odd-degree symmetry | [HalfPolynomialReduced](TaylorGalois/HalfPolynomialReduced.lean), [proof](verification/HALF_POLYNOMIAL_REDUCED.md) |
| Four-prime Fourier test | Exact optimal alphabet length $26$, positive laws and strict margins proved | [FourierKernel](TaylorGalois/FourierKernel.lean) |
| Uniform-law Fourier test for every $L\ge35$ | Complete with margin $199/200$, including the unconditional almost-sure other-frequency-zero conclusion | [FourierUniform](TaylorGalois/FourierUniform.lean), [AlphabetUniform](TaylorGalois/AlphabetUniform.lean) |
| Computable upper other-frequency endpoint, preserving any prefix | Complete for every nonempty alphabet and every characteristic-zero field | [BoundedAlphabetUpper](TaylorGalois/BoundedAlphabetUpper.lean) |
| Computable lower other-frequency endpoint | Complete for every alphabet containing 2, over every number field; the constant-2 word does not prescribe an arbitrary prefix | [AlphabetProbabilityEndpoint](TaylorGalois/AlphabetProbabilityEndpoint.lean) |
| Finite-field random-polynomial mixing and large-sieve ingredients | Actual averaged divisor discrepancy decays faster than every power through `floor(n/2)+floor(n/2000)` and at every sublinear excess `floor(n/2)+ceil(n^θ)`, `θ<1`; certified positive laws for every alphabet length at least 26 and uniform laws from 35. These estimates now feed the completed Galois probability theorem | [RandomCertifiedDiscrepancy](TaylorGalois/RandomCertifiedDiscrepancy.lean), [RandomSublinearDiscrepancy](TaylorGalois/RandomSublinearDiscrepancy.lean), [proof and scope note](verification/RANDOM_POLYNOMIALS.md) |
| Finite polynomial factor statistics and the iid bridge | Finite Brun and Euler-product bounds, distinct-factor moments, exact X-power tails and actual iid Taylor-row identities are proved. For the certified laws from 26 letters and uniform laws from 35, simultaneous four-field avoidance of unit-constant irreducibles through degree `floor(sqrt(n/96))` has probability $O(n^{-2})$ | [RandomRoughPolynomial](TaylorGalois/RandomRoughPolynomial.lean), [RandomMonicRowBridge](TaylorGalois/RandomMonicRowBridge.lean), [proof and scope note](verification/RANDOM_POLYNOMIALS.md) |
| Rational irreducibility of the actual random polynomials | Unconditional eventual reducibility bound $A n^{-1/1{,}000{,}000}$ for the uniform law from 35 letters, and a constructed positive law from 26 letters; actual iid endpoints included | [RandomIrreducibility](TaylorGalois/RandomIrreducibility.lean), [proof and scope note](verification/RANDOM_CONTINUATION.md) |
| Bounded-alphabet measure/category and effective oscillation | Complete for alphabets from 26 letters, and the uniform-law conclusion from 35: the proved `FourPrimeEstimate` removes the former probability hypothesis | [AlphabetComplete](TaylorGalois/AlphabetComplete.lean), [proof](verification/BOUNDED_ALPHABET_COMPLETE.md) |
| Galois failure for the actual random polynomials | Complete power saving with exponent `1/2048000000`; actual repeated-factor partitions and canonical Galois image | [RandomGaloisProbability](TaylorGalois/RandomGaloisProbability.lean) |
| Repeated-factor Frobenius merging | Complete cycle-partition merging for actual Galois actions, with factor multiplicity bounds and explicit finite primitivity criteria | [RandomFrobeniusMerging](TaylorGalois/RandomFrobeniusMerging.lean), [RandomGaloisCertificates](TaylorGalois/RandomGaloisCertificates.lean) |
| Rational-family irreducibility for general $N$ and inertia ingredients | Prime, prime-power and edge criteria, Swan formula, actual local/tower arithmetic and the complete six-multiplier theorem proved; arbitrary-multiplier Galois frequencies are not asserted | [TailIrreducible](TaylorGalois/TailIrreducible.lean), [TailTrinomialInertia](TaylorGalois/TailTrinomialInertia.lean), [TailDyadicObstruction](TaylorGalois/TailDyadicObstruction.lean) |
| Uniform large-gap irreducibility for all positive multipliers | Complete: the entire noncyclotomic core is irreducible for `n ≥ 8k`; the full-section irreducibility density is `φ(k)/k` for every `N,k > 0` | [TailLargeGap](TaylorGalois/TailLargeGap.lean) |
| Positive rational family $N=1$ | Complete for every $n\ge k\ge1$: group $S_n$ exactly when $\gcd(n+1,k)=1$, with unconditional frequency triple $(\varphi(k)/k,0,1-\varphi(k)/k)$ | [TailPositiveFull](TaylorGalois/TailPositiveFull.lean) |
| Multiplier $N=2$, every positive even $k$ | Complete eventual classification: group $S_n$ exactly in the coprime degrees for `n > (63+3k²)(k-1)`; unconditional totient frequency triple. Sharper prior cutoffs are retained | [TailTwoFull](TaylorGalois/TailTwoFull.lean) |
| Multiplier $N=3$, $k=4$ | Complete: every even degree $n\ge2$ has group $S_n$, every odd degree $n\ge3$ is reducible, and the frequency triple is $(1/2,0,1/2)$ | [TailThreeFourFull](TaylorGalois/TailThreeFourFull.lean) |
| Multiplier $N=11$, $k=4$ | Group $S_n$ for every even $n\ge8$ with $3\nmid n$ | [TailElevenFourSymmetric](TaylorGalois/TailElevenFourSymmetric.lean) |
| Multiplier $N=4$, every positive even $k$ | Complete eventual classification: group $S_n$ exactly in the coprime degrees for `n > (127+200k²)(k-1)`; unconditional totient frequency triple. Sharper subfamily cutoffs are retained | [TailFourFull](TaylorGalois/TailFourFull.lean) |
| Multipliers $N\in\{2,3,4,6,8,16\}$, every positive even $k$ | Complete eventual classification: group $S_n$ exactly in the coprime degrees for `n > 8k+(99999+200k²)(k-1)`; unconditional totient frequency triple | [TailSmallMultipliersComplete](TaylorGalois/TailSmallMultipliersComplete.lean), [proof note](verification/SMALL_MULTIPLIERS.md) |
| Signed rational family | Complete for every $n\ge k\ge1$: irreducibility and group $S_n$ exactly when $\gcd(n+1,k)=1$ and $(n,k)\notin\{(6,2),(6,5)\}$; unconditional totient frequency | [SchinzelFull](TaylorGalois/SchinzelFull.lean), [TailSignedFull](TaylorGalois/TailSignedFull.lean) |
| Signed rational family with $n+1=2^r$, $r\ge2$, and odd $k\le n$ | Irreducibility and full symmetric group complete | [TailSignedPowerTwo](TaylorGalois/TailSignedPowerTwo.lean), [TailSignedSymmetric](TaylorGalois/TailSignedSymmetric.lean) |
| Period-two family $(a+bX)/(1-cX^2)$, with $a,b,c\in\mathbb Q^\times$ | Complete: every section of degree at least three is other, and the frequency triple is $(0,0,1)$ | [FrequencyPeriodThree](TaylorGalois/FrequencyPeriodThree.lean), [FrequencyPeriod](TaylorGalois/FrequencyPeriod.lean) |
| Rational functions $P/(1-X^d)$ with $d\ge3$ and $\deg P=d-1$ | Complete block factorization and $\liminf o_f(N)\ge1/d$ | [FrequencyPeriodic](TaylorGalois/FrequencyPeriodic.lean) |
| Exponential sections | Schur's exact rational groups and discriminants in every stated degree; eventual irreducibility and exact groups over every number field, with frequency triple `(1/2,1/2,0)` or `(3/4,1/4,0)` according to the square class of minus one | [ExponentialRational](TaylorGalois/ExponentialRational.lean), [ExponentialFrequency](TaylorGalois/ExponentialFrequency.lean), [proof guide](verification/EXPONENTIAL_FIELD.md) |
| Signed reciprocal-factorial powers | Complete manuscript proposition, with the stronger irreducibility range $n>k\ge1$ for every choice of signs; alternating containment over $F$ at $n\ge\max(50,2k,B_F)$ and other frequency zero | [FactorialMain](TaylorGalois/FactorialMain.lean), [FactorialEventual](TaylorGalois/FactorialEventual.lean), [family scope](verification/FACTORIAL_FAMILIES.md) |
| First Mittag–Leffler family with unit multipliers | Complete for every positive step: irreducibility in every positive degree, alternating containment at $n\ge\max(50,4m,B_F)$, and other frequency zero | [FactorialMittagUnit](TaylorGalois/FactorialMittagUnit.lean), [family scope](verification/FACTORIAL_FAMILIES.md) |
| General bounded-multiplier and shifted Mittag–Leffler families | Full other-frequency-zero conclusions remain complete. The first family now has its exact `N₁` cutoff for every bound. The second has sharp rational irreducibility, no exceptions for steps at least three, and exact group cutoffs for `m∈{2,3,4,6,12}` | [FactorialSharpMain](TaylorGalois/FactorialSharpMain.lean), [FactorialResidueSteps](TaylorGalois/FactorialResidueSteps.lean), [exact scope](verification/FACTORIAL_SHARP_CUTOFFS.md) |
| Fixed factorial shifts of the exponential | Complete rational frequency triple `(1,0,0)` for every fixed positive shift, including even shifts and degrees divisible by four | [FactorialShiftGaloisComplete](TaylorGalois/FactorialShiftGaloisComplete.lean), [proof](verification/FACTORIAL_SHIFT_DENSITY.md), [exact scope](verification/FACTORIAL_SHIFT_GALOIS.md) |
| Consecutive-product square classes | Exact uniform finite multiplicity and distinct-class power bounds; at each fixed positive product length, every fixed positive square-class representative has density zero | [FactorialShiftSquareClassCount](TaylorGalois/FactorialShiftSquareClassCount.lean), [FactorialShiftSquareClassDensity](TaylorGalois/FactorialShiftSquareClassDensity.lean), [proof](verification/FACTORIAL_SQUARE_CLASS_FIBERS.md) |
| Automatic frequencies | Complete with exactly `lcm(1,...,s)`, a constructed rational limiting matrix, recurrent-state endpoint tests, and total exact decisions whose certificate matrix is the canonical limit | [AutomaticCanonicalPeriod](TaylorGalois/AutomaticCanonicalPeriod.lean), [proof guide](verification/AUTOMATIC.md) |
| Numbered coefficient programs: undecidability | Convergence and nonconvergence are nonsemidecidable for actual rational coefficient programs. Under a full-triple convergence promise, so are membership and nonmembership of the other-frequency limit in `{0,1}`. The positive-coefficient, entire, order-zero promises are retained | [EffectiveProgramCoefficients](TaylorGalois/EffectiveProgramCoefficients.lean), [program proof guide](verification/PROGRAMS.md) |
| Limit-computable attainability | Complete rational attainable-value equivalence for actual total coefficient programs, with positive entire order-zero realizations; the converse uses a verified total Galois decision for arbitrary rational polynomials | [EffectiveProgramConverse](TaylorGalois/EffectiveProgramConverse.lean), [program scope](verification/PROGRAMS.md) |
| Effective positive coefficient bounds | One actual total coefficient program realizes the prescribed limit over every fixed number field, below any positive computable real bounds in degrees at least two | [EffectiveProgramBounds](TaylorGalois/EffectiveProgramBounds.lean) |
| Attainable cluster sets and lower/upper pairs | Exact equality for scalar symmetric frequencies over the rationals with the corresponding classes for computable Boolean sets, including nonconvergent cases | [EffectiveProgramSpectrum](TaylorGalois/EffectiveProgramSpectrum.lean) |
| Exact rational Galois computation | Total verified computation of group order for nonzero rational polynomials, separability and all three labels, together with a computable transformation of coefficient-program indices into label-program indices | [ComputableGaloisClassification](TaylorGalois/ComputableGaloisClassification.lean), [EffectiveProgramLabelCompiler](TaylorGalois/EffectiveProgramLabelCompiler.lean) |

The $O(\sqrt X/(1+\log X)^B)$ statements in [LogSavingComplete](TaylorGalois/LogSavingComplete.lean) discharge the earlier `PolylogPrimes` hypothesis using the pinned [Bombieri–Vinogradov development](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac). For weight one, the residual count removes the specified principal twisted-square degrees; for every weight $k\ge2$, the saving holds for the full exceptional set. These are existential asymptotic estimates; the Siegel–Walfisz input does not give numerical starting degrees. The full bounded-alphabet conclusions are now unconditional: [RandomGaloisProbability](TaylorGalois/RandomGaloisProbability.lean) proves `FourPrimeEstimate`, and [AlphabetComplete](TaylorGalois/AlphabetComplete.lean) assembles the measure/category, effective-continuation and nonsemidecidability results. See [the coverage report](verification/DECEMBER.md) for the precise remaining scope.

## Executable results

* [`coefficientsQ`](TaylorGalois/PrescribeEffective.lean) takes a Boolean membership program and a rational approximation program for the positive bounds. A proof certifies the input. The search terminates, but the enumeration in degrees above two can be prohibitively slow.
* [`approximateDisk`](TaylorGalois/EffectiveMain.lean) returns a rational polynomial within $2^{-k}$ of the entire function throughout the closed disk of rational radius $R$.
* [`effective_interval`](TaylorGalois/EffectiveFrequency.lean) realizes the exact frequency cluster set $\{(t,0,1-t):\alpha\le t\le\beta\}$ from two rational sequences converging to the endpoints.
* [`evaluate`](TaylorGalois/CountFieldEnumerate.lean) returns a rational lower approximation with error at most $1/(N+1)$. [`vanishes`](TaylorGalois/CountFieldDecision.lean) uses the finite congruences to detect a zero constant.
* [`frequencyResult`](TaylorGalois/AutomaticUniversalDecision.lean) decides whether a finite digit system has a limiting mean, returning `some r` for its exact rational value and `none` precisely for divergence. [`endpointTests`](TaylorGalois/AutomaticEndpointDecision.lean) gives exact tests for the limits zero and one. The proofs construct the required limiting projection; it is not an input to either procedure.

* `GaloisOrderCode.summary` has a proved total computable implementation returning separability and, for nonzero inputs, the exact rational Galois-group order; zero has the explicit sentinel result `(false,0)`. Its `labels` procedure returns the symmetric, alternating and other flags. [The program guide](verification/PROGRAMS.md) explains the finite algebraic certificates and the small-degree convention.
* [`EffectiveBounds.exists_coefficient_program`](TaylorGalois/EffectiveProgramBounds.lean) supplies a standard coefficient-program index from computable Boolean data and positive real bounds given by certified dyadic rational approximations.

The [executable examples](verification/Examples.lean) include a certificate over $\mathbb Q(\sqrt2)$, two deliberately invalid inputs, sample multiplication tables, large-gap cores with and without a cyclotomic factor, and all four newly completed multiplier cases, including indices divisible by the exceptional primes. [AutomaticExamples](TaylorGalois/AutomaticExamples.lean) checks valid and invalid exact matrix certificates and computes the actual limits $1/3$ and $1/2$. Integer-polynomial examples exercise the primitive-recursive irreducibility checker on reducible, irreducible, constant, zero, nonmonic and trailing-zero inputs.

## Reproducing the checks

The project pins Lean 4.33.1, [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), and the Siegel–Walfisz dependency chain recorded in [source acknowledgements](verification/NOTICE.md). The Poitou–Odlyzko proof is vendored from a pinned FLT Project revision with its original license, exact adaptation patch, and a checker that reconstructs every upstream source hash. With Git, elan and Python 3.10 or later installed, run

```bash
git clone https://github.com/KhaiHoanMath/taylor-polynomials-lean.git
cd taylor-polynomials-lean
lake exe cache get
python3 verification/check_imports.py
python3 verification/check_analytic_sources.py
python3 verification/check_local_different.py
python3 verification/check_odlyzko.py
python3 verification/check_odlyzko_poonen.py
python3 verification/check_sylvester_schur.py
python3 verification/check_schur_exponential.py
python3 verification/check_nagura.py
python3 verification/check_shift_hensel.py
python3 verification/generate_half_twins.py --check
python3 scripts/generate_half_high_kernel_certificates.py --check
python3 verification/generate_factorial_prime_parts.py
python3 verification/generate_factorial_shifted_prime_parts.py
python3 verification/generate_uniform_witnesses.py
python3 verification/generate_half_blocks.py
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

[GitHub Actions](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules. The [source coverage check](verification/check_imports.py) ensures every project module is included in the build and audit. The [audit](verification/Audit.lean) checks the transitive axioms of all declarations originating in the project modules, including private and generated declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of conditional results are visible in their types. The [Python checks](verification/check_tables.py) are independent of the Lean proofs and use only the standard library. CI also reproduces the [uniform Fourier witnesses](verification/generate_uniform_witnesses.py) and [half-integral prime certificates](verification/generate_half_blocks.py) byte for byte, and verifies the [twin-prime cover sources](verification/generate_half_twins.py); their mathematical validity is separately proved by kernel reduction in Lean.

## Related developments

The project follows the author's [binomial power sums](https://github.com/KhaiHoanMath/binomial-power-sums), [generalized Laguerre](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials), and [Jacobi](https://github.com/KhaiHoanMath/arithmetic-of-jacobi-polynomials) repositories. See [source acknowledgements](verification/NOTICE.md) for the adapted proofs.
