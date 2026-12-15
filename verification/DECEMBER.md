# Formalization of the 13 December 2026 revision

This report maps the additional results in Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, to their Lean statements. It supplements the [main proof guide](REVIEW.md). The reference revision is the author's manuscript dated 13 December 2026; labels below refer to its LaTeX labels, since proposition numbers can change with the exposition.

**The sharp exceptional bound in Theorem B, arbitrary logarithmic savings, and the full bounded-alphabet probability theorem are proved. The whole revised manuscript is not yet fully formalized.** The six-multiplier symmetric-group classification is complete for every positive even index. The positive `N=1` and signed rational families have their complete classifications for `n ≥ k ≥ 1`, including the generic Schinzel argument. Both the general and reduced half-integral polynomial-weight appendix cutoffs are proved in every degree. The exact remaining assertions are listed in [MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md).

The 14 December continuation adds unconditional rational irreducibility for
the certified random-polynomial laws, infinite half-integral irreducibility,
signed reciprocal-factorial-power results, constructed rational automatic
limits and exact decisions, and a numbered-program computability development.
The [whole-manuscript scope audit](MANUSCRIPT_SCOPE.md) records the exact
remaining arithmetic, Galois-probability and encoding boundaries.

The 15 December continuation proves the coefficient-two interval sieve and
the complete numerical prime-loss deduction from two explicit progression
theta bounds, including their domain check, every upper loss, short cycles,
block avoidance and the actual Galois group. The theta bounds themselves
remain unproved. It also proves the second Mittag–Leffler family's original
group cutoff in degrees below 220,014,742 for every step `m≥3` and for
`m=2` outside the manuscript's exceptional set, with the stated row
hypotheses. The unbounded Dusart tail remains
outside the already complete steps `2,3,4,6,12`. See
[NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md) and
[FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md).

## Verification and scope

Every source module under `TaylorGalois/` is imported by [TaylorGalois.lean](../TaylorGalois.lean). [check_imports.py](check_imports.py) enforces this before the build, preventing unimported draft files from escaping the audit. [Audit.lean](Audit.lean) checks transitive axioms for every project declaration, including private and generated declarations. It allows only `propext`, `Classical.choice`, and `Quot.sound`.

An axiom audit does not remove hypotheses from a theorem's type. [Statements.lean](Statements.lean) therefore prints both the unconditional conclusions and reusable conditional interfaces. `UniformPNT` and `PolylogPrimes` have proofs in [UniformAP](../TaylorGalois/UniformAP.lean), and `FourPrimeEstimate` now has a proof in [RandomGaloisProbability](../TaylorGalois/RandomGaloisProbability.lean). The generic `TailFrequencies` interface retains an eventual-symmetry argument, discharged for all six stated multipliers and every positive even index. These interfaces are not introduced as axioms.

The project keeps its pinned Lean 4.33.1 and mathlib revision. The existing five main results and their executable constructions remain available. `Reciprocal.theorem_B` retains its earlier interface; `Reciprocal.theorem_B_sharp` supplies the new sharp count.

## 1. Theorem B and weighted quadratic tests

### Completed statements

[`Reciprocal.theorem_B_sharp`](../TaylorGalois/SieveSharpMain.lean) proves, for the parameter and field hypotheses in Theorem B:

- irreducibility and alternating containment at the specified threshold;
- symmetry in odd degrees in that range;
- a uniform integer-cutoff bound and a uniform real-cutoff bound of order `sqrt X`;
- convergence of the three frequencies to `(1,0,0)`.

The implied constant is chosen **before the entire triangular array of multipliers**. This is stronger than proving a separate bound for each fixed array. The real statement holds for every nonnegative cutoff, with the finite initial range absorbed into the constant.

The explicit threshold in [PrimeSupplyThreshold](../TaylorGalois/PrimeSupplyThreshold.lean) now uses

$$
\left\lceil\max\left\{
 e^{\max(60,Q/5)},
 100\max(3,|a|,b,C+1,R_F)
\right\}\right\rceil,
\qquad Q=\operatorname{lcm}(b\operatorname{rad}(b),6).
$$

The lemma `six_mul_dvd_modulus` proves `6*b ∣ Q`, including the cases where 2 or 3 already divides the denominator. This supports the improved threshold without changing the ramification-bound convention.

### The character-test lemma

[`Sieve.quadratic_tests`](../TaylorGalois/WeightedClassBound.lean) gives a finite prime-set form of manuscript label `lem:quadratic-tests`. For fixed natural constants `A,B,K`, sufficiently large `n`, primes

$$
n<p\le Bn,
\qquad n\le K(1+\lfloor\log_2 n\rfloor)|P|,
$$

and signed squarefree classes `D` with `|d| ≤ A*n`, it assumes only

$$
19|P|\le20\#\{p\in P:\chi_d(p)=1\}
\quad(d\in D).
$$

It proves both

$$
|D|\le H(1+\lfloor\log_2 n\rfloor)^3,
\qquad
\sum_{d\in D}|d|^{-1/2}\le C.
$$

The constants precede both `P` and `D`; the failed tests can occur at different primes for different classes. `weighted_classes_bias` proves the weighted conclusion under the weaker mean-character hypothesis used internally.

The formal proof differs from the manuscript's Brun–Titchmarsh argument. [SieveWeightedMoment](../TaylorGalois/SieveWeightedMoment.lean) uses a squared divisor weight and a harmonic mass. [SieveSmall](../TaylorGalois/SieveSmall.lean) then bounds the number of classes of size at most `(1+log₂ n)^6` by a constant. The cubic count controls the remaining classes, each having weight at most `(1+log₂ n)^(-3)`. [SieveSharpLocal](../TaylorGalois/SieveSharpLocal.lean) counts the corresponding quadratic parametrizations and [CountFieldSieveGlobal](../TaylorGalois/CountFieldSieveGlobal.lean) sums the windows. No unproved analytic estimate is an input to this sharp-count proof.

## 2. Extremal comparison and the six denominators

[`HalfUnits.closure_eq_top_iff`](../TaylorGalois/HalfUnits.lean) classifies generation by the reduced residues in the lower half for every modulus `q ≥ 3`. The exceptional moduli are exactly

$$
3,4,6,8,12,20,24.
$$

[ExtremalTable](../TaylorGalois/ExtremalTable.lean) translates these into the six denominator cases of `cor:extremal-binomial`:

| Denominator | Possible second signed squarefree class |
| ---: | ---: |
| 2 | -1 |
| 3 | -3 |
| 4 | -2 |
| 6 | -1 |
| 10 | -5 |
| 12 | -6 |

The extra class also requires the indicated residue to lie in the lower half. The arithmetic obstruction over fields without quadratic subfields is proved, including the modulo-eight exclusion for the possible class -1.

[`Extremal.same_field_conclusions`](../TaylorGalois/ExtremalConclusions.lean) discharges the internal comparison-field condition whenever either the field has no quadratic subfield or the denominator lies outside `{2,3,4,6,10,12}`. It proves:

1. an excess comparison `o(sqrt X)`, uniformly over all admissible arrays;
2. the exact greatest limiting upper coefficient `c_{s,F}`;
3. admissibility of the signed binomial multiplier array;
4. convergence for that array to `c_{s,F}`, hence attainment of the maximum.

The rational and odd-degree cases are also available. The no-quadratic-subfield statement includes even-degree fields with that property.

`exists_comparison_extension` constructs a comparison field inside an algebraic closure with degree at most two over the original field. `comparison_at_most_quadratic` proves the uniform qualitative comparison for that field. The extension is on the **binomial side only**.

### Arbitrary logarithmic savings

[UniformAP](../TaylorGalois/UniformAP.lean) proves `uniformPNT : UniformPNT` and `polylogPrimes : PolylogPrimes b C` for every `b ≥ 2` and real `C`. The proof imports the character-form Siegel–Walfisz theorem from the pinned [Bombieri–Vinogradov development](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac), applies finite character orthogonality, removes higher prime powers, and controls the principal term using the ordinary prime number theorem. The modulus and reduced residue are quantified after the common threshold.

[LogSavingComplete](../TaylorGalois/LogSavingComplete.lean) proves, for every real `B`, the bound

$$
\#\operatorname{excess}_{F,E}(X;u)\le C_B\frac{\sqrt X}{(1+\log X)^B}
$$

eventually, with the constant and threshold chosen before the entire admissible array `u`. `comparison_log_unconditional` retains only the intended algebraic `ComparisonField` condition. `same_field_log_unconditional` discharges that condition in the same-field cases above. `comparison_log_at_most_quadratic` chooses one extension of relative degree at most two before every exponent `B`.

These are unconditional existential asymptotics. The Siegel–Walfisz argument includes the ineffective Siegel step; it does not supply numerical constants or starting degrees.

## 3. Logarithm and higher polylogarithms

The polynomial is

$$
L_{c,k,n}(X)=c+\sum_{j=1}^n\frac{X^j}{j^k},
\qquad c\in\mathbb Q^\times,
\quad k\ge1.
$$

The following are unconditional formal results over every fixed number field:

| Conclusion | Declaration |
| --- | --- |
| Eventual irreducibility and alternating containment | `Polylog.eventually_alternating` |
| Eventual symmetry when the weight or the degree is even | `Polylog.eventually_symmetric` |
| Bounded number of exceptional degrees for every positive even weight | `Polylog.even_weight_count` |
| `O(sqrt X)` exceptions for every positive weight | `Polylog.sqrt_count_real` |
| Frequency triple `(1,0,0)` | `Polylog.density_one` |
| `o(sqrt X)` exceptions for weights at least two | `Polylog.higher_limit` |
| Qualitative residual saving at weight one | `Polylog.residual_limit` |

At weight one, the residual count excludes degrees `n = |delta|*u^2`, where `delta` ranges over the signed squarefree rational square classes that become squares in the field. These are the `Principal` degrees in [LogTests](../TaylorGalois/LogTests.lean).

The sources connect the Newton slopes and local discriminant computations to the actual splitting-field permutation image. They do not replace the Galois conclusion by a numerical proxy. See [PolylogAlternating](../TaylorGalois/PolylogAlternating.lean), [PolylogSymmetric](../TaylorGalois/PolylogSymmetric.lean), and [LogMain](../TaylorGalois/LogMain.lean).

### Differential, resultant and discriminant identities

[PolylogResultant](../TaylorGalois/PolylogResultant.lean) proves

$$
X L'_{c,k+1,n}=L_{c,k,n}-c,
\qquad
(X-1)L'_{c,1,n}=X^n-1.
$$

For every `c ≠ 0`, `n ≥ 1`, it also proves

$$
\operatorname{Disc}(L_{c,1,n})
=(-1)^{n(n-1)/2}n
\prod_{\substack{\zeta^n=1\\\zeta\ne1}}L_{c,1,n}(\zeta).
$$

The last identity is valid in any characteristic-zero field containing a primitive `n`th root of unity. Its formal product uses the `nthRoots` multiset with the root 1 erased. The division-free form is

$$
(-1)^{n(n-1)/2}n\operatorname{Res}(X^n-1,L_{c,1,n})
=L_{c,1,n}(1)\operatorname{Disc}(L_{c,1,n}).
$$

No nonvanishing hypothesis at 1 is imposed; singular cases are included.

### The rational 2-adic obstruction

[PolylogTwo](../TaylorGalois/PolylogTwo.lean) proves the obstruction for `L 1 1 n`, including alternating containment in every degree `n > 1` with `n ≡ 1 mod 8`. With `J=2^{floor(log₂ n)}`, symmetry follows outside

$$
3J<2n\quad\text{and}\quad4n<7J.
$$

`odd_square_symmetric` specializes this to odd square degrees. The interval hypothesis is part of its type; it does not settle the odd squares inside that dyadic interval.

**Quantitative conclusion.** [LogSavingComplete](../TaylorGalois/LogSavingComplete.lean) discharges `PolylogPrimes 2 0`. `residual_log_unconditional` gives arbitrary logarithmic savings for every positive weight after excluding the specified weight-one twisted-square family. `higher_log_unconditional` gives the bound for the full exceptional set for every `k ≥ 2`, including odd weights. Both apply over every fixed number field and to every nonzero rational constant term. Their constants and thresholds are existential, rather than numerical.

## 4. Polynomial weights and losses of witness primes

[PrimeSupplyCorollaries](../TaylorGalois/PrimeSupplyCorollaries.lean) proves the eventual group conclusions and sharp count for polynomial weights with factorial denominators and an arbitrary finite nonzero prefix. The hypotheses include `P(-a/b) ≠ 0` and nonzero coefficients. The conclusion concerns the original Taylor sections, not merely a polynomial after discarding the prefix.

`Reciprocal.subexponential` allows the product of the distinct primes `p > n+C` at which some row multiplier is a nonunit to have logarithm `o(n)`. [PrimeSupplyBudgetMain](../TaylorGalois/PrimeSupplyBudgetMain.lean) strengthens this to one fixed positive allowance: `exists_small_loss` chooses `K=K(a,b)` before the field, margin and array, and permits an eventual product of failed witness primes at most `2^(n/K)`. `exists_fractional_loss` gives the corresponding allowance of at most `epsilon*n/log n` failed witness primes.

[SliceMain](../TaylorGalois/SliceMain.lean) proves the manuscript's numerical allowance `bn/(800*c*phi(Q)*log n)` in a selected reduced progression, together with the required congruence conditions. Its conclusion is eventual. The construction of a valid residue is also formalized.

[NumericalLossTheta](../TaylorGalois/NumericalLossTheta.lean) now proves the
full deduction at the original threshold from two displayed bounds on the
actual progression theta sums. The coefficient-two interval sieve, all
discarded-set upper bounds, the conversion to a lower packet count, the
short-cycle and block witnesses, and the number-field Galois conclusion are
proved. The sole remaining distribution input is the BMOR theta estimate;
its exact applicability domain is checked. The unconditional eventual
result above does not require that explicit estimate. See
[NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md) for the hypotheses and
[NUMERICAL_LOSS_SIEVE](NUMERICAL_LOSS_SIEVE.md) for the upper bounds.

### Effective scope

[PrimeSupplyBudgetPolynomialTail](../TaylorGalois/PrimeSupplyBudgetPolynomialTail.lean) proves `group_at_appendix_bound` over every number field `F`, for every reduced parameter `a/b` with `a ∈ ℤ`, `b ≥ 2` and `gcd(|a|,b)=1`. Let `A` be an integer polynomial of degree `d`, let `D > 0`, `J` and `r` be natural numbers, and let every rational coefficient `u_i` be nonzero. The `HasTail` hypothesis is the equality

$$
u_i=\frac{A(i)}{D(a/b+i)(i!)^r}\qquad(i\ge J).
$$

Assuming `K=b^d A(-a/b)≠0`, the conclusion is irreducibility, alternating containment, and symmetry in odd degree whenever

$$
n\ge\max\left\{
\operatorname{threshold}(F,a,b,0),\,
100J,\,100D,\,100|K|,\,
100(d+2)^2,\,100(d+1)H(A),\,100H_{\rm prefix}
\right\}.
$$

Here `H_prefix` bounds the numerator and denominator of every prefix coefficient. The tail-index argument forces witness indices to occur after the prefix, removing the earlier stronger condition `|a|+bJ ≤ n`. The theorem concerns the original Taylor section and all denominator branches. A second theorem, `group_at_tailThreshold`, gives an elementary alternative threshold based on `2^80` and `b^4`.

[HalfBlockConclusions](../TaylorGalois/HalfBlockConclusions.lean) proves the reduced half-integral cutoff

$$
n\ge\left\lceil\max\{100|a|,2C,R_F\}\right\rceil
$$

throughout **`n ≤ 1,036,784`**, for every odd numerator, every nonnegative margin `C`, and every number field, provided the nonzero row multipliers are `p`-adic units at every prime `p > n+C`. [HalfBlockBinomial](../TaylorGalois/HalfBlockBinomial.lean) proves both alternating/symmetric classification equivalences for the binomial sections throughout the same range.

The polynomial-weight theorem `group_at_half_appendix_bound_checked` also replaces the general base cutoff by `halfThreshold F a 0` in that finite range, retaining the terms `100J`, `100D`, `100|K|`, `100(d+2)^2`, `100(d+1)H(A)` and `100H_prefix`. It handles prime exclusions from the leading value and the bounds needed for the finite prefix; it does not assume that these polynomial tails satisfy the stronger prime-unit hypothesis.

The proof combines the earlier initial-range certificates with 73 geometric degree blocks and four prime residue classes modulo 12. The new block data contain 10,540 smooth-difference prime pairs, with disjoint endpoints within each block and residue collection, and 2,708 short-window prime entries. Each block supplies two irreducibility witnesses and all required inertia tests after the permitted exclusions. [generate_half_blocks.py](generate_half_blocks.py) constructs the candidate data. Lean proves the primality and all arithmetic checks by ordinary kernel reduction, including the soundness of the finite trial-divisor basis; no primality oracle or native-code axiom is used.

The new [HalfInfinitePrime](../TaylorGalois/HalfInfinitePrime.lean) removes
the upper degree bound for **irreducibility** in all three families. It also
proves the full symmetric group in every **prime degree** at the same reduced
cutoff. The elementary prime-product argument and its overlap with the finite
certificates are explained in [HALF_INFINITE.md](HALF_INFINITE.md).

[HalfReducedBinomial](../TaylorGalois/HalfReducedBinomial.lean) now proves
the complete binomial classification and zero-margin reciprocal-row group
theorem in every degree at the reduced cutoff. The 368 blocks of the
[twin-prime cover](HALF_TWIN_COVER.md) cover exactly 1,036,785 through
`2^80−1`, meeting the existing analytic range without a gap. All primality
and coverage claims are checked in the Lean kernel.

For arbitrary nonnegative margin `C`, the finite cover proves the
exact reduced cutoff in every degree below `2^80`.
[HalfHighGroup](../TaylorGalois/HalfHighGroup.lean) now proves it in
every degree, using new high-window prime-product estimates for
`n≥2^80`. The public theorem `half_group_of_reduced_threshold` retains
exactly `2C≤n`; no additional `100*ceil(C)` bound is needed. Every
weight through the degree is nonzero and a unit at each prime
`p>n+C`. [HalfHighClassification](../TaylorGalois/HalfHighClassification.lean)
adds the exact discriminant tests. [HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md)
explains the certificates, infinite-range proof and actual row examples.

[HalfCompositeGroup](../TaylorGalois/HalfCompositeGroup.lean) additionally
proves the positive-margin and polynomial-weight group conclusions in the
unbounded class where every prime divisor of the degree below 65,536 divides
the numerator. For polynomial weights, the existing elementary tail theorem
also gives every degree `n≥2^80` under the reduced appendix hypotheses;
[HalfPolynomialAnalytic](../TaylorGalois/HalfPolynomialAnalytic.lean) exposes
that direct corollary. [HalfPolynomialReduced](../TaylorGalois/HalfPolynomialReduced.lean)
now closes the former intermediate gap under exactly the appendix hypotheses:
the sharper elementary estimates start at `10^6` and overlap the finite
proof through 1,036,784. The arbitrary positive-margin row gap is now
closed as well. [HalfHighLoss](../TaylorGalois/HalfHighLoss.lean) proves
a separate explicit logarithmic prime-loss allowance in the full upper
window from `2^80`. The manuscript's narrower-window allowance has the
complete conditional deduction described above; the explicit BMOR estimate
remains necessary to make its specified onset unconditional.

## 5. Bounded positive coefficients

### Complete Fourier and upper-endpoint results

[FourierKernel](../TaylorGalois/FourierKernel.lean) proves that the least interval length supporting the specified four-prime Fourier test is exactly **26**. This is an optimality statement for that test, not a claim that every possible bounded-alphabet construction needs 26 letters. [FourierLaw](../TaylorGalois/FourierLaw.lean) supplies positive laws, the sum-one identity, and strict margins; the trigonometric and finite certificate calculations are part of the Lean proofs.

[FourierUniform](../TaylorGalois/FourierUniform.lean) proves the exact `FourierTest` for the **uniform law on every interval of length `L ≥ 35`**, with the margin `199/200`. A geometric-sum identity gives certified pointwise bounds on the 210-point grid. Integer witnesses satisfy kernel-checked squared inequalities, and every required divisor/shift sum is verified. Periodicity reduces arbitrary lengths to `35 + (L-35) % 210`, with the zero frequency handled separately. [generate_uniform_witnesses.py](generate_uniform_witnesses.py) reproduces the candidate integers; the Lean proofs independently check them.

[BoundedAlphabetUpper](../TaylorGalois/BoundedAlphabetUpper.lean) gives a new unconditional total coefficient algorithm. For every nonempty alphabet `{1,...,L}` and every finite prefix, `Alphabet.Upper.word` produces a continuation with radius one and upper other-frequency equal to one over **every characteristic-zero field**. The same word works over all these fields. At its specified stage degrees `N_r` it proves

$$
1-\frac1{r+1}<o(N_r),\qquad r<N_r.
$$

The program searches a decidable inequality involving a totient ratio and appends complementary blocks. It stops at the first stage covering the requested coefficient. It uses no Galois decision algorithm or probability hypothesis. This theorem establishes the upper endpoint, with no assertion about the lower endpoint.

### An unconditional lower endpoint and random-polynomial ingredients

[AlphabetProbabilityEndpoint](../TaylorGalois/AlphabetProbabilityEndpoint.lean)
proves that the computable constant-2 word has radius one and limiting
other-frequency zero over every number field, for every alphabet of
length at least two. Over the rationals every positive-degree row has
full symmetric group. This endpoint does not prescribe an arbitrary
finite prefix, so it does not supply the lower-density step needed in
the full category and oscillation constructions.

The new `Random` modules prove these inputs without `FourPrimeEstimate`:

- finite Fourier inversion for independent weighted sums, including exact
  joint polynomial-remainder identities over arbitrary positive integer
  moduli and their nontrivial-character discrepancy bounds;
- a strict scalar Fourier contraction for every positive normalized interval
  law with at least two letters, modulo a fixed positive integer;
- for every monic modulus polynomial with unit constant coefficient,
  error at most `β^(n/d)` in each prescribed remainder probability,
  with the same `β < 1` for all such polynomials of degree `d`;
- injection of reduced proper fractions of denominator degree `d`
  into their first `2d` reciprocal-series coefficients, and the
  corresponding finite-field polynomial large-sieve inequality;
- the actual manuscript Fourier test implies the shifted single-prime
  normalized estimate `(199/200)^(2d)`;
- four-field weighted iteration and CRT identities giving the actual normalized bound
  `210^(max(D-M,0)) * (199/200)^(2*min(D,M))` for length `n ≥ 2M`,
  where `D` is the largest of the four denominator degrees.

The main declarations are
`RandomPolynomial.positive_law_remainder_mixing`,
`RandomPolynomial.polynomial_large_sieve`,
`RandomPolynomial.fourPrime_farey_normalized`, and
`RandomPolynomial.fourPrime_farey_cutoff_long`. The last bound is
`(199/200)^(2D)` when `n ≥ 2D`. The primes are ordered together with their
denominator degrees; the theorem includes the necessary coprimalities and
product `210`. These formalize concrete Fourier and averaging ingredients
of Bary-Soroker–Koukoulopoulos–Kozma. The [random-polynomial proof note](RANDOM_POLYNOMIALS.md)
records the precise finite sum and its role in the completed Galois probability
theorem, whose `RandomPolynomial.fourPrimeEstimate` endpoint is proved in
[RandomGaloisProbability](../TaylorGalois/RandomGaloisProbability.lean).

The new modules also prove the bound for the actual summed maximum remainder
discrepancy `Δ(n;m)`. For a positive interval law and pairwise coprime prime
moduli with product `P`, one constant `0≤β<1` satisfies

$$
\Delta(n;m)\le(m+1)^rP^m\beta^{\lfloor n/m\rfloor}.
$$

For the four primes with product 210 and the actual Fourier test, the stronger
assembled estimate is, for every `2M≤n`,

$$
\Delta(n;m)\le(m+1)^8\left(
210^B\beta^{\lfloor n/B\rfloor}
+\lambda^{2\min(B,M)}
+210^{\max(m-M,0)}\lambda^{2M}\right),
\qquad\lambda=199/200.
$$

The constant β precedes all four cutoffs. The maximum over residue classes,
all monic denominators with unit constant coefficients, trivial character
coordinates, and arbitrary degree orderings are included. These are actual
probability estimates; no discrepancy estimate is retained as an assumption.

[RandomLinearDiscrepancy](../TaylorGalois/RandomLinearDiscrepancy.lean) now
proves, for every natural number `s`,

$$
n^s\Delta\!\left(n;\lfloor n/2\rfloor+\lfloor n/2000\rfloor\right)
\longrightarrow 0.
$$

It also gives a constant `K≥0` with `Δ≤K/n^s` for every `n≥1` at this
cutoff. The proof includes the exact rational inequality
`210*(199/200)^2000<1`. The certified wrappers in
[RandomCertifiedDiscrepancy](../TaylorGalois/RandomCertifiedDiscrepancy.lean)
discharge the Fourier hypothesis: a suitable positive normalized law exists
for every alphabet length `L≥26`, and the uniform law works for every `L≥35`.
These results concern actual divisor discrepancies. They now feed the
completed Galois-group probability estimate described below.

[RandomSublinearDiscrepancy](../TaylorGalois/RandomSublinearDiscrepancy.lean)
proves monotonicity in the denominator cutoff and the eventual comparison
`ceil(n^θ) ≤ floor(n/2000)` for every real `θ < 1`. Consequently, the same
rapid decay holds at `floor(n/2)+ceil(n^θ)`. For every `L ≥ 26`, one
certified positive law works for all such exponents and all decay powers;
the uniform law works for every `L ≥ 35`. This discharges the cutoff
comparison needed to apply the discrepancy estimate in the reference's
sublinear-excess range.

### Finite factor statistics and exact iid interpretation

[RandomSmallPrimeSieve](../TaylorGalois/RandomSmallPrimeSieve.lean) proves
finite Brun bounds for simultaneous small-prime avoidance. The Euler-product
and distinct-factor moment bounds are proved for the actual finite-field
polynomials, with the same integer coefficient vector in every reduction.
[RandomRoughPolynomial](../TaylorGalois/RandomRoughPolynomial.lean) combines
this sieve with the checked discrepancy estimates: for a certified positive
law on any alphabet of at least 26 letters, and for the uniform law from 35,
the probability that all four reductions avoid every monic irreducible
polynomial with nonzero constant coefficient and degree at most
`floor(sqrt(n/96))` is at most `C/n²`, for every `n ≥ 96`.

[RandomMonicRowBridge](../TaylorGalois/RandomMonicRowBridge.lean) identifies
the finite product law exactly with the iid Taylor-row model, including
coefficient reversal. Rational reducibility produces a common factor degree
in the four reductions. The exceptional factors that are powers of `X`
have exact geometric probabilities and can be removed in an explicit union
bound. The subsequent continuation now bounds the simultaneous factor-degree
events and proves rational irreducibility. The inverse-square avoidance
bound alone concerns finite-field roughness. See
[RANDOM_POLYNOMIALS.md](RANDOM_POLYNOMIALS.md) for the formulas and hypotheses.

### Unconditional rational irreducibility and repeated-factor merging

[RandomIrreducibility](../TaylorGalois/RandomIrreducibility.lean) proves
an eventual reducibility bound `A*n^(-1/1000000)` for the uniform law whenever
`L ≥ 35`, and constructs a strictly positive law with the same conclusion
whenever `L ≥ 26`. These are closed finite-law and actual iid endpoints:
they take no `FourPrimeEstimate`, small-factor or discrepancy hypothesis.

The proof adds small integer-factor control from an attributed quantitative
Mahler-measure theorem, smooth-part concentration with multiplicities, the
full finite common-degree sieve and uniform dyadic window budgets.
[RandomFrobeniusMerging](../TaylorGalois/RandomFrobeniusMerging.lean) separately
proves the full cycle-partition statement for actual reductions with repeated
factors and actual Galois permutation images. The constants, theorem names,
provenance and the preceding group-probability stage are detailed in
[RANDOM_CONTINUATION.md](RANDOM_CONTINUATION.md).

### The completed random-polynomial theorem

`RandomPolynomial.fourPrimeEstimate` now proves the one-degree probability
estimate for every positive normalized law satisfying the Fourier test.
The proof follows Bary-Soroker, Koukoulopoulos and Kozma,
[Theorem 8 and (2.9)](https://arxiv.org/pdf/2007.14567), with a fully proved
partition-anatomy argument and an elementary quantitative primitive-group
theorem. Its actual Galois-failure bound is `A*n^(-1/2048000000)`, eventually
in the degree. No extra probability or primitive-group hypothesis remains.

[AlphabetComplete](../TaylorGalois/AlphabetComplete.lean) proves the full
measure/category conclusion for `L≥26` over every fixed number field,
and the uniform-law almost-sure conclusion for `L≥35`.
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) records the six
failure events, multiplicity-aware block argument and exact theorem names.

The effective zero-frequency and full-oscillation constructions now have
unconditional correctness. Both nonsemidecidability conclusions are proved
for the displayed total program families. Transfer to an arbitrary numbering
of programs still requires its computable compiler and evaluation-correctness
specification; these coding assumptions are explicit in the transfer theorem.

The exact joint-divisor formulas are proved in
[RandomJointDivisors](../TaylorGalois/RandomJointDivisors.lean) and
[RandomJointPhases](../TaylorGalois/RandomJointPhases.lean). They retain
the dependence between reductions of the same coefficient vector.
The quotient characters are now identified with reciprocal-series fractions,
and the gcd regrouping with exact monic multiplicities is proved. The actual
bounded-degree discrepancy is assembled from these identities and the
four-prime estimates. The asymptotic optimization is checked through
`floor(n/2)+floor(n/2000)`, and monotonicity covers every sublinear excess.
The additive-statistic and partition-anatomy estimates, the factor-degree
sieve, and the quantitative primitive-group argument are now supplied.
Their assembly discharges `FourPrimeEstimate`, as described in
[BOUNDED_ALPHABET_COMPLETE.md](BOUNDED_ALPHABET_COMPLETE.md). The
constant-2 deterministic endpoint remains a separate result from the
measure and prescribed-prefix conclusions.

## 6. Rational families and the inertia argument

For `positive N k n`, the generating function is `(1+N X^k)/(1-X)`, so the terminal coefficient is `N+1`.

### Irreducibility for general terminal coefficients

- If `N+1` is prime, irreducibility is equivalent to `gcd(n+1,k)=1` for every `n ≥ k > 0`; the case `N=1` gives the positive family in `thm:powers2`.
- For `n ≥ k > 0`, the explicitly defined noncyclotomic core is irreducible under the prime-power criterion `N+1=p^e`, with `p` prime, `e > 0` and `gcd(n+1-k,e)=1`, including nontrivial `gcd(n+1,k)`.
- The general valuation criterion is proved with the original length `n+1-k` and the stated additional degree inequality.
- `h_{11,4}` is irreducible exactly in even degrees from degree 6, including the boundary sextic; `h_{3,4}` has the analogous assertion from degree 4.
- [TailIrreducibleSmallMultipliers](../TaylorGalois/TailIrreducibleSmallMultipliers.lean) proves the exact irreducibility equivalence for every `N` in `{2,3,4,6,8,16}`, every positive even `k`, and every `n ≥ k`. Its density theorem counts irreducibility and gives `phi(k)/k`.

### Uniform large-gap irreducibility for every positive multiplier

[TailLargeGap](../TaylorGalois/TailLargeGap.lean) proves
`core_irreducible_large_gap` for every `N,k > 0` and `n ≥ 8k`.
This is the complete noncyclotomic quotient by `X^gcd(k,n+1)-1`,
including noncoprime degrees. `positive_large_gap_iff` identifies
irreducibility of the full section with `gcd(k,n+1)=1` in that range,
and `positive_irreducible_density` proves the density `phi(k)/k` for
every positive multiplier.

The eight `LargeGap` modules prove a reciprocal-product rigidity
criterion specialized to `1+N*X^k` and `-(N+1)`. A completion of squares
leaves a coefficient-energy allowance of exactly two, giving a
truncation threshold `4k+1` and the final cutoff `n ≥ 8k` independent
of `N`. The [proof note](LARGE_GAP.md) gives the argument and its
relationship to Sawin–Shusterman–Stoll. No large-gap irreducibility
hypothesis is retained.

### Complete positive-family classification for `N=1`

[TailPositiveFull](../TaylorGalois/TailPositiveFull.lean) proves the exact classification for **every `n ≥ k ≥ 1`**:

$$
\operatorname{Gal}(\operatorname{positive}(1,k,n))=S_n
\quad\Longleftrightarrow\quad
\gcd(n+1,k)=1.
$$

The declarations are `positive_symmetric` and `positive_symmetric_iff`. There are no degree exceptions or remaining group hypotheses. The same coprimality condition characterizes irreducibility, so the noncoprime sections are reducible. For every fixed `k ≥ 1`, `positive_frequency_unconditional` proves

$$
(s(X),a(X),o(X))
\longrightarrow
\left(\frac{\varphi(k)}{k},0,1-\frac{\varphi(k)}{k}\right).
$$

This completes the positive `N=1` family in `thm:powers2`, including `k=1`, odd indices and even section degrees. It does not assert the analogous group classification for arbitrary terminal coefficient `N+1`.

The new arithmetic resolves the quadratic boundary left by the strict discriminant bound. [TailDyadicObstruction](../TaylorGalois/TailDyadicObstruction.lean) excludes a nontrivial orbit field when it has an unramified dyadic prime: the sole possible quadratic field is generated by a square root of `-1`, and its primes over 2 ramify. Simple roots in reduction supply the required unramified prime in the odd-index cases with `k>1`. For `k=1`, [TailTotalRamification](../TaylorGalois/TailTotalRamification.lean) obtains total ramification from an integral element of absolute norm 2 whose power at the field degree belongs to the ideal `(2)`. [TailDyadicObstructionRamified](../TaylorGalois/TailDyadicObstructionRamified.lean) shows that the quadratic boundary would force the relative different to have odd absolute norm and hence absolute ramification index at most 2. [TailFirstIndex](../TaylorGalois/TailFirstIndex.lean) applies this contradiction in higher degrees and handles the low degrees directly.

### Complete multiplier-two classification for every positive even index

[TailTwoFull](../TaylorGalois/TailTwoFull.lean) closes the previously missing
indices with `v₃(k)=1`. For every positive even `k` and

$$
n>(63+3k^2)(k-1),
$$

`positive_two_symmetric_iff_even` proves

$$
\operatorname{Gal}((h_{2,k})_n)=S_n
\quad\Longleftrightarrow\quad \gcd(n+1,k)=1.
$$

`positive_two_frequency_even` proves the unconditional frequency triple
`(φ(k)/k,0,1−φ(k)/k)` for every such fixed index. The sufficient cutoff is
explicit; it is not asserted to be minimal. The sharper earlier bounds remain:
`n>5(k−1)` when `3∤k`, and `n>4(k−1)` when `9∣k`.

The new argument works with the actual field discriminant. A prime-norm
integral root gives a prime of residue degree one and ramification index
`m=n+1−k`. If `3∣k` and the section is irreducible, then `3∤m`, so this long
factor is tame. The other local degrees sum to `k−1`.
[TailThreeLocalDifferent](../TaylorGalois/TailThreeLocalDifferent.lean) provides
a fully proved local different bound. Summing its local exponents gives

$$
v_3(\operatorname{Disc}K)\le [K:\mathbb Q]+k^2.
$$

The discriminant tower and an explicit ordinary Minkowski bound limit the
inertia orbit field to degree at most `63+3k²`. When `v₃(k)=1`, the three-element reduction
fiber at `−1` is invariant under inertia. Its cardinality is coprime to the
long orbit length; this bounds every proper normal block by `k−1` and proves
full symmetry above the stated cutoff. No Odlyzko theorem is assumed.
The [source attribution](local_different/SOURCE.md) records the adapted,
checked local-different proof and its exact upstream revision.

### Complete multiplier-four classification for every positive even index

[TailFourFull](../TaylorGalois/TailFourFull.lean) proves the full even-index
case of the manuscript's eventual multiplier-four theorem. For every positive
even `k` and

$$
n>(127+200k^2)(k-1),
$$

`positive_multiplier_four_symmetric_iff_even` gives full symmetric group
exactly when `gcd(n+1,k)=1`. The unconditional frequency triple is
`(φ(k)/k,0,1−φ(k)/k)`. The earlier sufficient cutoff `n>63(k−1)` is retained
when `5∤k` or `25∣k`; no assertion of optimality is made for the common cutoff.

The proof adapts the complete local-different argument to the prime five,
including the checked fifth-power Frobenius lifting identity. The
[adaptation record](local_different/FIVE_ADAPTATION.md) distinguishes this new
prime-five proof from the upstream prime-three result. For indices divisible by five, the actual root-field
bound is `v₅(Disc K) ≤ [K:ℚ]+k²`.

An explicit ordinary Minkowski estimate gives

$$
(101/20)^r<|\operatorname{Disc}E|\qquad(r\ge128).
$$

Together with the discriminant tower, it bounds the inertia orbit-field
degree by `127+200k²`. The root at −1 in reduction supplies an inertia-invariant
fiber of exact size `5^v₅(k)`, coprime to the long orbit length. The resulting
proper-block bound completes every positive even index, including exact
five-adic valuation one. No unproved local estimate, Odlyzko bound, or
symmetric-group classification is retained as a hypothesis.

### Complete classification for all six small multipliers

[TailSmallMultipliersComplete](../TaylorGalois/TailSmallMultipliersComplete.lean)
completes `rem:katz-small-prime-tails` for every
`N ∈ {2,3,4,6,8,16}` and every positive even `k`. The common sufficient cutoff is

$$
n>8k+(99999+200k^2)(k-1).
$$

Above this cutoff, `positive_small_multiplier_symmetric_iff_even` proves
that the group is `S_n` exactly when `gcd(k,n+1)=1`.
`positive_small_multiplier_frequency_even` gives the unconditional triple
`(φ(k)/k,0,1−φ(k)/k)`. The sharper multiplier-two and multiplier-four
cutoffs above remain available. No optimality is claimed for the common bound.

The [proof note](SMALL_MULTIPLIERS.md) records the complete assembly.
The local different bound is proved at every rational prime. The actual
prime-power root field has a long tame factor when the prime divides `k`,
leaving a bounded complementary degree and a discriminant surplus at most
`k²`. For multipliers `3` and `6`, the separate coefficient-prime estimate
is `v₃(Disc K) ≤ [K:ℚ]`. Its derivative proof handles the possible index
of the power order and does not assume monogenicity.

An invariant reduction fiber supplies the proper-block bound. For `N=3`,
the dyadic Newton edge is proved for every even index, including its odd
geometric factor. The root field is totally complex, and the proper normal
block has odd size. This proves that the actual orbit field is totally
complex as well. Its discriminant is bounded by `21^(degree+k²)`.

[TailOdlyzko](../TaylorGalois/TailOdlyzko.lean) uses the complete pinned
Poitou explicit-formula proof to show, for every totally complex number field
`E` of degree `r` and every natural number `C`,

$$
(43/2)^r<|\operatorname{Disc}E|\quad(r\ge100000),
\qquad
|\operatorname{Disc}E|\le21^{r+C}\Longrightarrow r\le99999+200C.
$$

The resulting contradiction excludes every proper normal block and gives
full symmetry. The analytic proof, numerical specialization, local bounds,
and Galois-group conclusion all have proofs. They are not hypotheses of
the final classification or frequency theorem. The imported analytic
sources, original license, exact revision and compatibility patch are
recorded in [odlyzko/SOURCE.md](odlyzko/SOURCE.md).

### Complete multiplier-three/index-four and multiplier-eleven results

The whole statement `prop:katz-three-four` is now proved. In
[TailThreeFourFull](../TaylorGalois/TailThreeFourFull.lean),
`positive_three_four_symmetric_iff` gives, for every `n ≥ 2`,

$$
\operatorname{Gal}((h_{3,4})_n)=S_n\quad\Longleftrightarrow\quad n\text{ is even}.
$$

Every odd section of degree at least three is proved reducible. The degree-two
section is identified with the third cyclotomic polynomial. The unconditional
frequency triple is `(1/2,0,1/2)`.
[TailElevenFourSymmetric](../TaylorGalois/TailElevenFourSymmetric.lean)
proves the stated `N=11, k=4` result for every even `n ≥ 8` with `3 ∤ n`.

The proof uses actual root valuations and inertia actions. The dyadic roots
split into a long odd orbit, a pair of half-order roots, and one higher-order
root. Wild inertia supplies a transposition fixing all other roots. The
checked block argument then proves symmetry in the degrees with `3 ∤ n`.

For the complementary `N=3` degrees, an explicit integral family replaces
selected powers of a root by `α^j(α−1)^2/2`. A triangular determinant calculation
and the exact polynomial-discriminant valuation prove

$$
v_2(\operatorname{Disc} K)\le n-1.
$$

This is an upper bound for the actual field discriminant. It is the inequality
needed by the orbit-field argument; the stronger equality asserted in the
manuscript's local calculation is not needed or claimed by this lemma.
The calculation covers the small degrees four and six as well.
There is no assumed discriminant, Newton-polygon, primitivity, or Galois-group
classification input in the final theorems.

### Complete signed-family classification

[TailSignedFull](../TaylorGalois/TailSignedFull.lean) proves, for **every `n ≥ k ≥ 1`**, the exact equivalences

$$
\operatorname{Gal}(\operatorname{signed}(k,n))=S_n
\quad\Longleftrightarrow\quad
\operatorname{Irreducible}(\operatorname{signed}(k,n))
\quad\Longleftrightarrow\quad
\gcd(k,n+1)=1\ \text{and}\ (n,k)\notin\{(6,2),(6,5)\}.
$$

The public declarations are `signed_irreducible_iff` and `signed_symmetric_iff`. For every fixed `k ≥ 1`, `signed_frequency_unconditional` proves the frequency triple `(phi(k)/k,0,1-phi(k)/k)` with no remaining irreducibility or Galois-group hypothesis. The linear degree is handled separately, and noncoprime degrees are rejected by the geometric divisor.

[SchinzelFull](../TaylorGalois/SchinzelFull.lean) supplies the missing generic irreducibility proof. Its standalone integer-polynomial theorem concerns the quotient `(X^A-2X^k+1)/(X-1)` for `A ≥ 3`, `0 < k < A`, and `gcd(A,k)=1`, excluding precisely `(A,k)=(7,2),(7,5)`. This is the coprime theorem needed for the signed sections; it does not assert the full arbitrary-gcd quotient theorem with denominator `X^gcd(A,k)-1`.

The proof follows Schinzel's 1962 argument and checks the 1964 correction. [SchinzelMirror](../TaylorGalois/SchinzelMirror.lean) normalizes a reciprocal-product mate so its endpoint coefficients are one and its squared coefficient sum is six. [SchinzelNormSix](../TaylorGalois/SchinzelNormSix.lean) proves that it is either another `1,-2,1` trinomial or has four interior unit coefficients. In the latter case, the parity argument in [SchinzelSupport](../TaylorGalois/SchinzelSupport.lean), [SchinzelListPolynomial](../TaylorGalois/SchinzelListPolynomial.lean), and [SchinzelHexPolynomial](../TaylorGalois/SchinzelHexPolynomial.lean) forces the support to be `{0,j,2j,3j,6j,7j}` or its reflection. [SchinzelSixTerm](../TaylorGalois/SchinzelSixTerm.lean) computes the coefficient signs directly and forces `A=7j`, `k=2j` or `5j`. Coprimality forces `j=1`.

[SchinzelCoprime](../TaylorGalois/SchinzelCoprime.lean) proves that the quotient and its mirror are relatively prime: a common root of the two numerators has both its `A`-th and `k`-th powers equal to one, hence is one, while the quotient takes the nonzero value `A-2k` at one. [SchinzelAssembly](../TaylorGalois/SchinzelAssembly.lean) cancels `X-1` and applies Mathlib's reciprocal-product irreducibility criterion. No bounded-degree search, external solver certificate, or unproved Schinzel assumption enters the theorem.

[TailSignedClassification](../TaylorGalois/TailSignedClassification.lean) supplies the group step: every irreducible signed section has full symmetric action. Its `signed_discr_bound` proves the strict dyadic discriminant bound in every coprime degree, including the cancellation case `n+1 ≡ 2 (mod 4)`. [TailSignedPowerTwo](../TaylorGalois/TailSignedPowerTwo.lean) retains an independent translated-Eisenstein proof when `n+1=2^r`, `r ≥ 2`, and `k ≤ n` is odd. [TailSigned](../TaylorGalois/TailSigned.lean) proves complete factorizations into irreducible cubics for both exceptional pairs.

### Complete ingredients for the Galois argument

[TailSwanRational](../TaylorGalois/TailSwanRational.lean) proves Swan's discriminant formula for `X^A + a*X^s + b` with coprime exponents `A > s > 0`, including singular cases. For a positive-degree quotient `Q` with `Q*(X-1) = X^A + a*X^s + b`, it proves the division-free identity

$$
Q(1)^2\operatorname{Disc}(Q)
=\operatorname{Disc}(X^A+aX^s+b).
$$

This identity remains valid when `Q(1)=0`. [TailSwanValuation](../TaylorGalois/TailSwanValuation.lean) derives the exact quotient-discriminant valuation whenever the two terms in Swan's formula have different valuations.

[TailTrinomial](../TaylorGalois/TailTrinomial.lean) proves the at-most-one-double-root assertion in reduction for coprime positive exponents and nonzero reduced coefficients. [TailTrinomialInertia](../TaylorGalois/TailTrinomialInertia.lean) passes to the actual inertia image on the roots of monic integral factors separable over the rationals, at primes not dividing `a*b`: the entire image is trivial or generated by one transposition.

[InertiaWildCharacter](../TaylorGalois/InertiaWildCharacter.lean) proves
that the kernel of the actual cotangent inertia character is a group
of prime-power order in the residue characteristic, and that its
quotient is cyclic of order prime to that characteristic. It also
proves that a normal `p`-subgroup fixes an ambient orbit whose size is
prime to `p`. These structural results now supply the actual transposition in the complete
multiplier-three and multiplier-eleven results above.

[TailOrbit](../TaylorGalois/TailOrbit.lean) identifies the orbit field with the intersection of the root field and the fixed field of the normal subgroup, and proves the degree identities. For an irreducible rational polynomial, [TailOrbitAction](../TaylorGalois/TailOrbitAction.lean) concludes full symmetric root action if that orbit field is rational and the specified normal generators act as identities or swaps.

[TailMinkowski](../TaylorGalois/TailMinkowski.lean) proves the strict discriminant-exponent inequality `3*(r-1) < 2*e` whenever the absolute field discriminant divides `2^e` and `r>1`. [TailMinkowskiQuadratic](../TaylorGalois/TailMinkowskiQuadratic.lean) finishes the borderline classification: if also `e ≤ r`, then `r=2`, the field discriminant is `-4`, and a square root of `-1` generates the field.

The six-multiplier proposition `rem:katz-small-prime-tails` and the
whole proposition `prop:katz-three-four` are complete. The general-`N`
interface `positive_frequency` in
[TailFrequencies](../TaylorGalois/TailFrequencies.lean) retains its
explicit eventual-symmetry hypothesis for reuse; the six-multiplier
specialization discharges it for every positive even index. The signed
frequency theorem is unconditional for every positive index.
Irreducibility densities for unrestricted positive multipliers alone do
not determine their Galois-group frequencies. The unrestricted assertion
in `rem:katz-multipliers` is a question in the manuscript, rather than an
established theorem awaiting formalization.

## 7. Periodic rational families

[FrequencyPeriodThree](../TaylorGalois/FrequencyPeriodThree.lean) proves
the missing degree-three endpoint in `prop:period2`. Every section of
degree at least three of `(a+bX)/(1-cX²)`, with nonzero rational parameters
`a,b,c`, is other. The
argument uses transitivity of the alternating action on at least three
roots: a proper nonconstant rational divisor excludes alternating
containment, while a nonseparable section is already other.

[FrequencyPeriodic](../TaylorGalois/FrequencyPeriodic.lean) treats
`P/(1-X^d)` for `d ≥ 3` and `deg P = d-1`. It proves the formal generating
series identity and the complete-block factorization

$$
f_{d(m+1)-1}(X)=P(X)\sum_{j=0}^{m}X^{dj}.
$$

Every block with `m ≥ 1` is other. The density of its residue class then
gives `liminf o_f(N) ≥ 1/d`. These statements allow zero interior
coefficients of `P` and do not assume that the sections are separable.

## 8. Signed reciprocal-factorial powers

For $k\ge1$ and arbitrary signs $\varepsilon_j\in\{-1,1\}$, put

$$
P_{k,n}(X)=\sum_{j=0}^n\frac{\varepsilon_jX^j}{(j!)^k}.
$$

[FactorialMain](../TaylorGalois/FactorialMain.lean) proves irreducibility
over the rationals whenever $n>k$. This is stronger than the numerical
irreducibility alternatives in `prop:factorial-powers`. It also assembles
alternating containment over every number field $F$ for
$n\ge\max(50,2k,B_F)$, where
$B_F=\min([F:\mathbb Q]+1,2R_F)$, without a further irreducibility
hypothesis. [FactorialEventual](../TaylorGalois/FactorialEventual.lean)
proves that the other frequency tends to zero, including sign arrays
that can change between rows.

The proof combines the factor-degree divisibility
$n/\gcd(n,k)\mid\deg g$ with a complete factorial Newton chain.
[FactorialSmallFactors](../TaylorGalois/FactorialSmallFactors.lean) proves
that a divisor of degree below a prime $p\nmid k$ has degree at most
$n\bmod p$. Sylvester–Schur supplies a contradicting prime for a
smallest proper factor. Its arithmetic proof is included in the
attributed eleven-module [compatibility port](sylvester_schur/SOURCE.md),
with exact source and license verification.

[FACTORIAL_FAMILIES.md](FACTORIAL_FAMILIES.md) records the precise
Mittag–Leffler specializations, Newton-edge results, logarithmic
exceptional count and original bounded-multiplier interfaces. The pure
factorial arguments are separate from the reciprocal polynomial-weight
theorems.

### Bounded Mittag–Leffler families

Both bounded-family other-frequency-zero conclusions are now proved over
every fixed number field, with independent integer coefficient rows allowed
in each degree. The first family has eventual irreducibility and alternating
containment in every degree for every fixed multiplier bound. The second
has the same every-degree eventual conclusion for step at least three,
and its full frequency conclusion also covers step two.

The first family now has its original exact cutoff
`max(50,4m,2B,B_F)` for every multiplier bound. The second has sharp
rational irreducibility outside its original exceptional set, and
the exceptions are removed altogether for `m≥3`. Its exact group
cutoff is proved for `m=2,3`; a residue-prime argument gives the
stronger threshold `max(50,2B,B_F)` for `m=4,6,12`.
[FactorialSharpFinite](../TaylorGalois/FactorialSharpFinite.lean) now proves
the original group cutoff in degrees `n<220014742` for every `m≥3` and
for `m=2` outside the manuscript's exceptional set. Its finite Dusart
prime-interval input is unconditional.
The range `n≥220014742` still needs the unbounded analytic tail for
steps outside `2,3,4,6,12`. [FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md)
describes the finite range and its exact endpoints.
[FACTORIAL_SHARP_CUTOFFS](FACTORIAL_SHARP_CUTOFFS.md) records the
quantifiers, finite certificates and exact remaining prime estimate.

## 9. Automatic frequency limits and decisions

[AutomaticUniversal](../TaylorGalois/AutomaticUniversal.lean) constructs
a positive period and a rational limiting projection for each finite
rational stochastic digit matrix. The final frequency criterion no
longer accepts an assumed limiting matrix. Every existing frequency is
rational, and
[AutomaticUniversalDecision](../TaylorGalois/AutomaticUniversalDecision.lean)
returns its exact rational value or certifies divergence.

The endpoint procedure uses the equivalence between decay of a
nonnegative output under matrix powers and a rational solution of the
coboundary equation $(I-M)h=v$. Exact finite certificates also certify
inconsistent systems. The totality proofs establish terminating
enumerations; no efficient complexity bound is asserted.

[AutomaticCanonicalPeriod](../TaylorGalois/AutomaticCanonicalPeriod.lean)
now constructs the limit at exactly the manuscript's period
`lcm(1,...,s)` and proves the recurrent-state graph tests for zero and one.
`ProjectionCertificate.canonical` identifies every accepted certificate's
matrix with this canonical limit, even when its period differs. This
completes `thm:automatic`; see [AUTOMATIC.md](AUTOMATIC.md).

## 10. Actual coefficient-program indices

[EffectiveProgramCoefficients](../TaylorGalois/EffectiveProgramCoefficients.lean)
completes the coefficient-index nonsemidecision statements: neither
convergence nor nonconvergence of the Galois-frequency triple is
semidecidable, even on total programs producing positive rational
coefficients of an entire function of order zero. Under the promise that
the full frequency triple converges, neither the property that the
other-frequency limit is zero or one nor its complement is semidecidable.

The compiler is proved computable from primitive-recursive rational and
polynomial operations, certificate tests and a terminating
partial-recursive search. Its output coefficients carry an actual
`GaloisRealization`; the reductions do not stop at Boolean labels.
Every limit-computable value $t\in[0,1]$ is attained with limiting triple
$(t,0,1-t)$, and every interval with limit-computable endpoints has a
realization with exactly the prescribed cluster interval.

[ComputableGaloisDecision](../TaylorGalois/ComputableGaloisDecision.lean)
now gives a total computable full-symmetry test for arbitrary rational
polynomials. It searches sound and complete positive and negative finite
algebraic certificates. An auxiliary root field is used only for a proved
upper bound on the splitting-field degree. Completeness uses the actual
splitting field. [EffectiveProgramConverse](../TaylorGalois/EffectiveProgramConverse.lean)
then proves the converse and closes the manuscript's rational
attainable-value equivalence. See [PROGRAMS.md](PROGRAMS.md).

The extended certificate verifier also computes the exact rational Galois
order for nonzero inputs, separability and all three labels. `EffectiveProgramLabelCompiler`
constructs a computable transformation from a raw coefficient-program index
to its triple-label program index. Every existing component of a computable
rational series' frequency triple is therefore limit-computable.

`EffectiveProgramBounds` supplies actual program indices for arbitrary
positive effective real coefficient bounds in degrees at least two. Its
attainable-value equivalence produces one program simultaneously for all
fixed number fields. `EffectiveProgramSpectrum` identifies the attainable
scalar symmetric-frequency cluster sets and lower/upper-frequency pairs
over the rational base field exactly with those of computable Boolean
sets, without a convergence assumption. See
[PROGRAMS_CONTINUATION.md](PROGRAMS_CONTINUATION.md) for the exact interfaces.

## 11. Exponential sections and fixed factorial shifts

[ExponentialRational](../TaylorGalois/ExponentialRational.lean) proves
Schur's exact rational classification as equality of the actual root-action
image. Both discriminant formulas are in
[ExponentialDiscriminant](../TaylorGalois/ExponentialDiscriminant.lean).
The upstream proof is retained in ten modules with its original license,
pinned revision, reversible patch and reconstructed-source checker; see
[the source record](schur_exponential/SOURCE.md).

Over every number field, [ExponentialField](../TaylorGalois/ExponentialField.lean)
proves irreducibility and exact labels for `n ≥ max(50,2R_F)`.
[ExponentialFrequency](../TaylorGalois/ExponentialFrequency.lean) proves
`eq:exponential-base`: the frequency triple is `(1/2,1/2,0)` if minus one
is a square in the field and `(3/4,1/4,0)` otherwise.
[EXPONENTIAL_FIELD.md](EXPONENTIAL_FIELD.md) explains the unramified valuation
argument. Weinbaum's fixed positive factorial shifts
`sum_{j=0}^n X^j/(r+j)!`, with fixed integer `r>0`, have their own proofs:
[FactorialShiftIrreducible](../TaylorGalois/FactorialShiftIrreducible.lean)
proves density-one rational irreducibility for every fixed nonnegative shift.
[FactorialShiftGaloisGroup](../TaylorGalois/FactorialShiftGaloisGroup.lean)
constructs the actual short prime and long inertia cycles, proves
primitivity, and gives alternating containment for every sufficiently
large irreducible section of a fixed positive shift.
[FactorialShiftGaloisFrequency](../TaylorGalois/FactorialShiftGaloisFrequency.lean)
therefore proves alternating containment in density one and other
frequency zero over the rationals for every fixed positive shift.

For odd shifts, the long cycle has even length and hence odd sign.
The full rational symmetric-group frequency is one, and the complete
frequency triple is `(1,0,0)`. The same complete triple is now proved
for every positive even shift in
[FactorialShiftGaloisComplete](../TaylorGalois/FactorialShiftGaloisComplete.lean).
The degree-zero-modulo-four argument combines actual local discriminant
pairs, fixed-gap and common-interval extraction, uniform square-class
fiber bounds, and character amplification by products of `2h+1` distinct
primes. It requires no new zero-density theorem for Dirichlet L-functions.
The prime supply is the already proved asymptotic theorem in a fixed
proportional interval, so no numerical starting degree is asserted.
See [FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md),
[the complete density proof](FACTORIAL_SHIFT_DENSITY.md), and
[FACTORIAL_SQUARE_CLASS_FIBERS](FACTORIAL_SQUARE_CLASS_FIBERS.md).

## Reproduction

```bash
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
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

The source coverage check and full axiom audit are also part of GitHub Actions. No external computer-algebra output is accepted as a Lean proof. The independent Python arithmetic checks supplement the kernel proofs.
