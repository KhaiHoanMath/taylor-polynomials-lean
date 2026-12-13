# Formalization of the 13 December 2026 revision

This report maps the additional results in Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, to their Lean statements. It supplements the [main proof guide](REVIEW.md). The reference revision is the author's manuscript dated 13 December 2026; labels below refer to its LaTeX labels, since proposition numbers can change with the exposition.

**The sharp exceptional bound in Theorem B and arbitrary logarithmic savings are proved. The whole revised manuscript is not yet fully formalized.** The main outstanding inputs are the random-polynomial probability theorem and the specified larger-multiplier group cases. The positive `N=1` and signed rational families now have their complete classifications for `n ≥ k ≥ 1`, including the generic Schinzel argument. The general polynomial-weight appendix cutoff is now proved; effective starting-degree refinements remain partly or wholly unfinished.

## Verification and scope

Every source module under `TaylorGalois/` is imported by [TaylorGalois.lean](../TaylorGalois.lean). [check_imports.py](check_imports.py) enforces this before the build, preventing unimported draft files from escaping the audit. [Audit.lean](Audit.lean) checks transitive axioms for every project declaration, including private and generated declarations. It allows only `propext`, `Classical.choice`, and `Quot.sound`.

An axiom audit does not remove hypotheses from a theorem's type. [Statements.lean](Statements.lean) therefore prints both the unconditional conclusions and the actual assumptions of conditional results. `UniformPNT` and `PolylogPrimes` now have proofs in [UniformAP](../TaylorGalois/UniformAP.lean). `FourPrimeEstimate` and the larger-multiplier symmetry hypotheses in `TailFrequencies` remain visible. They are not introduced as axioms, and their consequences are not advertised as proofs of those hypotheses.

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

[HalfFiniteGroup](../TaylorGalois/HalfFiniteGroup.lean) proves the reduced half-integral cutoff

$$
n\ge\left\lceil\max\{100|a|,2C,R_F\}\right\rceil
$$

throughout **`n < 3000`**, for every odd numerator, every nonnegative margin `C`, and every number field, provided the nonzero row multipliers are `p`-adic units at every prime `p > n+C`. [HalfFiniteCertificates](../TaylorGalois/HalfFiniteCertificates.lean) uses 130 prime-pair bands, 12 singleton coprime-index certificates, and 14 two-prime bands. These cover the 45,000 admissible `(a,n)` pairs. [HalfFiniteBinomial](../TaylorGalois/HalfFiniteBinomial.lean) additionally proves both alternating/symmetric classification equivalences for the binomial sections in that range.

**Remaining:** the reduced half-integral cutoff for unit rows and binomial sections in degrees `n ≥ 3000`; replacement of the general base cutoff by the manuscript's `N₂` in the `b=2` polynomial-weight theorem; and the explicit onset of the numerical-loss theorem in `SliceMain`. The prime-unit hypothesis of `HalfFiniteGroup` does not automatically cover the possible losses of witness primes for polynomial tails, even within the finite range. The finite-range theorem also does not assert the missing quantitative prime-distribution estimate. These limitations do not affect the unconditional eventual conclusions or their sharp counts.

## 5. Bounded positive coefficients

### Complete Fourier and upper-endpoint results

[FourierKernel](../TaylorGalois/FourierKernel.lean) proves that the least interval length supporting the specified four-prime Fourier test is exactly **26**. This is an optimality statement for that test, not a claim that every possible bounded-alphabet construction needs 26 letters. [FourierLaw](../TaylorGalois/FourierLaw.lean) supplies positive laws, the sum-one identity, and strict margins; the trigonometric and finite certificate calculations are part of the Lean proofs.

[FourierUniform](../TaylorGalois/FourierUniform.lean) proves the exact `FourierTest` for the **uniform law on every interval of length `L ≥ 35`**, with the margin `199/200`. A geometric-sum identity gives certified pointwise bounds on the 210-point grid. Integer witnesses satisfy kernel-checked squared inequalities, and every required divisor/shift sum is verified. Periodicity reduces arbitrary lengths to `35 + (L-35) % 210`, with the zero frequency handled separately. [generate_uniform_witnesses.py](generate_uniform_witnesses.py) reproduces the candidate integers; the Lean proofs independently check them.

[BoundedAlphabetUpper](../TaylorGalois/BoundedAlphabetUpper.lean) gives a new unconditional total coefficient algorithm. For every nonempty alphabet `{1,...,L}` and every finite prefix, `Alphabet.Upper.word` produces a continuation with radius one and upper other-frequency equal to one over **every characteristic-zero field**. The same word works over all these fields. At its specified stage degrees `N_r` it proves

$$
1-\frac1{r+1}<o(N_r),\qquad r<N_r.
$$

The program searches a decidable inequality involving a totient ratio and appends complementary blocks. It stops at the first stage covering the requested coefficient. It uses no Galois decision algorithm or probability hypothesis. This theorem establishes the upper endpoint, with no assertion about the lower endpoint.

### The remaining random-polynomial theorem

For `L ≥ 26` and every number field, `Alphabet.proposition_2_12` proves the full measure/category conclusion **assuming `FourPrimeEstimate L`**. The input is the one-degree probability estimate of Bary-Soroker, Koukoulopoulos and Kozma, [Theorem 8 and (2.9)](https://arxiv.org/pdf/2007.14567). The new `uniform_ae_zero_of_fourPrime` in [AlphabetUniform](../TaylorGalois/AlphabetUniform.lean) proves the uniform-law conclusion for `L ≥ 35` from that same input. `uniformEstimate_of_fourPrime` also supplies the legacy global `UniformEstimate` interface. Thus the uniform Fourier calculation is complete; the random-polynomial probability theorem remains to be formalized.

The effective zero-frequency and full-oscillation constructions retain that same probability input. The non-enumerability result in `AlphabetPromise` is proved for two explicit template families of partial-recursive codes. Its transfer to an arbitrary numbering of programs additionally requires a computable compiler and an evaluation-correctness hypothesis. The current project does not silently supply those coding assumptions.

## 6. Rational families and the inertia argument

For `positive N k n`, the generating function is `(1+N X^k)/(1-X)`, so the terminal coefficient is `N+1`.

### Irreducibility for general terminal coefficients

- If `N+1` is prime, irreducibility is equivalent to `gcd(n+1,k)=1` for every `n ≥ k > 0`; the case `N=1` gives the positive family in `thm:powers2`.
- For `n ≥ k > 0`, the explicitly defined noncyclotomic core is irreducible under the prime-power criterion `N+1=p^e`, with `p` prime, `e > 0` and `gcd(n+1-k,e)=1`, including nontrivial `gcd(n+1,k)`.
- The general valuation criterion is proved with the original length `n+1-k` and the stated additional degree inequality.
- `h_{11,4}` is irreducible exactly in even degrees from degree 6, including the boundary sextic; `h_{3,4}` has the analogous assertion from degree 4.
- [TailIrreducibleSmallMultipliers](../TaylorGalois/TailIrreducibleSmallMultipliers.lean) proves the exact irreducibility equivalence for every `N` in `{2,3,4,6,8,16}`, every positive even `k`, and every `n ≥ k`. Its density theorem counts irreducibility and gives `phi(k)/k`.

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

[TailOrbit](../TaylorGalois/TailOrbit.lean) identifies the orbit field with the intersection of the root field and the fixed field of the normal subgroup, and proves the degree identities. For an irreducible rational polynomial, [TailOrbitAction](../TaylorGalois/TailOrbitAction.lean) concludes full symmetric root action if that orbit field is rational and the specified normal generators act as identities or swaps.

[TailMinkowski](../TaylorGalois/TailMinkowski.lean) proves the strict discriminant-exponent inequality `3*(r-1) < 2*e` whenever the absolute field discriminant divides `2^e` and `r>1`. [TailMinkowskiQuadratic](../TaylorGalois/TailMinkowskiQuadratic.lean) finishes the borderline classification: if also `e ≤ r`, then `r=2`, the field discriminant is `-4`, and a square root of `-1` generates the field.

**Remaining:** the larger-`N` group cases stated in `prop:katz-three-four` and `rem:katz-small-prime-tails`; and general eventual irreducibility based on the large-gap theorem. The general-`N` theorem `positive_frequency` in [TailFrequencies](../TaylorGalois/TailFrequencies.lean) retains its eventual-symmetry hypothesis; `positive_frequency_unconditional` discharges it for `N=1`. The signed frequency theorem is now unconditional for every positive `k`. The irreducibility densities for other values of `N` alone do not establish their Galois-group frequencies. The unrestricted multiplier-frequency assertion in `rem:katz-multipliers` is a question in the manuscript, not an established theorem awaiting formalization.

## Reproduction

```bash
python3 verification/check_imports.py
python3 verification/check_analytic_sources.py
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

The source coverage check and full axiom audit are also part of GitHub Actions. No external computer-algebra output is accepted as a Lean proof. The independent Python arithmetic checks supplement the kernel proofs.
