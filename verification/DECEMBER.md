# Formalization of the 13 December 2026 revision

This report maps the additional results in Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, to their Lean statements. It supplements the [main proof guide](REVIEW.md). The reference revision is the author's manuscript dated 13 December 2026; labels below refer to its LaTeX labels, since proposition numbers can change with the exposition.

**The sharp exceptional bound in Theorem B is now proved. The whole revised manuscript is not yet fully formalized.** The main outstanding inputs are uniform prime supply for logarithmically growing moduli, the random-polynomial probability theorem used by the bounded-alphabet construction, and the remaining arithmetic assembly for the rational-family Galois groups. Some explicit starting-degree refinements also remain.

## Verification and scope

Every source module under `TaylorGalois/` is imported by [TaylorGalois.lean](../TaylorGalois.lean). [check_imports.py](check_imports.py) enforces this before the build, preventing unimported draft files from escaping the audit. [Audit.lean](Audit.lean) checks transitive axioms for every project declaration, including private and generated declarations. It allows only `propext`, `Classical.choice`, and `Quot.sound`.

An axiom audit does not remove hypotheses from a theorem's type. [Statements.lean](Statements.lean) therefore prints both the unconditional conclusions and the actual assumptions of conditional results. In particular, `PolylogPrimes`, `FourPrimeEstimate`, and the symmetry hypotheses in `TailFrequencies` remain visible. They are not introduced as axioms, and their consequences are not advertised as proofs of those hypotheses.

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

**Remaining quantitative input.** [ExtremalLog](../TaylorGalois/ExtremalLog.lean) proves the displayed arbitrary logarithmic gain under `PolylogPrimes b C`. This predicate requires a prime in every relevant reduced progression, uniformly when the modulus is at most any fixed power of the logarithm. `UniformPNT.polylog` derives it from the precisely stated `UniformPNT`. Neither input is currently proved. The unconditional qualitative comparison uses the proved prime number theorem for fixed moduli and does not imply the stronger logarithmic rate.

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

**Remaining quantitative input.** `residual_log` and `higher_log` in [LogSaving](../TaylorGalois/LogSaving.lean) retain `PolylogPrimes 2 0`. The arbitrary logarithmic saving for odd weights at least three and for the weight-one residual set is therefore still conditional in Lean, even though the corresponding qualitative savings are complete.

## 4. Polynomial weights and losses of witness primes

[PrimeSupplyCorollaries](../TaylorGalois/PrimeSupplyCorollaries.lean) proves the eventual group conclusions and sharp count for polynomial weights with factorial denominators and an arbitrary finite nonzero prefix. The hypotheses include `P(-a/b) ≠ 0` and nonzero coefficients. The conclusion concerns the original Taylor sections, not merely a polynomial after discarding the prefix.

`Reciprocal.subexponential` allows the product of the distinct primes `p > n+C` at which some row multiplier is a nonunit to have logarithm `o(n)`. [PrimeSupplyBudgetMain](../TaylorGalois/PrimeSupplyBudgetMain.lean) strengthens this to one fixed positive allowance: `exists_small_loss` chooses `K=K(a,b)` before the field, margin and array, and permits an eventual product of failed witness primes at most `2^(n/K)`. `exists_fractional_loss` gives the corresponding allowance of at most `epsilon*n/log n` failed witness primes.

[SliceMain](../TaylorGalois/SliceMain.lean) proves the manuscript's numerical allowance `bn/(800*c*phi(Q)*log n)` in a selected reduced progression, together with the required congruence conditions. Its conclusion is eventual. The construction of a valid residue is also formalized.

**Effective scope.** In [PrimeSupplyBudgetPolynomial](../TaylorGalois/PrimeSupplyBudgetPolynomial.lean), `at_explicitThreshold` proves explicit irreducibility for all denominators and explicit alternating containment and odd-degree symmetry for denominator two. `half_at_appendix_bound` still uses the general exponential threshold. The full general-denominator explicit group threshold for polynomial weights, the reduced half-integral bound below the general threshold, and the explicit onset of the numerical-loss result remain unfinished. These limitations do not affect the unconditional eventual conclusions or their sharp counts.

## 5. Bounded positive coefficients

### Complete Fourier and upper-endpoint results

[FourierKernel](../TaylorGalois/FourierKernel.lean) proves that the least interval length supporting the specified four-prime Fourier test is exactly **26**. This is an optimality statement for that test, not a claim that every possible bounded-alphabet construction needs 26 letters. [FourierLaw](../TaylorGalois/FourierLaw.lean) supplies positive laws, the sum-one identity, and strict margins; the trigonometric and finite certificate calculations are part of the Lean proofs.

[BoundedAlphabetUpper](../TaylorGalois/BoundedAlphabetUpper.lean) gives a new unconditional total coefficient algorithm. For every nonempty alphabet `{1,...,L}` and every finite prefix, `Alphabet.Upper.word` produces a continuation with radius one and upper other-frequency equal to one over **every characteristic-zero field**. The same word works over all these fields. At its specified stage degrees `N_r` it proves

$$
1-\frac1{r+1}<o(N_r),\qquad r<N_r.
$$

The program searches a decidable inequality involving a totient ratio and appends complementary blocks. It stops at the first stage covering the requested coefficient. It uses no Galois decision algorithm or probability hypothesis. This theorem establishes the upper endpoint, with no assertion about the lower endpoint.

### The remaining random-polynomial theorem

For `L ≥ 26` and every number field, `Alphabet.proposition_2_12` proves the full measure/category conclusion **assuming `FourPrimeEstimate L`**. The input is the one-degree probability estimate of Bary-Soroker, Koukoulopoulos and Kozma, [Theorem 8 and (2.9)](https://arxiv.org/pdf/2007.14567). `uniform_ae_zero` instead assumes `UniformEstimate` and requires `L ≥ 35`. The Fourier verification, passage to infinite words, probability argument, Baire-category argument, and base change are formalized; the random-polynomial theorem itself remains to be formalized.

The effective zero-frequency and full-oscillation constructions retain that same probability input. The non-enumerability result in `AlphabetPromise` is proved for two explicit template families of partial-recursive codes. Its transfer to an arbitrary numbering of programs additionally requires a computable compiler and an evaluation-correctness hypothesis. The current project does not silently supply those coding assumptions.

## 6. Rational families and the inertia argument

For `positive N k n`, the generating function is `(1+N X^k)/(1-X)`, so the terminal coefficient is `N+1`.

### Complete irreducibility results

- If `N+1` is prime, irreducibility is equivalent to `gcd(n+1,k)=1` for every `n ≥ k > 0`; the case `N=1` gives the positive family in `thm:powers2`.
- For `n ≥ k > 0`, the explicitly defined noncyclotomic core is irreducible under the prime-power criterion `N+1=p^e`, with `p` prime, `e > 0` and `gcd(n+1-k,e)=1`, including nontrivial `gcd(n+1,k)`.
- The general valuation criterion is proved with the original length `n+1-k` and the stated additional degree inequality.
- `h_{11,4}` is irreducible exactly in even degrees from degree 6, including the boundary sextic; `h_{3,4}` has the analogous assertion from degree 4.
- [TailIrreducibleSmallMultipliers](../TaylorGalois/TailIrreducibleSmallMultipliers.lean) proves the exact irreducibility equivalence for every `N` in `{2,3,4,6,8,16}`, every positive even `k`, and every `n ≥ k`. Its density theorem counts irreducibility and gives `phi(k)/k`.
- Both signed exceptional pairs `(n+1,k)=(7,2),(7,5)` have complete factorizations into irreducible cubics.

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

**Remaining assembly.** The full rational-family symmetric-group assertions still need the local/tower arithmetic applied to these ingredients. Generic signed irreducibility still needs the Schinzel argument. The three-frequency conclusions in [TailFrequencies](../TaylorGalois/TailFrequencies.lean) explicitly assume symmetry in coprime degrees. General eventual irreducibility based on a large-gap theorem is also outside the current coverage. None of these full group statements follows merely from the proved irreducibility densities.

## Reproduction

```bash
python3 verification/check_imports.py
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

The source coverage check and full axiom audit are also part of GitHub Actions. No external computer-algebra output is accepted as a Lean proof. The independent Python arithmetic checks supplement the kernel proofs.
