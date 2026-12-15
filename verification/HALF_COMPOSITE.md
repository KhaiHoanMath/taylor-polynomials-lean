# Composite half-integral degrees with supported small primes

The public support condition in `TaylorGalois.Primes.HalfComposite` is:

```lean
SmallPrimeSupport a n :=
  ∀ q : ℕ, q.Prime → q ∣ n → q < 65536 → q ∣ a.natAbs
```

Under this explicit condition, the reduced half-integral cutoff supplies
**the full symmetric group** in every degree. The condition forces the
degree to be odd because the numerator is coprime to two.

This result includes arbitrary degrees supported on numerator primes,
arbitrary prime powers with prime at least 65536, and products of these
kinds of factors. It does not by itself cover all composite degrees.
The separate `HalfReducedBinomial` theorem removes this restriction for
binomial sections and zero-margin reciprocal rows.

For polynomial weights, no support condition is needed at degrees
`n≥2^80`: the named corollary
`Reciprocal.PolynomialWeights.group_at_half_appendix_bound_large` in
`HalfPolynomialAnalytic` derives that conclusion directly from the
existing `group_at_tailThreshold`. The reduced appendix inequalities
dominate every term of the latter threshold once `2^80≤n`.

At the stage represented by the support-condition proof in this note, the
remaining uniform polynomial-weight group region was the finite window
`1,036,785≤n<2^80`, with prime degrees and the support class already covered
there. The separate positive-margin row region was
`2^80≤n<100*ceil(C)`, subject to the original reduced cutoff; finite-cover
and linear-margin row theorems covered its complement.

Both regions have since been closed. The polynomial-weight theorem in
[HalfPolynomialReduced](../TaylorGalois/HalfPolynomialReduced.lean) holds
in every degree at the exact reduced appendix cutoff.
[HalfHighGroup](../TaylorGalois/HalfHighGroup.lean) and
[HalfHighClassification](../TaylorGalois/HalfHighClassification.lean)
prove the positive-margin group conclusion and discriminant classification
in every degree at the exact reduced cutoff, including its `2C` margin term. See
[HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md) and
[HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md) for those completed proofs. The
support-condition results below remain useful intermediate statements.

## Public conclusions

- `Reciprocal.half_group_of_supported_small_primes`: rational weights
  satisfying `u i ≠ 0` for every `i≤n`, with zero valuation at primes
  above `n+C`, and
  `n ≥ ceil(max(100|a|,2C,R_F))` and the support condition.
- `Reciprocal.PolynomialWeights.group_at_half_appendix_bound_of_supported_small_primes`:
  the complete explicit polynomial-tail appendix maximum, including its
  degree, height, special numerator, denominator, and prefix terms.
- `Binomial.half_group_of_supported_small_primes` and
  `Binomial.half_group_prime_power`: the corresponding binomial endpoints.
- `HalfCompositeExamples`: closed families `a=3, n=3^k`,
  `a=15, n=3^k*5^l`, and the concrete degree `65537^2` at `a=1` over `ℚ`.

## Arithmetic argument

For an upper-window witness, `a+2j=p` with `p>n`. A prime dividing both
`n` and `a` cannot divide `j`, since it would divide the larger prime `p`.
Consequently every divisor `d|n` with `2≤d<65536` is automatically avoided.

For a larger divisor `d`, primes for which `d|j` divide the progression
`a+2d, a+4d, …, a+2d(n/d)`. The existing factorial progression estimate
bounds their product by

\[
2^{(2\lfloor\log_2d\rfloor+7)\lfloor n/d\rfloor}.
\]

The new logarithmic estimate proves

\[
1500(2\lfloor\log_2d\rfloor+7)\le d\qquad(d\ge65536).
\]

Thus each divisor exclusion costs at most `2^(n/1500)`; two block factors
cost at most `2^(2*(n/1500))`.

For the short-cycle obstruction `(n-j)|n`, every complementary divisor
is likewise at least 65536. Two injections give cardinality bounds
`n/65536` and `2*sqrt(n)+2`. The first controls degrees up to `2^40`;
the second, together with an elementary exponential-growth induction,
controls all larger degrees. The total exceptional product is again
at most `2^(n/1500)`.

The existing high-window lower bound is

\[
2^{\lfloor106n/1000\rfloor}<\prod_{3n/2<p\le2n}p
\quad(n\ge10^6).
\]

The numerator-dependent endpoint trim costs `2^(10*(n/100+8))`, and the
small polynomial/endpoint exclusion set costs `2^(n/250)`. The two new
divisor budgets fit strictly below the high-window lower bound. A prime
survives each required test, and its actual inertia element supplies the
permutation condition. The existing two-edge irreducibility and
alternating-containment arguments then give the full symmetric group.

## Files and trust boundary

`HalfCompositeArithmetic`, `HalfCompositeDivisors`, `HalfCompositeWindow`,
`HalfCompositeSelection`, `HalfCompositeSupply`, `HalfCompositeGroup`, and `HalfCompositeExamples`
contain the proof. No new axiom, analytic prime-supply assumption,
`native_decide`, or Galois-group conclusion hypothesis is used.
