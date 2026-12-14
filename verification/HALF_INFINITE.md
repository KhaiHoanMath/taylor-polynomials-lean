# Reduced half-integral cutoff: proved infinite scope

**Continuation.** The reduced polynomial-weight cutoff is now proved in every degree under the exact appendix hypotheses; see [HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md). This note records the earlier irreducibility and prime-degree endpoints. The separate arbitrary positive-margin boundary is described in [HALF_REMAINING](HALF_REMAINING.md).


For a number field `F`, an odd integer numerator `a`, and `C ≥ 0`, write

$$
N_{F,a,C}=\left\lceil\max\{100|a|,2C,R_F\}\right\rceil,
$$

where `R_F = ramificationBound F` is the repository's unramifiedness
threshold. The definition is `PrimeSupply.halfThreshold F a C`.
The cutoff is the manuscript's reduced half-integral cutoff, with no
extra constant inserted into its maximum.

## Public conclusions

All the following endpoints are in
[HalfInfinitePrime.lean](../TaylorGalois/HalfInfinitePrime.lean).

| Family | Irreducibility, every degree above the cutoff | Full symmetric group, every prime degree above the cutoff |
| --- | --- | --- |
| Reciprocal rows with the stated prime-unit condition | `Reciprocal.half_irreducible_of_reduced_threshold` | `Reciprocal.half_prime_group_of_reduced_threshold` |
| Polynomial-weight tails with a finite nonzero prefix | `Reciprocal.PolynomialWeights.irreducible_at_half_appendix_bound` | `Reciprocal.PolynomialWeights.prime_group_at_half_appendix_bound` |
| Binomial sections of `(1-X)^(-a/2)` | `Binomial.half_irreducible_of_reduced_threshold` | `Binomial.half_prime_group_of_reduced_threshold` |

For reciprocal rows the multipliers `u_i` must be nonzero through degree
`n`, and their `p`-adic valuations must vanish at every prime `p > n+C`.
The field and numerator are arbitrary subject to the displayed conditions.

For polynomial tails the cutoff additionally retains exactly the appendix
terms `100J`, `100D`, `100|K|`, `100(d+2)^2`, `100(d+1)H(A)` and
`100H_prefix`, as in the existing finite theorem. Here `J` is the beginning
of the tail, `D` its positive denominator, `A` its numerator polynomial,
and `K = specialNumerator A a 2` its nonzero leading evaluation numerator.
The theorem uses the existing `HasTail` relation and the nonvanishing of
all coefficients. It excludes the primes arising from that evaluation
and the prefix by proof; it does not impose the stronger prime-unit
condition on the whole polynomial-weight family.

These statements have **no upper bound on the degree**. The primality
hypothesis appears only in the full-symmetry conclusions.

## Infinite prime supply

[HalfInfiniteBounds.lean](../TaylorGalois/HalfInfiniteBounds.lean) refines
the elementary factorial-ratio argument. Counting small primes in blocks
of three improves its error term. For every `n ≥ 1,000,000`, the resulting
bound is

$$
2^{\lfloor106n/1000\rfloor}
 < \prod_{3n/2<p\le 2n\atop p\text{ prime}}p.
$$

The same module bounds the product of any set of at most
`floor(sqrt n)/10 + 10` integers in this interval by
`2^(floor(n/250))`. The statements are integer inequalities proved in
Lean. No numerical prime-number theorem or primality oracle is assumed.

[HalfInfiniteSelection.lean](../TaylorGalois/HalfInfiniteSelection.lean)
then removes the endpoints affected by the numerator. Depending on the
sign of `a`, there is one interval of length `floor(n/100)+8` to remove;
the opposite endpoint costs at most four integers. The remaining product
still contains a prime after the permitted exceptional set is removed.
Repeating the selection supplies two distinct inertia witnesses with
complementary lengths that cannot be confused with each other.

The two witnesses prove irreducibility in every degree. For prime degrees,
no proper block-size factorization of the degree exists; the existing
inertia criteria therefore give alternating containment, and the
odd-degree conclusion gives the full symmetric group. The finite
certificates through degree 1,036,784 cover the initial range and overlap
with the elementary supplier. This is how the statements retain the
original reduced cutoff.

## What remains at this cutoff

The complete alternating/symmetric classification is already proved
through degree 1,036,784 by
[HalfBlockConclusions](../TaylorGalois/HalfBlockConclusions.lean) and
[HalfBlockBinomial](../TaylorGalois/HalfBlockBinomial.lean). The new infinite
argument does not assert those classifications for arbitrary composite
degrees beyond the finite range. Excluding all possible proper block
systems there is still required.

A separate unfinished refinement is the explicit onset in
[`Slice.numerical_loss`](../TaylorGalois/SliceMain.lean). Its bad-prime
allowance is restricted to a specified reduced progression in the band
`3bn/(4c) < p ≤ 7bn/(8c)`. The proof uses the interior packet
`81bn/(100c) < p ≤ 82bn/(100c)` and certain lifted progressions.
The all-prime half-integral supplier above cannot replace those
progression estimates. The pinned Siegel–Walfisz theorem has existential
constants, including the ineffective Siegel step, and does not justify
assigning a numerical starting degree. The eventual numerical-loss
conclusions remain proved with their stated allowance.
