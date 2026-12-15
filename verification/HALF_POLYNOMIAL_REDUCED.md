# Complete reduced cutoff for half-integral polynomial weights

`TaylorGalois/HalfPolynomialReduced.lean` proves
`TaylorGalois.Reciprocal.PolynomialWeights.group_at_half_appendix_bound`.
The theorem has exactly the reduced half-integral polynomial-weight
appendix hypotheses. It applies in every degree, over every number field,
without a prime-support condition, an additional large-degree bound, or
a remaining interval between the finite certificates and the analytic proof.

The coefficients `u i` must be nonzero for every natural index `i`. Outside
an arbitrary finite prefix they satisfy

```text
u i = A(i) / (D * (a/2+i) * (i!)^r),     i >= J,
```

where `a` is odd, `D>0`, and the homogenized value
`K=2^deg(A) A(-a/2)` is nonzero. The degree is at least
`halfThreshold F a 0`, and also at least 100 times each of

```text
J, D, |K|, (deg(A)+2)^2, (deg(A)+1)*height(A), prefixHeight(u,J).
```

The conclusions are irreducibility, alternating-group containment, and
full symmetric group in odd degree. The section polynomial is the actual
sum of the coefficients `u i`, mapped into the given number field.

## Why the former intermediate gap closes

The original character ratios and factorial-progression arguments already
contain enough information. Two coarse numerical choices had hidden the
smaller cutoff:

1. Counting small prime factors in blocks of three gives
   `Bias.small N <= N^(2*sqrt(N)+12)`. This estimate was already available
   from the all-degree half-integral irreducibility proof.
2. At zero coefficient-unit margin, only one endpoint needs a strip of
   length about `|a|`. For nonnegative `a`, the lower strip enforces
   `j>n/2`; for negative `a`, the upper strip enforces `j+2<=n`. The
   opposite endpoint loses at most four primes.

The new arithmetic keeps all rounding terms and proves, for `n>=10^6`:

| Product or error | Power-of-two exponent |
| --- | --- |
| All primes in `(n+1,2n]`, lower bound | strictly greater than `floor(105*n/100)` |
| Character-ratio error, including its closeness factor | at most `floor(77*n/100)` |
| Either reduced class modulo 3 or 4, lower bound | strictly greater than `floor(14*n/100)` |
| Primes in `(3n/2,2n]`, lower bound | strictly greater than `floor(15*n/100)` |
| Larger block factor plus polynomial exceptions | at most `floor(3*n/100)` |
| Complementary-divisor exceptions plus polynomial exceptions | at most `floor(48*n/1000)` |

The character comparison uses `0.77+2*0.14=1.05`, with the strict full-window
lower bound providing the contradiction. For block sizes at least four,
the existing factorial-progression estimate gives the same `0.14n` lower
bound outside an arbitrary prohibited residue class.

The endpoint strip costs at most `10*(floor(n/100)+8)` bits. Thus the block
test spends about `0.10n+0.03n`, below its `0.14n` supply. The short-cycle
test spends about `0.10n+0.048n`, below its `0.15n` supply. All integer
rounding inequalities are checked in Lean at the cutoff `10^6`.

The high-window lower bound compares the factorial ratio at the largest
multiple of 480 below `2n` with the primorial at `2n`, then removes the
primorial at `floor(3n/2)`. The uniform affine estimate is

```text
primorial N <= 2^(floor(160*N/100)+11000),
```

proved by three applications of the existing factorial-ratio primorial
step. Its additive term records endpoint rounding explicitly.

## Inertia and the exceptional leading value

The polynomial-weight arithmetic removes only primes greater than `n`
dividing `A(n)`. At most `deg(A)` distinct such primes occur. The appendix
hypothesis `100*(deg(A)+2)^2<=n` puts these exceptions inside the retained
`sqrt(n)/10` budget.

For every factorization `n=m*r` with `2<=m<=r`, the new supply gives an
index divisible by neither factor. The larger factor excludes at most
`sqrt(n)+1` possible primes. For the short-cycle test, if `d=n-j` divides
`n`, either `d<=sqrt(n)` or `n/d<=sqrt(n)`, giving two images with at most
`2*sqrt(n)+2` possible primes. The selected index also satisfies
`4*(n-j)+7<=n` and `j+2<=n`.

The existing tame-inertia and permutation-group theorems then yield
alternating containment. Two retained witnesses give irreducibility;
odd degrees give an odd inertia permutation and hence the symmetric group.

The original finite certificates cover all degrees through 1,036,784,
so they overlap the new analytic range beginning at 1,000,000. Their
combination covers every degree at the exact appendix cutoff.

## Modules and verification

The new chain is:

- `HalfPrimorialAffine`: affine primorial upper bound;
- `HalfSharperBounds`: square-root errors and full-window product;
- `HalfSharperHigh`: high-window product;
- `HalfSharperResidues`: character comparison for moduli 3 and 4;
- `HalfSharperAvoidance`: arbitrary smaller block factor;
- `HalfSharperWindow`: sign-dependent endpoint trimming;
- `HalfSharperSelection`: the actual witness indices;
- `HalfSharperGroup`: generic group theorem with polynomial-sized exclusions;
- `HalfPolynomialReduced`: the exact, all-degree appendix endpoint;
- `HalfPolynomialReducedExamples`: explicit linear-weight families, including
  composite and odd degrees in the former intermediate interval.

Every source is checked by the repository's pinned Lean kernel. The proof
introduces no `sorry`, new axiom, `native_decide`, or unproved prime-supply
hypothesis. No new prime-certificate table is needed.

This note records the zero-margin polynomial-weight appendix proof. The
high-window residue-avoidance task for the separate exact `2C` positive-margin
row refinement was still open at this stage of the development. It is now
complete in every degree at the exact reduced cutoff:
[HalfHighGroup](../TaylorGalois/HalfHighGroup.lean) proves the group conclusion,
and [HalfHighClassification](../TaylorGalois/HalfHighClassification.lean)
adds the discriminant classification. Their proof supplies the stronger
lower bound on the witness prime; see [HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md).
