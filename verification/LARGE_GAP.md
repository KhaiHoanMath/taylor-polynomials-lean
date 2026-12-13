# The uniform large-gap theorem

## Statement

For positive integers `N,k` and `n ≥ 8k`, put `A=n+1`, `d=gcd(A,k)`.
The complete noncyclotomic core

```text
(X^A + N*X^(A-k) - (N+1)) / (X^d - 1)
```

is irreducible over the rationals. The degree-`n` section of
`(1+N*X^k)/(1-X)` is therefore irreducible exactly when `gcd(k,n+1)=1`.
For every fixed positive `N,k`, its irreducibility density is `φ(k)/k`.

The declarations in [TailLargeGap](../TaylorGalois/TailLargeGap.lean) are
`core_irreducible_large_gap`, `positive_large_gap_iff`, and
`positive_irreducible_density`. The Lean inequality `8*k < n+1` is
equivalent to `8*k ≤ n`. Noncoprime degrees are included in the core
theorem. The cutoff is independent of `N`.

This proves the eventual irreducibility assertion in manuscript Remark
`rem:katz-prime-constant`. It does not identify the Galois group for an
arbitrary multiplier.

## Method and attribution

The proof uses the reciprocal-product strategy of Will Sawin, Mark
Shusterman and Michael Stoll, *Irreducibility of polynomials with a large
gap*, **Acta Arithmetica 192** (2020), 111–139, Section 4,
[DOI 10.4064/aa180526-12-6](https://doi.org/10.4064/aa180526-12-6),
[arXiv:1803.10811](https://arxiv.org/abs/1803.10811).

The explicit bound `8k` is derived below for this special coefficient
pair. It is not imported as an assumed large-gap theorem.

## Proof structure

1. **Energy.** Write `w(a)` for the sum of the squared integral
   coefficients of `a`, and `a_low` for its coefficients through index
   `k`. Put `c=1+N*X^k`, `e=-(N+1)`. If the product `ab` agrees with
   `ce` through index `k` and `w(a)+w(b) ≤ w(c)+w(e)`, completing the
   square shows that the sum of `(a_i+b_(k-i))²` for `0 ≤ i ≤ k`,
   together with both tail energies, is at most two.

2. **One factor is short.** If both factors have coefficients above
   index `k`, those coefficients use the entire allowance of two.
   Thus `b_(k-i)=-a_i` throughout the lower range. The product of the
   two lower polynomials is then symmetric and equals
   `-(N+1)-N*(N+1)*X^k-(N+1)*X^(2k)`. Evaluation at one forces an
   integer square to equal `(N+1)*(N+2)`, strictly between consecutive
   squares. Hence one factor has degree at most `k`.

3. **Truncation is exact.** Suppose both factors have degree less
   than a truncation length `l > 4k`. A vanishing product coefficient
   at index `i>k` forces a second nonzero coefficient of the longer
   factor between `i-k` and `i-1`. A degree above `3k` would therefore
   force three nonzero tail coefficients, exceeding the energy
   allowance. The product has degree at most `4k`, so agreement
   modulo `X^l` is equality.

4. **Canonical pairs.** If both exact factors were nonconstant,
   their endpoint energies would already total at least
   `2*(N+1)+2*N*(N+1)`, greater than the allowed
   `2*N*(N+1)+2`. One factor is constant. Writing the other as
   `s*(1+N*X^k)` gives `s*t=-(N+1)`; the energy inequality forces
   `s=1` or `s=-1`. Thus the pairs are precisely `(c,e)`, `(-c,-e)`,
   `(e,c)`, and `(-e,-c)`.

5. **Reciprocal products.** Let `F=X^A+N*X^(A-k)-(N+1)`. If
   `F · mirror(F) = G · mirror(G)`, with coefficient reversal denoted
   by `mirror`,
   the middle coefficient gives `w(G)=w(F)`. The two endpoint
   windows of length `4k+1` are disjoint for `A>8k`. The preceding
   truncation theorem identifies their four possible forms, using
   all the energy and leaving zero middle coefficients. Thus `G`
   is `F`, `-F`, the reverse of `F`, or its negative.

6. **Remove the cyclotomic factor.** The earlier root-location
   theorem identifies the unit-circle roots of `F` as exactly the
   `d`-th roots of unity. The reverse of the core has constant
   coefficient one and every root in the open unit disk, making it
   relatively prime to its mirror. Cancellation of `X^d-1` transfers
   reciprocal-product rigidity to the core. Mathlib's
   `Polynomial.irreducible_of_mirror`, followed by Gauss's lemma,
   gives the stated rational irreducibility.

The formal steps appear in `LargeGapEnergy`, `LargeGapTails`,
`LargeGapTruncation`, `LargeGapFactors`, `LargeGapMate`,
`LargeGapNumerator`, `LargeGapRigidity`, and `LargeGapDisk`.
`TailLargeGap` constructs the integral reduced section, proves its
identity with the rational family, and derives the density theorem
from eventual agreement with the coprime residue classes.
