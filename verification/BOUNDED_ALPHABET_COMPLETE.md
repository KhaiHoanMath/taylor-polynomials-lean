# Closed bounded-alphabet probability theorem

The endpoint is
`TaylorGalois.RandomPolynomial.fourPrimeEstimate` in
[RandomGaloisProbability](../TaylorGalois/RandomGaloisProbability.lean).
It proves the existing `Alphabet.FourPrimeEstimate L` from its definition,
for every nonempty alphabet. Its only distribution assumptions are positive
letter probabilities, total mass one, and the already formalized Fourier test.
The Fourier test itself implies that the alphabet has at least two letters.

The resulting unconditional manuscript endpoints are in
[AlphabetComplete](../TaylorGalois/AlphabetComplete.lean):

- `proposition_2_12_unconditional`: radius one for every word, a dense G-delta
  set with other-frequency liminf zero and limsup one, extension of every
  finite prefix, and a positive iid law with almost-sure other-frequency zero;
- `uniform_ae_zero_unconditional`: the uniform law for every alphabet of
  at least 35 letters;
- `proposition_2_13_unconditional`: the existing exact rational continuation
  algorithm preserves any prescribed prefix and has other-frequency zero;
- `oscillatingWordClosed_spec`: an algorithmic continuation of every prefix
  with other-frequency liminf zero and limsup one;
- `corollary_2_14_unconditional`: both nonsemidecidability conclusions on the
  displayed total program families.

The nonuniform existence and effective continuation results use alphabets
of at least 26 letters. Every fixed number field is covered. The same word
constructions work after each fixed number-field base change; no simultaneous
uniform cutoff over all number fields is asserted.

## Actual finite coefficient law

The proof works with `monicPolynomial a`, where `a : Fin n → Fin L`.
Its probabilities are finite sums with weight `vectorMass p`, with the
same sampled coefficient vector used in all four reductions. The identity
`iid_monicRow_event` identifies this law exactly with the reversed initial
segment of the infinite iid Taylor coefficient word.

`positive_law_witness_failure_eventually` proves

```text
P(not Means.witness (monicPolynomial a)) <= A * n^(-c), eventually in n,
c = 1 / 2048000000.
```

Here `Means.witness` is the actual rational irreducibility and Galois-order
witness, equivalent in degree at least eight to the root-action image
being the alternating or symmetric group. The constant `A` is the sum
of the displayed irreducibility and anatomy constants. The starting
degree can depend on the law. The finite initial degrees are absorbed
into a nonnegative constant, giving exactly `Alphabet.MonicEstimate`.
No optimal decay exponent or explicit numerical onset is claimed.

## The six modular failure events

Rational reducibility is already controlled by the four-prime common-factor
sieve. If the polynomial is irreducible, the new proof needs only one of the
four modular factorization partitions. Every factor is retained with its
multiplicity. Write

```text
alpha = 1/8000000
R = floor(n^(alpha/128))       M = floor(n^alpha)
S = floor(n^(4*alpha))        u = floor(n/4)
m = floor(n/log n)
A = ceil(n^(1-alpha))         B = ceil(n^(1-2*alpha)).
```

The six failure events are excessive irreducible-factor multiplicity,
a pair of parts at most `u` with gcd exceeding `R`, a proper block subsum
with at most `S` blocks, too few parts in `[A,m]`, too few parts at most
`sqrt(n)/3` carrying a prime above `n^(1/8)`, and failure to have many
parts in `[B,m]` not divisible by some integer `r>=2`.

The final nondivisibility quantifier is inside the probability event.
The proof controls it uniformly over all integers, by a finite union
for `r<=R` and a multiplicity-aware gcd argument for `r>R`.

The probability inputs are proved for the actual factor partitions:

1. Eventually in `n`, the pair-part bound is at most `2/(k*l)` for
   `2<=k,l<=n/4`. Summing common-divisor coordinates gives the gcd saving;
   its positive gcd threshold automatically excludes degree-one parts.
2. The single-field subsum bound is at most `C*k^(-1/500000)` in the
   required upper-degree range. Complementing subsums and summing block
   numbers and indices gives the small-block saving.
3. Thinning the selected factors and applying the finite polynomial sieve
   gives an additive lower tail `3*exp(5)*exp(-H/16)` at count `H/16`.
   An Euler-product comparison bounds its selected prime mean by the
   corresponding harmonic mean, with a uniform additive loss of four.
4. Mertens' proved third theorem bounds the reciprocal mass of smooth
   integers, giving enough small degrees with a large prime divisor.
5. Pairing each multiple with its predecessor gives a uniform harmonic
   lower bound for nonmultiples. This supplies the simultaneous
   nondivisibility estimate.
6. The geometric unit-factor tail and the exact X-adic event give a
   logarithmic maximum-multiplicity cutoff, hence every fixed positive
   power cutoff eventually, with probability at most `3*n^(-4)`.

## Block systems and the range of the gcd hypothesis

The gcd estimate applies only to original parts at most `n/4`. The
formal argument therefore uses at least five eligible large parts, or
at least four eligible nondividing parts. It does not apply the small-part
gcd bound to an unbounded original factor degree.

For a candidate cycle, consider the union of blocks that it visits. These
unions are equal or disjoint. The length assumptions and small-part gcd
bound force different candidate unions to be disjoint. If such a union
is only partially filled by the candidate cycle, a second cycle occurs
there. Its original part, supplied by bounded merging, must exceed `n/4`:
otherwise the number of blocks visited is bounded by `M` times a permitted
gcd, contradicting the candidate's lower length bound. Consequently the
union has more than `n/4` points. At most three disjoint unions can have
this property.

In the middle block range there is at most one fully filled candidate
union, because the block size divides the length of every such candidate
and exceeds the gcd bound. Five candidates therefore give a contradiction.
In the last range, four candidates whose lengths are not divisible by the
block size are all partial, again a contradiction. Small block numbers
are excluded by the missing-subsum condition and one unique nondividing part.

[PermutationBlockOrbitGeometry](../TaylorGalois/PermutationBlockOrbitGeometry.lean),
[PermutationBlockMergingObstruction](../TaylorGalois/PermutationBlockMergingObstruction.lean),
[PermutationMergingPrimitivity](../TaylorGalois/PermutationMergingPrimitivity.lean),
and [PartitionBlockWitness](../TaylorGalois/PartitionBlockWitness.lean)
prove this argument from actual group blocks and actual merging data.
The limit of three problematic unions is proved internally.

## Isolated primes and a quantitative primitive-group theorem

The small-part gcd condition makes the eligible prime-carrying parts
unique and assigns distinct primes to them. At most three original parts
exceed `n/4`, and each has at most eight distinct prime factors exceeding
`n^(1/8)`. More than 24 selected small parts therefore supply an isolated
prime: it divides precisely one original part `d`, whose count is one,
and `4*d^2<n`.

The actual repeated-factor Frobenius lift gives an element of the
characteristic-zero Galois group with the bounded-merging partition.
An isolated prime above the multiplicity bound then produces a nonidentity
element moving exactly `d` roots.

[PrimitiveSmallSupport](../TaylorGalois/PrimitiveSmallSupport.lean) proves
for every primitive permutation group of degree `n>=40` that

```text
4 * (support(sigma).card)^2 < n, sigma != 1, sigma in G
    ==> alternatingGroup <= G.
```

The doubly transitive case uses the proved commutator argument. The other
case uses orbital graphs and distinguishers. A breadth-first predecessor
injection supplies the distinguished-edge count. At diameter at least
three, disjoint neighborhoods give the square bound; the short-diameter
case uses suborbits and the complement Moore bound. This is a direct finite
group proof and requires no classification-of-finite-simple-groups input.

## Sources and trust boundary

The random-polynomial strategy is based on Bary-Soroker, Koukoulopoulos
and Kozma, *Irreducibility of random polynomials: general measures*,
[arXiv:2007.14567](https://arxiv.org/abs/2007.14567), especially Sections 8,
11 and 12. The block argument above records the stronger candidate-count
form used in this formalization.

The primitive-group proof follows the elementary orbital-graph method in
L. Babai, *On the order of uniprimitive permutation groups*,
[updated manuscript](https://people.cs.uchicago.edu/~laci/papers/uni-update.pdf).
The graph and support arguments are new project proofs against the pinned
Mathlib group-action interfaces.

The Mertens input is the proved `Mertens.E₃.bound'` and product identity in
`PrimeNumberTheoremAnd.IEANTN.Mertens`, from the already pinned dependency
at revision `0f15a38c619298b5cd786d39a84dd4bb8997324c`. No external source
revision is changed. [NOTICE](NOTICE.md) records the imported development.

The final source-level build and transitive-axiom checks are recorded in
[VALIDATION](VALIDATION.md). A successful conditional theorem is not used
as evidence that its hypothesis has been proved: the complete final
statements are exposed in [Statements.lean](Statements.lean).
