# Further random-polynomial estimates and exact remaining scope

**Completion update, 14 December 2026.** The former remaining probability
input is now proved in `RandomGaloisProbability.fourPrimeEstimate`.
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) gives the final
statements, proof chain and scope. This note preserves the preceding
stage of the development; descriptions below of an outstanding Galois
estimate record that earlier stage.


This note continues [RANDOM_POLYNOMIALS.md](RANDOM_POLYNOMIALS.md).
The model is the actual monic integer polynomial

$$
F_n(X)=X^n+\sum_{j=0}^{n-1}a_jX^j,
\qquad a_j\in\{1,\ldots,L\},
$$

with independent coefficients of law `p`. Its finite event mass is the
sum of the corresponding products of the coefficient probabilities.
No independence between reductions at different primes is assumed.
The mathematical reference is Bary-Soroker, Koukoulopoulos and Kozma,
[*Irreducibility of random polynomials: general measures*](https://arxiv.org/abs/2007.14567).

## Small integer factors

The public endpoint
`RandomPolynomial.positive_law_small_integer_factor_eventually` in
[RandomSmallIntegerFactors](../TaylorGalois/RandomSmallIntegerFactors.lean)
proves, for every `L ≥ 2` and every strictly positive normalized law,

$$
\Pr\bigl(\exists J\mid F_n:\ J\text{ monic and irreducible over }\mathbb Q,
\quad\deg J\le\lfloor n^{1/10}\rfloor\bigr)
\le 9n^{-1/10}
$$

for all sufficiently large `n`. Here `J` has integer coefficients;
irreducibility ensures positive degree. The starting degree can depend
on the law. The endpoint `positive_law_small_integer_factor_power_bound`
absorbs the initial interval into a constant and holds for every `n ≥ 1`.
There is no `FourierTest`, Mahler-measure, or concentration hypothesis.

The proof splits the factor event into cyclotomic and noncyclotomic
parts. The former has an eventual bound `8 n^(-1/10)`, obtained from a
modulus-uniform explicit Fourier gap. For the latter, the quantitative
Mahler gap yields a root outside the unit circle. Sparse coefficient
positions are uniquely determined by divisibility once the remaining
coefficients are fixed. The resulting weighted probability bound beats
the finite count of possible integer factors by every inverse power.

The quantitative Mahler theorem is an attributed port from Constantin
Kogler's Odlyzko–Poonen formalization. Its 57-module source closure is
replayed under this repository's existing Lean and Mathlib versions.
[The provenance note](odlyzko_poonen/SOURCE.md) records the source commit,
BSD Zero Clause license, exact compatibility patch, and source hashes.
The interval-law probability argument is proved in the new project
modules; no binary-law probability theorem is substituted.

## Smooth-part concentration and the full finite common-degree sieve

The smooth part retains all multiplicities. Write `B` for the part of
one reduction supported on unit-constant irreducibles of degree at most
`ell`, and `Delta` for the actual joint averaged discrepancy at cutoff `m`.
The finite estimates include:

| Statistic | Proved upper bound | Degree conditions |
| --- | --- | --- |
| `Omega(B)-omega(B) ≥ 2t` | `(3/4)^t + Delta` | `2 ell t ≤ m` |
| `tau(B) > ell^(18/25)` | `(400/199) ell^(-1/40000) + 2 Delta` | `log ell ≥ 1000`, `2 ell floor(log ell/200) ≤ m` |
| `deg B ≥ ceil(ell log ell/100)` | `C ell^(-3/5) + Delta` | `ell ≥ 800`, `ceil(ell log ell/100)+ell ≤ m` |

Here `C = exp(20+200 exp 200)` is an absolute constant. The multiplicity
bound produces actual square divisors. The degree bound uses a tilted
Euler product and Rankin's inequality. The corresponding modules are
`RandomMultiplicityTail`, `RandomSmoothDivisorTail`, and
`RandomSmoothDegreeTail`.

[RandomCommonDegree](../TaylorGalois/RandomCommonDegree.lean) proves the
complete finite core of BSK Lemma 9.4. For `r` residue fields, smooth
degree cap `s`, divisor-count cap `T`, Brun order `v`, and target degrees
`k_i`, the regular common-degree event has mass at most

$$
2^{r+1}T^r
 \prod_i\prod_{P\in\mathcal P_{q_i}(\ell)}(1-q_i^{-\deg P})
 +(2v+1)T^{2r}2^{2v}\Delta_{\mathbf q}(n;m).
$$

The hypotheses are `s+2v ell ≤ k_i`, `s+k_i+2v ell ≤ m` for every
coordinate, and `6r(1+log ell) ≤ 2v+1`. The prescribed divisors are monic
and have nonzero constant coefficient; their degrees `k_i` may differ.
Only nonnegative coefficient weights are needed for this finite mass bound.
Smooth regularity is a restriction
inside the event. Its probability is controlled by the preceding tail
bounds, rather than assumed. Exact uniform monic-multiple counts and
the smooth reciprocal sum retain the full Euler product. The proved
multiplicity bound for the modulus map gives `T^(2r) 2^(2v)` on the
actual discrepancy error.

For four fields and `ell ≥ 1`, the choices `T=ceil(ell^(18/25))` and
`v=ceil(12(1+log ell))` give a main term at most
`8192 ell^(-28/25)` and an error coefficient at most
`6912 exp(26) ell^31`. The window argument charges each smooth-regularity
failure once per window, while retaining every possible X-adic degree
shift. `RandomDyadicWindows` supplies the exact covering and weighted
union bound. The cutoff and degree-budget estimates are uniform in the
window index.

## Unconditional rational irreducibility

[RandomIrreducibility](../TaylorGalois/RandomIrreducibility.lean) assembles
the preceding estimates with the proved rapid averaged-discrepancy supplier.
For the uniform law on the positive alphabet `{1,...,L}`, with `L ≥ 35`, it proves

$$
\Pr(F_n\text{ reducible over }\mathbb Q)
\le A n^{-1/1{,}000{,}000}
$$

for all sufficiently large `n`. For every `L ≥ 26`, a strictly positive
normalized law satisfying the same conclusion is constructed. The fixed
coefficient is

$$
A=13+4\bigl(C+400/199+3\bigr)+8192+6912e^{26},
\qquad C=\exp(20+200e^{200}).
$$

The starting degree is existential and may depend on the law. The small
exponent and large constant are the output of the formalized estimates;
no optimality is asserted.

The public finite-law endpoints are
`uniform_law_irreducibility_eventually` and
`exists_positive_law_irreducibility`. The corresponding
`uniform_law_iid_irreducibility_eventually` and
`exists_positive_law_iid_irreducibility` statements concern the actual
infinite iid word measure and its monic Taylor rows. Their proof uses the
exact coefficient-reversal identity in `RandomMonicRowBridge`.
These endpoints have no `FourPrimeEstimate`, `UniformEstimate`,
discrepancy, or small-factor premise.

The intermediate theorem `positive_law_fourPrime_irreducibility_eventually`
works for any positive normalized law satisfying the explicit `FourierTest`.
The two closed law statements discharge that test using the existing
certificates. The proof pays the X-adic error once globally, the smooth
regularity error once per dyadic window, and then sums the actual
common-degree estimates. No independence between reductions is needed.

## Full Frobenius merging

[RandomFrobeniusMerging](../TaylorGalois/RandomFrobeniusMerging.lean)
proves BSK Lemma 11.3 for an actual monic integer polynomial `f`
separable over the rationals. Its reduction is allowed repeated factors.
Let `rho_p(f)` be the multiset of degrees of its normalized irreducible
factors modulo `p`, with multiplicity. If every factor multiplicity is
at most `M`, the theorem constructs an element of the canonical Galois
permutation image whose full cycle partition is an `M`-merging of
`rho_p(f)`.

An `M`-merging replaces a block of at most `M` equal parts by their sum;
it cannot merge unequal factor degrees. The full cycle partition includes
fixed-point parts of size one. Mathlib's `cycleType` alone omits them.

The proof labels characteristic-zero roots by residue-field roots, with
fiber cardinalities equal to their root multiplicities. A lifted Frobenius
acts compatibly with the residue Frobenius. Each orbit period is therefore
the factor degree times a positive fiber multiplier bounded by `M`.
The theorem assembles the complete multiset identity.

`PermutationInvariantPartition` proves that every invariant subset size
is a subsum of the original factor-degree multiset. `PermutationBlockUnion`
and `PermutationBlockObstruction` apply this to cyclic unions of blocks.
The resulting primitive-action criterion is connected to actual modular
factorizations in `RandomGaloisCertificates`.

`PermutationIsolatedCycle` proves that a prime isolated in one factor
degree, and larger than the merging bound, gives a nonidentity group
element supported on exactly that many roots. Its alternating-group
corollary explicitly assumes **double transitivity** and the checked
quarter-degree support bound.

[RandomGaloisPrimeCertificates](../TaylorGalois/RandomGaloisPrimeCertificates.lean)
adds a primitive-action criterion when the isolated factor degree is
itself a prime `q`. It requires that `q` occur exactly once in the full
factor-degree multiset, that every factor degree divisible by `q` equal
`q`, that the multiplicity bound satisfy `M<q`, and that `q+3≤deg f`.
These conditions produce a genuine `q`-cycle, so the proved primitive
Jordan theorem applies without a double-transitivity hypothesis. A
second endpoint supplies primitivity from the actual modular
block-obstruction certificates. This deterministic special case does
not supply the general probability argument below.

## Remaining Galois-probability work

The full bounded-alphabet deductions still retain `FourPrimeEstimate`.
The rational irreducibility theorem is complete, but the assertion that
the Galois group is alternating or symmetric with polynomially small
failure probability still needs proof.

The remaining route in BSK Sections 11–12 needs lower-tail concentration
for selected additive factor statistics, the relevant partition-anatomy
events, and the general quantitative permutation-group argument. The
primitive-group minimal-degree bound used there is not supplied by the
repository's doubly-transitive small-support theorem. All hypotheses of
the proved finite group criteria remain explicit.

These are formalization gaps in the route to the cited theorem. They
are not claims that the cited mathematical theorem is unproved. The
whole-library axiom audit checks all new project and imported declarations,
but an axiom audit does not remove a hypothesis from a theorem's type.
