# Factorial-family continuation — 15 December 2026

This note records the new unconditional results for bounded factorial
sections and fixed positive factorial shifts. It supplements
[FACTORIAL_FAMILIES.md](FACTORIAL_FAMILIES.md). The full other-frequency
conclusions of both bounded Mittag–Leffler families are now proved. The
sharp numerical cutoffs are developed further in the
[15 December sharp-cutoff note](FACTORIAL_SHARP_CUTOFFS.md): the first
family and second-family rational irreducibility are complete, with
numerical group ranges for steps `2,3,4,6,12`. For every positive
factorial shift, the full rational Galois-frequency triple is now
`(1,0,0)`, including every positive even shift. The elementary character
amplification and density proof is recorded in
[FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md). See also
[FACTORIAL_SHIFT_GALOIS.md](FACTORIAL_SHIFT_GALOIS.md) for the complete
shifted-Galois theorem map.

## Polynomials and quantifiers

All polynomial statements use the existing definition
`TaylorGalois.Mittag.sectionPoly`:

$$
P_{m,s,n,b}(X)=\sum_{j=0}^{n}\frac{b_jX^j}{(mj+s)!}\in\mathbb Q[X].
$$

The first Mittag–Leffler family has `s=0,m≥1`; the second has `s=1,m≥2`.
`Mittag.Bounded B b` means that every `b_j` is a nonzero integer,
`|b_j|≤B`, and `|b_0|=1`. The frequency theorems allow a different
coefficient row `b n : ℕ → ℤ` at each degree `n`, with one fixed bound
`B`. A single fixed coefficient sequence is included by taking the same
row at every degree.

The stronger rational irreducibility results need only `|b_0|=1`,
`b_n≠0`, and a fixed bound `|b_n|≤B`. Their internal integer multipliers
may be zero and need not be bounded. Every irreducibility statement is
over `ℚ`. Number-field statements concern the actual root-permutation
action of `P.map (algebraMap ℚ F)` for every fixed number field `F`.
The field is fixed before the degree tends to infinity; no uniform
cutoff over all number fields is asserted.

`Frequency.freq` counts degrees `3≤n≤N` and divides by `N`. Omitting the
first two degrees does not change any stated natural-density limit.

## Closed principal endpoints

All names in this table have namespace `TaylorGalois.Mittag`.

| Result | Declaration |
| --- | --- |
| First family, arbitrary fixed `B`, every `m>0`, every fixed number field: the other-label frequency tends to zero | `first_bounded_other_frequency_zero` |
| Second family, arbitrary fixed `B`, every `m≥2`, every fixed number field: the other-label frequency tends to zero | `second_bounded_other_frequency_zero` |
| Every fixed `m>0,s≥0,B`: rational irreducibility has density one, allowing arbitrary internal integer multipliers and independent rows | `general_irreducible_frequency_one` |
| Every fixed factorial shift `s≥0`: `Σ X^j/(j+s)!` is irreducible for a density-one set of degrees | `shifted_irreducible_frequency_one` |
| Every fixed positive shift `s>0`, over `ℚ`: the actual Galois group contains `A_n` for a density-one set of degrees | `shifted_alternating_containment_frequency_one` |
| Every fixed positive shift `s>0`, over `ℚ`: the other-label frequency tends to zero | `shifted_other_frequency_zero` |
| Every fixed odd shift, over `ℚ`: the symmetric, alternating, and other frequencies are exactly `(1,0,0)` | `shifted_symmetric_frequencies_of_odd` |
| First family with `|b_n|≤m`: irreducible in every positive degree, with arbitrary internal integer multipliers | `first_irreducible_of_leading_le_step` |
| First family with bounded rows: eventually irreducible, eventually contains the alternating group over each fixed field, and eventually has no other label | `first_bounded_eventually_irreducible`, `first_bounded_eventually_alternating`, `first_bounded_eventually_not_other` |
| Second family with `m≥3` and arbitrary fixed `B`: eventually irreducible, eventually contains the alternating group, and eventually has no other label, without exceptional degrees | `second_bounded_eventually_irreducible`, `second_bounded_eventually_alternating`, `second_bounded_eventually_not_other` |

The frequency results do not assume irreducibility, an exceptional-set
classification, a prime-window oracle, or a stronger Sylvester theorem.
In particular the second-family other-frequency theorem is unconditional
for all the parameters in its stated range, including `m=2`.

The fixed-shift polynomial is explicitly defined as
`shiftedExpSection s n = sectionPoly 1 s n (fun _ => 1)`. The new Galois
frequency conclusions above apply to this actual rational polynomial,
not merely to a formal cycle model or an auxiliary normalized polynomial.
The positive-shift containment result says that the group **contains**
`A_n`; it does not say that the exact alternating label has frequency
one. For odd shifts the exact symmetric label has frequency one and the
other two labels have frequency zero. These shifted conclusions are over
`ℚ`; the bounded Mittag–Leffler field quantifiers in the other rows remain
as stated.

## Explicit first-family ranges

Define

$$
C(B)=B\,(\max(B-2,0))!+B-1.
$$

The Lean definition `firstElementaryCutoff B` uses natural subtraction.
For the relevant `B≥1`, this is the displayed integer expression.

`first_irreducible_of_factorial_cutoff` proves irreducibility for every
positive `n` satisfying `mn≥C(B)`, with only the constant and leading
multiplier assumptions above. Let

$$
B_F=\min\{[F:\mathbb Q]+1,\ 2\,\mathrm{ramificationBound}(F)\}.
$$

`first_bounded_alternating_of_factorial_cutoff` proves actual alternating
containment when

$$
n\ge50,\qquad n\ge4m,\qquad n\ge2B,\qquad n\ge B_F,
\qquad mn\ge C(B).
$$

Thus the first family's every-degree conclusion is closed with an
additional explicit, generally larger cutoff. It is not presented as
the sharp Filaseta theorem.

The manuscript's original cutoff `N₁=max{50,4m,2B,B_F}` is proved
without that extra condition in two classes:

- `B≤5`, by `first_bounded_alternating_bound_le_five`;
- `B≤m`, by `first_bounded_alternating_bound_le_step`.

The first bound includes all steps, while the second allows arbitrarily
large multiplier bounds. `firstElementaryCutoff_le_fifty` proves the
numerical bound used for `B≤5`.

## Proof ingredients

### Local prime-power obstruction

`factor_tail_prime_power_dvd` in
[FactorialShiftedMultipliers](../TaylorGalois/FactorialShiftedMultipliers.lean)
is the common local Newton lemma. If a nonconstant rational factor has
degree `k`, then

$$
p>mk+s,\quad p^r\mid(mn+s)^{\underline{mk}}
\quad\Longrightarrow\quad p^r\mid |b_n|.
$$

Here the underline denotes a descending factorial. The proof uses only
integer coefficient valuation lower bounds, a unit constant multiplier,
and a nonzero leading multiplier. It therefore includes internal zero
coefficients. This closes the local Filaseta and Allen–Filaseta
obstructions, at shifts zero and one, and the local smoothness lemma for
every factorial shift.

For the first family, Sylvester–Schur supplies a prime above `mk` in the
last `mk` terms. The local lemma then proves `mk<|b_n|` for a factor of
degree at most `n/2`. This gives irreducibility when `|b_n|≤m` and forces
any reducible degree with `|b_n|≤B` to be `(B+1)`-smooth.

### An elementary eventual cutoff

[FactorialBlockDeletion](../TaylorGalois/FactorialBlockDeletion.lean)
proves that a block of `k` consecutive positive integers has a term all
of whose prime powers at primes `p≤k` divide `(k−1)!`. For a fixed
prime, two exceptional terms would give an excessive prime power
dividing a positive difference below `k`; this is impossible. Since
there are fewer than `k` such primes, one term remains.

If all prime powers at primes `p>k` dividing the block also divide a
fixed nonzero integer `A`, the remaining term divides `A(k−1)!`.
The resulting inequality, combined with `mk<|b_n|`, proves the cutoff
`C(B)` above. This argument is independent of the sharp consecutive
product estimates in Filaseta's paper.

### An additive prime-factor strengthening

[FactorialShiftPrimeBound](../TaylorGalois/FactorialShiftPrimeBound.lean)
and [FactorialShiftPrimeSupply](../TaylorGalois/FactorialShiftPrimeSupply.lean)
prove, for each fixed natural `s`,

$$
\text{eventually in }N,\quad
4s+300\le k\le N/2
\Longrightarrow
\exists p>k+s\text{ prime with }p\mid N^{\underline{k}}.
$$

The existing, proved Coder-Osman Sylvester–Schur binomial envelope is
adapted to the threshold `k+s`. Elementary prime counting gives
`3π(k+s)<k` when `k≥4s+300`. If no prime above that threshold divides the
block, the binomial estimates give `N²<k³`. In the range `4k≤N`, they
also give `k≤3s+3√N`. At `N≥s²` these imply `N<46656`.
For `4k>N`, the already proved prime-number theorem supplies a prime in
`(3N/4,N]`, which lies in the block and exceeds `k+s` once `N>4s`.

This is an eventual additive strengthening. It neither assumes nor
claims Hanson's sharper uniform `3k/2` bound or its finite exception list.
For general bounded leading multipliers, applying it with shift `s+B`
leaves only bounded-degree factors.

### Smooth-number counts and the shifted Galois window

[FactorialSmoothDensity](../TaylorGalois/FactorialSmoothDensity.lean) and
[FactorialAffineSmoothDensity](../TaylorGalois/FactorialAffineSmoothDensity.lean)
prove explicit bounds

$$
\#\{1\le n\le N:mn+s\text{ is }K\text{-smooth}\}
\le 2^{\pi(K-1)}\lfloor\sqrt{mN+s}\rfloor
$$

for `m>0`, where `K`-smooth means positive and with every prime divisor
strictly less than `K`. This yields density zero and a transfer theorem
for sets eventually contained in such an affine smooth set. General
irreducibility follows from the local obstruction and bounded factors.

For the second family,
[FactorialSecondPrimeSupply](../TaylorGalois/FactorialSecondPrimeSupply.lean)
uses the prime-number theorem in the fixed interval

$$
\frac n2<p\le\frac{2m+1}{4m}n.
$$

For all sufficiently large `n`, its prime satisfies every arithmetic
hypothesis of the previously proved `second_alternating_field_of_prime`.
Density-one irreducibility then gives other-frequency zero. This proves
an eventual window; it does not import the manuscript's numerical
Dusart or Nagura cutoff as an assumption.

### Actual inertia cycles for positive fixed shifts

The new chain defines the monic integer polynomial

$$
Q_{s,n}(X)=(n+s)!\sum_{j=0}^{n}\frac{X^j}{(j+s)!}
          =\sum_{j=0}^{n}(n+s)^{\underline{n-j}}X^j.
$$

Its rational irreducibility and splitting-field Galois order agree with
those of `shiftedExpSection s n`. The final group and frequency results
are transferred back to that original rational section.

At a prime `p`, if `n+s=kp+r`, `s≤kp`, and `r<p`, the reduction is exactly
`X^(kp-s)` times the ordinary monic exponential section of degree `r`.
The zero root has multiplicity `kp-s`, and every nonzero reduced root is
simple. Indeed the derivative at a nonzero reduced root `a` is `-a^n`.
These are polynomial identities over arbitrary fields of characteristic
`p`, with their full hypotheses proved in the actual applications.

For the local cycle statements the section is separable, the shift is
strictly between zero and the chosen prime, and `n+s` is less than the
square of that prime. The long cycle also requires `2≤p-s`.

The internal Newton edge at a prime `q` with `2q≤n+s<3q` forces `q` to
divide the order of actual inertia. Every inertia permutation is supported
on at most `2q-s<2q` roots. Cauchy's theorem and the prime-order support
criterion then supply one actual `q`-cycle.

At a prime `p` with `p≤n+s<2p`, the initial Newton denominator is `p-s`.
It divides an actual inertia orbit length. The zero reduction fiber has
exactly `p-s` roots, so that entire fiber is one orbit; every other root
is fixed. Since all these orbits are smaller than `p`, the normal wild
inertia kernel fixes every root. Faithfulness in the exact splitting field
makes that kernel trivial. Cyclic tame inertia then supplies one actual
`(p-s)`-cycle. Neither cycle is an assumed theorem input in the final
shifted-section endpoints.

The proved prime-number theorem supplies both prime windows for every
sufficiently large degree and each fixed shift. The two cycles exclude
nontrivial block systems, and Jordan's theorem gives alternating
containment. For odd `s`, the long cycle has even length and therefore
is an odd permutation, giving the full symmetric group. Combining this
with density-one irreducibility proves the three new frequency rows.
The detailed declaration list and exact local numerical assumptions are
in [FACTORIAL_SHIFT_GALOIS.md](FACTORIAL_SHIFT_GALOIS.md).

### Eventual every-degree result for second-family steps at least three

[FactorialSecondDeletion](../TaylorGalois/FactorialSecondDeletion.lean)
proves the deletion bound with threshold `k+1` whenever `k≥3`.
There are fewer than `k` primes at most `k+1`, because `4` is composite.
Thus a bounded leading multiplier bounds the endpoint of any block of
bounded length at least three satisfying the local shifted obstruction.

Every factor of a section with step `m≥3` expands under `X↦X^m` to a
factor of degree at least three. Combining the preceding observation
with the bounded-factor theorem excludes all factors eventually.
[FactorialSecondEventual](../TaylorGalois/FactorialSecondEventual.lean)
therefore proves eventual irreducibility and eventual alternating
containment, with no exceptional degrees, for every `m≥3` and fixed `B`.
This is an eventual statement; its onset is not identified with `N₂`.
For `m=2`, the complete density-zero other-label result still holds, but
the new eventual every-degree assertion is not claimed.

## Current boundaries after the 15 December continuation

The first-family theorem at `N₁` now holds for every multiplier bound.
Second-family rational irreducibility holds throughout the sharp range;
for `m≥3` the exceptional set is removed entirely. The group theorem
at the original numerical cutoff is complete for steps two and three,
and a stronger cutoff is proved for steps four, six and twelve.
[FACTORIAL_SHARP_CUTOFFS](FACTORIAL_SHARP_CUTOFFS.md) gives the current
statements. The general second-family numerical group cutoff outside
those five steps still needs the specified narrow prime interval.

The full rational symmetric-frequency-one theorem is now complete
for every positive factorial shift, including even shifts and degrees
divisible by four. The proof combines the actual local discriminant
pair condition, uniform square-class fiber bounds and arbitrary-power
amplification of the existing quadratic-character correlations.
The final endpoint is `Mittag.shifted_symmetric_frequencies` in
[FactorialShiftGaloisComplete](../TaylorGalois/FactorialShiftGaloisComplete.lean).
See [FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md) for the complete
argument and [FACTORIAL_SQUARE_CLASS_FIBERS](FACTORIAL_SQUARE_CLASS_FIBERS.md)
for its arithmetic counting input. No numerical starting degree or
arbitrary-number-field version of this shifted symmetric-frequency
statement is asserted.

## Verification

The initial seventeen factorial-family modules and seventeen modules in
the first shifted-Galois chain were each checked with the pinned Lean toolchain
and project dependencies, including the final group and frequency
assemblies. Their proofs contain no `sorry`, new axioms, `native_decide`, or external arithmetic
oracle. The prime-number-theorem input is the existing proved
`PrimeSupply.eventually_primes_product`; the binomial envelope is the
already vendored, attributed Sylvester–Schur development.
