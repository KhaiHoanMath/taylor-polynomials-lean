# Galois groups for fixed positive factorial shifts

## Verification status

All seventeen new shifted-Galois modules have compiled with the pinned
Lean toolchain, including the actual Newton, reduction and inertia
constructions, the independent permutation criterion, and the final
unconditional group and frequency endpoints. They also received an
independent mathematical review. The whole-library integration and
transitive-axiom checks are recorded in [VALIDATION](VALIDATION.md).

## Exact scope of the endpoints

Write

\[
E_{s,n}(X)=\sum_{j=0}^{n}\frac{X^j}{(s+j)!},\qquad s\in\mathbb N.
\]

All statements here concern the actual rational polynomial
`Mittag.shiftedExpSection s n` and its Galois action on the roots in its
splitting field. They do not assume an abstract cycle or a Galois-group
classification.

The declarations in
[`FactorialShiftGaloisGroup.lean`](../TaylorGalois/FactorialShiftGaloisGroup.lean)
give the following checked conclusions:

| Hypotheses | Conclusion | Declaration in `TaylorGalois.Mittag` |
|---|---|---|
| `0 < s`, the displayed prime-window certificate, and irreducibility of `E_{s,n}` | Alternating containment; full symmetry if `s` is odd | `shifted_group_of_prime_windows` |
| A fixed `0 < s` | Every sufficiently large irreducible section has alternating containment | `shifted_eventually_alternating_of_irreducible` |
| A fixed odd `s` | Every sufficiently large irreducible section has the full symmetric group | `shifted_eventually_symmetric_of_irreducible` |

The declarations in
[`FactorialShiftGaloisFrequency.lean`](../TaylorGalois/FactorialShiftGaloisFrequency.lean)
combine these statements with the already proved density-one
irreducibility of every fixed shift:

| Shift | Frequency conclusion | Declaration in `TaylorGalois.Mittag` |
|---|---|---|
| Every fixed `s > 0` | Alternating **containment** has frequency one | `shifted_alternating_containment_frequency_one` |
| Every fixed `s > 0` | The other-group frequency is zero | `shifted_other_frequency_zero` |
| Every fixed odd `s` | The exact symmetric-group frequency is one | `shifted_symmetric_frequency_one_of_odd` |
| Every fixed odd `s` | The exact alternating-group frequency is zero | `shifted_alternating_frequency_zero_of_odd` |
| Every fixed odd `s` | The full triple is `(1,0,0)` | `shifted_symmetric_frequencies_of_odd` |

Alternating containment has a different meaning from equality with the
alternating group. In particular, the first row of this table does not
assert alternating-group frequency one.

## The two actual inertia cycles

The monic integral normalization is

\[
F_{s,n}(X)=(n+s)!E_{s,n}(X)
 =\sum_{j=0}^{n}\frac{(n+s)!}{(s+j)!}X^j.
\]

[`FactorialShiftGaloisPolynomial.lean`](../TaylorGalois/FactorialShiftGaloisPolynomial.lean)
proves this equality, monicity, and the degree. Multiplication by the
nonzero rational constant preserves irreducibility and separability.
[`FactorialShiftGaloisScaling.lean`](../TaylorGalois/FactorialShiftGaloisScaling.lean)
also transfers alternating containment and full symmetry back to the
rational section, using the equality of its splitting-field degree with
that of the integral normalization.

For a prime `q` with

```text
s < q
2*q ≤ n+s < 3*q
n+s < q^2
```

the Newton polygon has an edge of length `q` and denominator `q`.
Its local consequence is that `q` divides the inertia-group order.
Reduction modulo `q` has a zero root of multiplicity `2*q-s`, while
every nonzero reduced root is simple. Inertia fixes the roots reducing
to those simple nonzero roots. Cauchy's theorem therefore yields an
element of order `q` moving fewer than `2*q` roots, so it is one
`q`-cycle. This is the actual root permutation constructed in
[`FactorialShiftGaloisPrimeCycle.lean`](../TaylorGalois/FactorialShiftGaloisPrimeCycle.lean).

For a prime `p` with

```text
s < p
p ≤ n+s < 2*p
n+s < p^2
2 ≤ p-s
```

the initial Newton edge has length `p-s` and denominator `p-s`.
The zero reduction fiber is one inertia orbit of that size, and all
other roots are fixed. Every inertia orbit has fewer than `p` elements.
The normal wild inertia subgroup is a `p`-group, so it fixes all these
orbits; faithfulness makes that subgroup trivial. The tame quotient is
cyclic. A generator consequently acts as a single `(p-s)`-cycle, with
all other roots fixed. This construction is in
[`FactorialShiftGaloisLongCycle.lean`](../TaylorGalois/FactorialShiftGaloisLongCycle.lean).

The strict inequalities `2*q-s < 2*q` and `p-s < p` use `s > 0`.
The zero shift is excluded from the new group endpoints and is covered
by the separate ordinary-exponential development.

## Primitivity, Jordan's theorem, and parity

Let a transitive subgroup of `S_n` contain the two single cycles above.
The prime supply also ensures

```text
n < 3*q
q+3 ≤ n
n < 2*(p-s)
p-s < n.
```

For a proper nontrivial block of size `m`, the prime cycle rules out
`m < q`: a cycle longer than the block would force `m` to divide the
prime `q`. Thus `q ≤ m`. The inequality `n < 3*q` then forces the block
system to have exactly two blocks, so `n = 2*m`. But the long cycle has
length strictly between `m` and `2*m`, and its length must be divisible
by `m`. This contradiction proves primitivity.

The `q`-cycle fixes at least three points. The proved prime-cycle form
of Jordan's theorem therefore gives alternating containment. If `s`
is odd, `p` is odd as well: `s > 0` and `2 ≤ p-s` exclude `p = 2`.
Consequently `p-s` is even, so the long cycle is an odd permutation.
Alternating containment together with that odd element gives `S_n`.

## Prime supply and passage to frequencies

The proved prime number theorem supplies, for all sufficiently large
`n` at each fixed `s`, primes in the intervals

\[
\frac{2n}{5}<q\le\frac{9n}{20},\qquad
\frac{3n}{4}<p\le\frac{7n}{8}.
\]

All the displayed numerical conditions follow once `n ≥ 100*(s+1)`.
The prime-number-theorem step is eventual; the development does not
claim an explicit universal starting degree for these two intervals.
The named certificate is `ShiftedGaloisPrimeWindows`, supplied by
`eventually_shifted_galois_prime_windows`.

The frequency proof uses
[`FactorialShiftIrreducible.lean`](../TaylorGalois/FactorialShiftIrreducible.lean):
reducible sections eventually have a bounded-degree factor, and the
associated shifted smooth-number condition has density zero. Thus the
failure of the appropriate group conclusion is eventually contained
in a density-zero set. This proves density-one conclusions without
assuming eventual irreducibility in every degree.

For arbitrary positive shifts, alternating containment leaves only
`A_n` and `S_n` in sufficiently large degree; the discriminant-square
criterion supplies the two cases and gives other-frequency zero.

## Remaining boundary

For **even positive shifts**, these endpoints give alternating
containment in density one and other-frequency zero. The argument
does not yet prove that symmetric-group frequency is one or that
exact alternating-group frequency is zero. The additional
discriminant nonsquareness argument needed for Weinbaum's full
`(1,0,0)` statement at those shifts remains to be formalized.

In [Weinbaum's paper, §4](https://arxiv.org/html/2610.26873v2#S4),
discriminant signs handle degrees congruent to `2` or `3` modulo `4`;
a local angular-component calculation handles degrees congruent to
`1`. The remaining class, divisible by `4`, uses a zero-density estimate
for Dirichlet `L`-functions. These additional arguments are not part of
the present shifted-group chain.

This is a rational Galois-group statement. No arbitrary-number-field
extension of the shifted symmetric-frequency conclusion is asserted.

## Check targets

The group and frequency targets are:

```sh
lake build TaylorGalois.FactorialShiftGaloisPrimitive
lake build TaylorGalois.FactorialShiftGaloisPrimeSupply
lake build TaylorGalois.FactorialShiftGaloisGroup
lake build TaylorGalois.FactorialShiftGaloisFrequency
```

All these targets have passed individually, together with their new
local prerequisites. The development uses ordinary Lean proofs and
introduces no `sorry`, new axiom, or `native_decide` call.
