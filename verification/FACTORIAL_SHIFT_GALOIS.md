# Galois groups for fixed positive factorial shifts

## Verification status

The positive-shift development now proves the full rational Galois-frequency
triple `(1,0,0)` for every fixed `s > 0`, including the even positive shifts.
The actual inertia constructions, real-root and local discriminant arguments,
square-class counting, elementary character amplifier, density assembly, and
final frequency endpoint have passed their individual Lean target checks.

The final declaration is `Mittag.shifted_symmetric_frequencies` in
[FactorialShiftGaloisComplete](../TaylorGalois/FactorialShiftGaloisComplete.lean).
Its only mathematical parameter hypothesis is `0 < s`.
[FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md) gives the complete
proof of the formerly remaining degree class and credits
[Weinbaum's Theorem 1.1](https://arxiv.org/html/2610.26873v2).
The implementation uses elementary character amplification in place of the
paper's final Dirichlet L-function zero-density argument.

Individual target checks, the complete library build, transitive axiom audit,
and external-source provenance are separate gates. Their recorded status and
source revision are maintained in [VALIDATION](VALIDATION.md). This scope note
does not substitute for that build and audit record.

## Exact scope of the endpoints

Write

\[
E_{s,n}(X)=\sum_{j=0}^{n}\frac{X^j}{(s+j)!},\qquad s\in\mathbb N.
\]

All Galois conclusions here concern the actual rational polynomial
`Mittag.shiftedExpSection s n` and the Galois action on its roots in a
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

## The complete frequency endpoint

The final module combines the earlier odd-shift theorem with the new
even-shift square-discriminant density theorem:

| Hypothesis | Checked conclusion | Declaration in `TaylorGalois.Mittag` |
| --- | --- | --- |
| Every fixed `s > 0` | Nonsymmetric sections have frequency zero | `shifted_nonsymmetric_frequency_zero` |
| Every fixed `s > 0` | Full symmetric frequency one | `shifted_symmetric_frequency_one` |
| Every fixed `s > 0` | Exact alternating frequency zero | `shifted_alternating_frequency_zero` |
| Every fixed `s > 0` | Full frequency triple `(1,0,0)` | `shifted_symmetric_frequencies` |

These conclusions concern the original rational polynomial and its existing
`Means.S`, `Means.A`, and `Means.O` labels. They assert existence of the actual
limits. No irreducibility, splitting-field cycle certificate, or
character-estimate hypothesis remains in the final theorem type.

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

For arbitrary positive shifts, every sufficiently large irreducible
section has alternating containment and hence group `A_n` or `S_n`.
The discriminant-square criterion supplies the two cases, and
density-one irreducibility gives other-frequency zero.

## Real roots, complex conjugation, and the two new degree classes

For every shift `s : ℕ`, the new real-polynomial development proves:

- If `n` is even, the real root multiset of `E_{s,n}` is empty.
- If `n` is odd, that multiset has cardinality at most one.
- Under separability, the number of distinct real roots is exactly `n % 2`.

The first two statements need no irreducibility or separability assumption.
For `s = 0`, the even Taylor polynomial is positive on the real line: on
negative arguments, the Lagrange remainder of the exponential Taylor
expansion has the required negative sign. For successive shifts, the
identity

\[
\bigl(X^{s+1}E_{s+1,n}(X)\bigr)'=X^sE_{s,n}(X)
\]

and the multiplicity-aware Rolle bound show that shifting cannot increase
the number of nonzero real roots. All constant terms are nonzero.

Complex conjugation is constructed as an actual Galois permutation on the
complex roots. Under separability, its support has cardinality
`n - n % 2`, and its sign is

\[
(-1)^{\lfloor n/2\rfloor}.
\]

Under the same separability hypothesis in positive degree, the discriminant
is nonzero, and its real sign
is therefore positive when `n % 4` is `0` or `1` and negative when it is
`2` or `3`. The positive-sign proof uses the Vandermonde determinant fixed
by complex conjugation; the negative-sign proof uses the discriminant
square criterion over the reals. Positivity is not asserted to imply a
rational square.

| Checked statement | Declaration in `TaylorGalois.Mittag` |
|---|---|
| Exact real-root count under separability | `shiftedExpSection_real_card` |
| Exact conjugation sign under separability | `shiftedConjugation_sign` |
| Nonzero discriminant in positive separable degree | `shifted_discr_ne_zero` |
| Positive discriminant in degrees `0,1 mod 4` | `shifted_discr_pos_of_zero_one_mod_four` |
| Negative discriminant in degrees `2,3 mod 4` | `shifted_discr_neg_of_two_three_mod_four` |
| Real-square criterion expressed by the conjugation sign | `shifted_real_discr_square_iff` |
| Rational discriminant nonsquareness in degrees `2,3 mod 4` | `shifted_discr_nonsquare_of_two_three_mod_four` |

Combining this nonsquareness with the existing actual alternating
containment proves a full symmetric-group result in the two residue
classes. For every fixed `s > 0` and every `r` with
`r % 4 = 2 ∨ r % 4 = 3`, the sequence

\[
k\longmapsto E_{s,4k+r}
\]

has frequency triple `(1,0,0)`. The declaration is
`shifted_parity_subsequence_frequencies`; the three individual frequency
statements and the zero frequency of nonsymmetric terms are also exported.
These are ordinary natural frequencies in the progression parameter `k`.
They apply to every even positive shift as well as to the odd shifts,
and form part of the later full-sequence frequency-one proof.

## Local discriminants and the degree-one class

The integral normalization satisfies the exact derivative identity

\[
X F_{s,n}'(X)=(X-s)F_{s,n}(X)-X^{n+1}+sF_{s,n}(0).
\]

The corresponding resultant identity is proved in
[`FactorialShiftDiscriminantResultant.lean`](../TaylorGalois/FactorialShiftDiscriminantResultant.lean).
The local square-class calculation uses an actual coprime factorization
over the p-adic integers. It starts from the proved reduction

\[
\overline{F_{s,n}}=X^{p-s}G_r,
\qquad n+s=p+r,\quad s<p,\quad r<p,
\]

where \(G_r\) is the ordinary monic Schur exponential polynomial. The
constant coefficient of \(G_r\) is \(r!\ne0\) modulo \(p\), so these two
factors are coprime. Hensel lifting produces monic polynomials \(g,h\)
with degrees \(p-s,r\), reductions \(X^{p-s},G_r\), and
\(F_{s,n}=gh\). The factor \(g\) is Eisenstein: the proof computes the
valuation of the actual constant coefficient of \(F_{s,n}\).

The coprime Hensel lifting proof is adapted from Naganori Yamaguchi's
[NYLL](https://github.com/n-yamaguchi-0729/NYLL), pinned at revision
`62bbd45d58434d117905b0afd54fd487db8dd101`. Its attribution,
Apache-2.0 license, exact upstream hashes, and compatibility patch are in
[`shift_hensel/SOURCE.md`](shift_hensel/SOURCE.md). The checker
`python3 verification/check_shift_hensel.py` reconstructs the three
upstream sources byte for byte. No Hensel factorization is supplied as
an extra hypothesis to the family theorems.

The local calculation combines three proved identities:

\[
\begin{aligned}
\operatorname{disc}(gh)
 &=\operatorname{disc}(g)\operatorname{disc}(h)
   \operatorname{Res}(g,h)^2,\\
\operatorname{disc}(g)&=p^{m-1}u,\qquad m=p-s,\\
\overline u&=(-1)^{m(m-1)/2}m^m b^{m-1},
\qquad b\ne0,\\
\operatorname{disc}(G_r)&=(-1)^{r(r-1)/2}(r!)^r.
\end{aligned}
\]

The resultant is a unit. The tame formula comes from an explicit
Sylvester determinant with its divisible rows factored out. Consequently
its proof remains valid when reduction causes a derivative to lose
degree. The product-discriminant identity is also proved with explicit
degree padding rather than assuming a characteristic-zero derivative
identity after reduction.

For even \(s>0\), every prime \(p>s\) is odd. Writing
\(\operatorname{disc}(F_{s,n})=p^{p-s-1}U\), the two local square classes
are:

| Degree class | Proved residue formula, for some nonzero \(c\in\mathbf F_p\) | Declaration in `TaylorGalois.Mittag` |
|---|---|---|
| \(n\equiv1\pmod4\) | \(\overline U=-s c^2\) | `shiftedExpIntegral_discr_local_one_mod_four` |
| \(n\equiv0\pmod4\) | \(\overline U=s(r!)c^2\) | `shiftedExpIntegral_discr_local_zero_mod_four` |

The exponent \(p-s-1\) is even. A rational square discriminant therefore
forces the displayed residue factor to be a square in \(\mathbf F_p\).
For the first row, quadratic reciprocity proves that \(-s\) is a
nonsquare whenever

\[
p\equiv-1\pmod{4s}.
\]

The existing prime number theorem in a fixed arithmetic progression
supplies such a prime in \((3n/4,7n/8]\) for every sufficiently large
\(n\), at fixed \(s\). These inequalities imply
\(s<p\), \(p\le n+s<2p\). Thus every sufficiently large actual
normalized polynomial of degree \(1\pmod4\) has nonsquare rational
discriminant, without an irreducibility assumption.

The theorem is
`shifted_eventually_integral_discr_nonsquare_one_mod_four` in
[`FactorialShiftDiscriminantPrime.lean`](../TaylorGalois/FactorialShiftDiscriminantPrime.lean).
Combining it with alternating containment and the actual splitting-field
normalization bridge gives
`shifted_eventually_symmetric_one_mod_four_of_even` in
[`FactorialShiftGaloisOneFour.lean`](../TaylorGalois/FactorialShiftGaloisOneFour.lean).
That module then joins the three nonzero residue classes into
`shifted_eventually_symmetric_of_nonzero_mod_four`.

[`FactorialShiftDiscriminantScaling.lean`](../TaylorGalois/FactorialShiftDiscriminantScaling.lean)
also proves directly from resultants that, for a nonzero scalar \(c\)
and a positive-degree polynomial \(f\),

\[
\operatorname{disc}(cf)=c^{2(\deg f-1)}\operatorname{disc}(f).
\]

Thus the factorial normalization preserves discriminant squareness.
The theorem `shifted_integral_discr_square_iff` needs no separability
hypothesis. Its corollary
`shifted_eventually_discr_nonsquare_one_mod_four` states the eventual
nonsquareness conclusion directly for the original \(E_{s,n}\).

## Intermediate progression frequencies and the global lower bound

For every fixed \(s>0\) and every \(r\not\equiv0\pmod4\), the actual
sequence

\[
k\longmapsto E_{s,4k+r}
\]

has exact frequency triple \((1,0,0)\). This is
`shifted_nonzero_mod_four_subsequence_frequencies` in
[`FactorialShiftGaloisThreeQuarters.lean`](../TaylorGalois/FactorialShiftGaloisThreeQuarters.lean).
The individual symmetric, alternating, other-group, and nonsymmetric
frequency limits are exported too.

The same module proves that the set of symmetric sections whose degrees
are not divisible by four has natural density exactly \(3/4\):
`shifted_symmetric_nonzero_mod_four_frequency_three_quarters`.
It follows that, for every \(\varepsilon>0\), eventually

\[
\operatorname{freq}\{n:\operatorname{Gal}(E_{s,n})=S_n\}(N)
>\frac34-\varepsilon.
\]

The exact declaration is
`shifted_symmetric_frequency_lower_three_quarters`. This is a lower
natural-density statement obtained before the final class is treated.
The complete theorem additionally proves convergence of the full-sequence
symmetric frequency to one.

## Square-discriminant pairs in degree zero modulo four

Fix an even positive shift `s`. The second local formula provides an
local obstruction in degree zero modulo four. If \(n\equiv0\pmod4\) and the rational discriminant of
\(F_{s,n}\) is square, then for every prime \(p\) with
\(s<p\) and \(p\le n+s<2p\), writing \(r=n+s-p\),

\[
s\,r!\quad\text{is a square modulo }p.
\]

This is `shifted_integral_square_discr_zero_mod_four_test` in
[`FactorialShiftDiscriminantZeroFour.lean`](../TaylorGalois/FactorialShiftDiscriminantZeroFour.lean).

Suppose both \(n\) and \(n+h\) are divisible by four and both actual
normalized rational discriminants are squares. For every prime in the
common interval

\[
s<p,\qquad p\le n+s,\qquad n+h+s<2p,
\]

the two local tests may be divided. The result is

\[
\prod_{j=1}^{h}(n+s+j)
\quad\text{is a nonzero square modulo }p,
\]

or equivalently

\[
\left(\frac{\prod_{j=1}^{h}(n+s+j)}p\right)=1.
\]

These are `shifted_square_discriminant_pair_residue` and
`shifted_square_discriminant_pair_legendre` in
[`FactorialShiftDiscriminantPairs.lean`](../TaylorGalois/FactorialShiftDiscriminantPairs.lean).
The input polynomials are the actual \(F_{s,n}\) and \(F_{s,n+h}\);
there is no hypothesized discriminant formula or abstract character-bias
oracle.

The scaling module exports the corresponding conclusions for the
original rational sections as
`shifted_section_square_discr_zero_mod_four_test` and
`shifted_section_square_discriminant_pair_legendre`. These statements
also require no separability or irreducibility hypothesis.

[`FactorialShiftDiscriminantExamples.lean`](../TaylorGalois/FactorialShiftDiscriminantExamples.lean)
checks concrete nonsquare-discriminant instances at \((s,n)=(2,5)\),
\((4,29)\), and \((2,4)\). The first example has a degree-zero
unramified factor; the second has a nonconstant one; the third exercises
the degree-zero residue-class test. The finite-field checks use ordinary
`decide`.

## Elementary extraction of one fixed gap

[`FactorialShiftClosePairs.lean`](../TaylorGalois/FactorialShiftClosePairs.lean)
proves the finite block-minimum inequality

\[
|S|\le\lfloor X/H\rfloor+1+
\sum_{1\le h<H}|\{n\in S:n+h\in S\}|,
\qquad S\subseteq[0,X],\quad H>0.
\]

Consequently, if a fixed integer \(d>0\) satisfies
\(X\le d|S_X|\) frequently, with \(S_X\subseteq[0,X]\), there is one
fixed gap \(1\le h<4d\) for which the number of pairs is frequently
greater than \(\lfloor X/(16d^2)\rfloor\). If every member of every
\(S_X\) is divisible by four, the gap can be chosen divisible by four
as well. The endpoint is `ClosePairs.frequently_fixed_four_gap`.
This supplies the elementary fixed-gap step before the square-class
counting and character argument; it uses no analytic estimate.

## Completion of the degree-zero class

For a fixed positive even shift, define

\[
B_s=\{n:n\equiv0\pmod4,\ \operatorname{disc}(E_{s,n})
                       \text{ is a rational square}\}.
\]

The checked theorem `shifted_square_discriminant_zero_four_frequency_zero`
in [FactorialShiftSquareDiscriminantDensity](../TaylorGalois/FactorialShiftSquareDiscriminantDensity.lean)
proves that this set has density zero. The complete argument, including
its finite constants and Lean declarations, is in
[FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md).

A positive upper density of these degrees would produce one fixed gap
`h>0` and a linear-sized set of pairs `n,n+h` in a common multiplicative
interval. The local square-discriminant calculation makes the character
of each consecutive-product square class equal to `1` on every prime in
one common interval. The prime number theorem supplies at least a fixed
multiple of `X/log X` test primes.

The square-class fiber bounds force more than any fixed logarithmic
number of distinct parameters from a linear-sized set of pairs. In the
other direction, products of `2h+1` distinct test primes and the existing
complete-period quadratic-character correlation estimate give a fixed
logarithmic-power upper bound on those parameters. The two estimates
contradict each other. The argument allows the parameter `D=1`, so it
needs neither primitive-character packaging nor a separate exclusion
of individual perfect powers of consecutive products.

The uniform finite conclusion is
`eventually_square_discriminant_pairs_sparse` in
[FactorialShiftSquarePairSparsity](../TaylorGalois/FactorialShiftSquarePairSparsity.lean).
Its prime-count and common-window conditions are subsequently supplied
by the fixed-gap/block argument and the proved prime number theorem.
They do not remain as assumptions of the density-zero or full-frequency
endpoints.

For every sufficiently large degree, a nonsymmetric section is either
reducible or belongs to `B_s`. An irreducible section has alternating
containment, and a nonsquare discriminant then gives the full symmetric
group. The previously settled three nonzero residue classes and the
new density-zero statement handle all degrees. The reducible set also
has density zero. Taking complements and using the disjoint Galois
labels proves the full triple `(1,0,0)` for every positive even shift;
the existing odd-shift theorem supplies every other positive shift.

## Scope

All the Galois-frequency statements in this note have rational base
field. They give natural-density limits for each fixed positive shift,
with eventual prime supply rather than an explicit numerical starting
degree. They do not assert irreducibility in every sufficiently large
degree or an arbitrary-number-field shifted frequency theorem. The
zero shift is handled by the separate ordinary-exponential development.
Other manuscript boundaries are tracked in
[MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md).

## Check targets

The principal endpoint targets are:

```sh
lake build TaylorGalois.FactorialShiftGaloisComplete
lake build TaylorGalois.FactorialShiftSquareDiscriminantDensity
lake build TaylorGalois.FactorialShiftSquarePairSparsity
lake build TaylorGalois.FactorialShiftDiscriminantExamples
python3 verification/check_shift_hensel.py
```

See [VALIDATION](VALIDATION.md) for recorded whole-project gate results
and their associated source revision. The development uses ordinary
Lean proofs and introduces no `sorry`, new axiom, or `native_decide` call.
