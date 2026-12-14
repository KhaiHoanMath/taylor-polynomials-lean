# Factorial powers and Mittag–Leffler sections — 14 December 2026

**Continuation.** Both bounded Mittag–Leffler other-frequency conclusions are now proved, as are density-one irreducibility for every fixed factorial shift and a larger explicit every-degree cutoff for the first family. Every positive shift has alternating containment in density one, and every odd shift has full symmetric frequency one. See [FACTORIAL_FAMILIES_COMPLETION](FACTORIAL_FAMILIES_COMPLETION.md) and [FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md) for the current statements and precise remaining numerical/group boundaries. The gap descriptions below record the earlier stage.


This document records the statements and proof dependencies of the new
`Factorial*.lean` modules. The final factorial-power theorem has a stronger
irreducibility range than the manuscript's numerical alternatives. The
first Mittag–Leffler family is also complete for unit integer multipliers.
The separate general-multiplier and shifted-family gaps are listed below.

## Signed reciprocal-factorial powers

For positive `k`, define

$$
P_{k,n,\varepsilon}(X)=\sum_{j=0}^{n}
  \frac{\varepsilon_j X^j}{(j!)^k},
\qquad \varepsilon_j\in\{-1,1\}.
$$

The definitions are `Factorial.Signs` and `Factorial.sectionPoly` in
[FactorialPowers](../TaylorGalois/FactorialPowers.lean). All declarations in
this section have namespace `TaylorGalois.Factorial`.

### Main results

| Statement | Declaration and source |
| --- | --- |
| For positive `n,k`, every rational divisor has degree divisible by `n / gcd(n,k)` | `factor_degree`, [FactorialDegree](../TaylorGalois/FactorialDegree.lean) |
| Every signed section is irreducible whenever `n>k≥1` | `irreducible_of_exponent_lt_degree`, [FactorialMain](../TaylorGalois/FactorialMain.lean) |
| At `n≥max{50,2k,B_F}`, every signed section has Galois image over `F` containing the alternating group | `alternating_field_all_exponents`, [FactorialMain](../TaylorGalois/FactorialMain.lean) |
| One statement combines rational irreducibility and number-field alternating containment at that cutoff | `manuscript_factorial_power`, [FactorialMain](../TaylorGalois/FactorialMain.lean) |
| Coprime degree and exponent imply irreducibility in every positive degree | `irreducible_of_coprime`, [FactorialDegree](../TaylorGalois/FactorialDegree.lean) |
| Every signed squared-factorial section is irreducible for `n≥3` | `squared_irreducible`, [FactorialPrimeIrreducible](../TaylorGalois/FactorialPrimeIrreducible.lean) |
| For positive coefficients and positive degree, squared-factorial irreducibility holds exactly when `n≠2` | `squared_irreducible_iff`, [FactorialPrimeIrreducible](../TaylorGalois/FactorialPrimeIrreducible.lean) |
| For each fixed positive exponent, irreducibility and alternating containment hold eventually, and the other-group frequency tends to zero | `eventually_irreducible`, `eventually_alternating`, `other_frequency_zero`, [FactorialEventual](../TaylorGalois/FactorialEventual.lean) |

Here

$$
B_F=\min\{[F:\mathbb Q]+1,\ 2R_F\},
$$

where `R_F = PrimeSupply.ramificationBound F`. This is defined as
`Factorial.baseBound F` and uses the proved ramification-bound specification.
The Galois conclusion is an inclusion between subgroups of the actual
permutation action on the roots of the mapped polynomial.

Since `n≥2k` and `k≥1` imply `n>k`, the main theorem discharges both of the
manuscript's additional irreducibility alternatives in its stated range:
`gcd(n,k)≤6`, and the displayed large-degree exponential bound. The final
factorial theorem needs neither additional alternative.

The exceptional positive quadratic is proved equal to

$$
1+X+X^2/4=(1+X/2)^2.
$$

The eventual assertions are uniform in all choices of signs. The frequency
statement even permits a different signed coefficient row at every degree.

### Why the stronger irreducibility range holds

The complete base-prime Newton chain is proved in
[FactorialEdges](../TaylorGalois/FactorialEdges.lean), and its consequences
for factor degrees are proved in
[FactorialNewtonChain](../TaylorGalois/FactorialNewtonChain.lean). Two
consequences drive the argument:

1. Every factor degree is divisible by `d=n/gcd(n,k)`.
2. If `p` is prime, `p∤k`, and a factor has degree `a<p`, then
   `a≤n mod p`. This is `small_factor_degree_le_mod` in
   [FactorialSmallFactors](../TaylorGalois/FactorialSmallFactors.lean).
   Every nonhorizontal edge has reduced denominator divisible by `p`, so
   such a factor must fit in the horizontal edge of length `n mod p`.

Suppose `n>k` and a proper factorization exists. Put
`G=gcd(n,k)`, `d=n/G`, and `c=k/G`. Then `0<c<d` and `d≥2`. Choose a
factor of the smaller positive degree `a`, so `d∣a` and `2a≤n`.
Sylvester–Schur, applied to the `a−1` consecutive integers

$$
n-a+1,\ n-a+2,\ldots,\ n-1,
$$

gives a prime `p≥a` dividing `n−j` for some `1≤j<a`.
If `p=a`, primality and `d∣a` imply `d=a`, hence `p∣n`, a contradiction.
Thus `p>a`. Also `p∤n`, so `p∤G`; and `0<c<d≤a<p` gives `p∤c`.
Consequently `p∤k=Gc`. The second Newton consequence gives
`a≤n mod p=j<a`, which is impossible.

This deduction is checked in
[FactorialSylvester](../TaylorGalois/FactorialSylvester.lean).
[FactorialMain](../TaylorGalois/FactorialMain.lean) supplies the proved
`Nat.exists_prime_gt_and_dvd_ascFactorial`; the final theorem has no
Sylvester hypothesis. The imported Sylvester–Schur development is credited
and pinned in [its source record](sylvester_schur/SOURCE.md).

The smaller coprime and squared-factorial ranges also have independent
proofs using the degree obstruction and Bertrand's theorem. An additional
`irreducible_of_gcd_le_two` theorem in
[FactorialSmallGCD](../TaylorGalois/FactorialSmallGCD.lean) uses only Bertrand's
postulate in the range `2k≤n`.

### Alternating containment and base change

The proved three-prime window supplies a prime `p` with
`n/2<p≤n−3` when `n≥50`. At `2k≤n`, the Newton edge of slope `−k/p`
forces `p` to divide the Galois-group order. The large prime cycle and
Jordan's theorem give the rational alternating subgroup.

For a number field `F`, either `n>[F:Q]`, or the selected prime is above the
ramification bound of `F`. In the latter case it remains unramified in the
normal closure of `F`, and the relative splitting-field Galois group has
order divisible by `p`. Its nontrivial normal image contains the alternating
group. These two arguments give exactly the minimum in `B_F`.

The local order calculations and the base-change argument are in
[FactorialGaloisOrder](../TaylorGalois/FactorialGaloisOrder.lean),
[FactorialBaseChange](../TaylorGalois/FactorialBaseChange.lean), and
[FactorialAlternating](../TaylorGalois/FactorialAlternating.lean).

## Mittag–Leffler sections

The definitions in [FactorialMittag](../TaylorGalois/FactorialMittag.lean) are

$$
M_{m,s,n,b}(X)=\sum_{j=0}^{n}\frac{b_jX^j}{(mj+s)!},
$$

with nonzero integer multipliers, `|b_j|≤B`, and `|b_0|=1`.
The manuscript's two families have `s=0` and `s=1`.
Declarations here have namespace `TaylorGalois.Mittag`.

### Complete first family for unit multipliers

[FactorialMittagUnit](../TaylorGalois/FactorialMittagUnit.lean) proves:

| Statement | Declaration |
| --- | --- |
| If `B=1`, every first-family section is irreducible for every `m≥1,n≥1` | `first_unit_irreducible_all_steps` |
| At `n≥max{50,4m,B_F}`, its Galois image over `F` contains the alternating group | `first_unit_alternating_all_steps` |
| Over every fixed number field, the other-group label has frequency tending to zero, uniformly for row-dependent signs | `first_unit_other_frequency_zero` |

The irreducibility proof applies a Schur argument to `M(X^m)`.
Its nonzero coefficients have precisely the reciprocal-factorial
valuations, while coefficients outside the arithmetic progression vanish.
[FactorialSchur](../TaylorGalois/FactorialSchur.lean) proves the small-factor
obstruction for this support pattern and combines it with Sylvester–Schur.
The complete unit-multiplier theorem therefore uses a proved arithmetic
input and has no irreducibility hypothesis.

### Geometry for arbitrary bounded multipliers

The two Newton edges are checked for arbitrary `B`:

- The first family has the edge from `0` to `p` with slope `−m/p`.
- The shifted family has an internal edge from `j₀` to `j₀+p`, where
  `m j₀+1` is divisible by `p` and `m j₀≤(m−1)p`.

The coefficient valuations are computed from Legendre's formula under
`mn+s<p²`. A generic root-on-an-edge theorem in
[FactorialNewtonOrder](../TaylorGalois/FactorialNewtonOrder.lean) derives the
ramification and actual Galois-order consequences, including internal
edges.

[FactorialMittagAlternating](../TaylorGalois/FactorialMittagAlternating.lean)
proves the first family's alternating implication at its exact stated
cutoff, with rational irreducibility as an explicit premise. For the
shifted family it proves the alternating implication from irreducibility
and a prime satisfying the required narrow interval inequalities.

### Exact exceptional count

Define the largest odd divisor `oddPart u` by removing the complete
2-primary part, and the largest divisor coprime to six `sixPart u` by
removing the 2-primary and 3-primary parts. The exceptional set is

$$
E_{m,B}=\{n\ge1:
 \operatorname{oddPart}(mn+1)\le B\ \text{or}\
 \operatorname{sixPart}(mn(mn+1))\le B\}.
$$

[FactorialMittagExceptional](../TaylorGalois/FactorialMittagExceptional.lean)
proves the exact displayed bound, for `m≥1` and real `X≥1`:

$$
\#(E_{m,B}\cap[1,X])\le
 B\bigl(1+\lfloor\log_2(mX+1)\rfloor\bigr)
 +2B\bigl(1+\lfloor\log_3(mX+1)\rfloor\bigr).
$$

The declarations are `exceptional_count`, `exceptional_count_real`, and
`exceptional_frequency_zero`. The counting proof encodes the odd member
of two consecutive integers by a multiplier at most `B` and one power of
2 or 3. It proves the density-zero limit directly from the explicit count.

For even `m` and `B=1`,
[FactorialMittagEven](../TaylorGalois/FactorialMittagEven.lean) proves that
membership in `E_{m,1}` forces `mn≤8`. Thus no exceptional degree remains
when `mn>8`. The proof uses the elementary special case
`2^a+1=3^b ⇒ 2^a≤8`, checked in
[FactorialTwoThreePowers](../TaylorGalois/FactorialTwoThreePowers.lean).

## Remaining Mittag–Leffler scope

The general first-family theorem for `B>1`, and the shifted-family theorem
outside `E_{m,B}`, still require the applicable Allen–Filaseta
irreducibility criteria. The shifted family's stated numerical cutoffs
also require the narrower prime-window supply. The exact exceptional
count and its density-zero limit do not by themselves prove that the
shifted family's other-group frequency is zero.

Relevant primary sources are Filaseta's
[first Schur generalization](https://people.math.sc.edu/filaseta/papers/schurpaper.pdf)
and Allen–Filaseta's [second Schur generalization](https://people.math.sc.edu/filaseta/papers/schurpap0902.pdf).
The [whole-manuscript audit](MANUSCRIPT_SCOPE.md) records these remaining
requirements alongside the rest of the project.

## Validation

All 23 `Factorial*.lean` modules were compiled with the pinned Lean 4.33.1
compiler. The imported 11-module Sylvester–Schur development was also
compiled before the unconditional wrappers. These project sources contain
no `sorry`, `admit`, new `axiom`, or `native_decide` invocation. The
repository-wide statement and axiom checks are maintained in
[Statements](Statements.lean), [Audit](Audit.lean), and the
[validation record](VALIDATION.md).
