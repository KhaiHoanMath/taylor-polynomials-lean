# Main endpoint interface review — 15 December 2026

## Scope and finding

This is a **source and dependency-interface review** of the five public
Theorems A–E listed in the README. It checks their input hypotheses, the
definitions of their bundled conclusions, and the interfaces that supply
substantial analytic or group-theoretic ingredients. The complete five
main theorem statements in the user-supplied manuscript dated 13 December
2026 were also compared against these endpoints, including the manuscript's
group, frequency, threshold and leading-constant conventions. The private
manuscript is not reproduced here. This review does not re-prove
the library or replace compilation and transitive axiom verification.
Those separate gates are recorded in [VALIDATION](VALIDATION.md).

**Finding:** no unresolved analytic or group-theoretic premise was found
in these five public endpoint types or the reviewed helper interfaces.
The README's claim that these main results are complete is consistent
with their statements. No missing main-theorem conclusion, restricted
parameter range, or additional theorem-sized hypothesis was found in the
manuscript comparison. This finding does not assert completeness of all
additional results in the revised manuscript.

## Normal inputs and supplied ingredients

| Public endpoint | Normal mathematical inputs | Substantial ingredients supplied by proofs |
| --- | --- | --- |
| [`Prescription.theorem_A`](../TaylorGalois/PrescribeMain.lean) | An arbitrary set `B : Set ℕ` and bounds `ε n > 0` for `n ≥ 2` | `realize_swaps` constructs the single coefficient sequence. The analytic conclusions, prescribed Galois images, splitting fields and joint disjointness are outputs. |
| [`Reciprocal.theorem_B_sharp`](../TaylorGalois/SieveSharpMain.lean) | A number field `F`, `a.natAbs.Coprime b`, `2 ≤ b`, and `0 ≤ C`; the conclusions quantify over admissible multiplier arrays | `classification`, `odd_supply` and `small_classes` supply `RowClassification`, `OddSupply` and `SmallClassBound`. None is a premise of the public endpoint. |
| [`Binomial.CountField.theorem_C`](../TaylorGalois/BinomialMain.lean) | A number field `F`, `a.natAbs.Coprime b`, and `2 ≤ b` | `InertiaMain.lowerBound` proves eventual alternating containment from `indices_all`. Exact-onset classification is supplied by `group_at_threshold`. The finite integer multiplication table is produced as an output. |
| [`Central.theorem_D`](../TaylorGalois/MarksNatural.lean) | A number field `F`; positive-degree and ramification-cutoff conditions occur in the quantified conclusions | `exact_all` and `field_of_ramificationBound` supply the group classifications. The closed theorem `primeNormNatural` is obtained from `weighted_prime_norm_limit` and supplies the natural-density argument. |
| [`Catalan.theorem_E`](../TaylorGalois/CatFrobMain.lean) | A number field `F`; positive-degree and ramification-cutoff conditions occur in the quantified conclusions | Catalan irreducibility, `even_prime_all`, rational symmetry and the number-field transfer are proved and supplied. No Seki irreducibility or prime-supply theorem is assumed at the endpoint. |

The `Field` and `NumberField` structures in these statements describe the
ground field. They are ordinary mathematical inputs, not substitutes for
an unproved analytic or Galois theorem.

## Comparison with the manuscript's five main statements

| Main statement | Matched conclusions and quantifiers |
| --- | --- |
| A | One coefficient sequence simultaneously has the two initial coefficients, positive rational entries, all three strict coefficient inequalities, the degree-two symmetric group, the prescribed full or pointed groups in every degree at least three, the unique negative integer rational root and irreducible complementary factor, the entire-function and zero assertions, all finite-segment root assertions, full symmetric groups on every proper segment of degree at least two, and total reality and joint linear disjointness of every finite selection of the specified splitting fields. |
| B | Every admissible triangular multiplier array is covered over every fixed number field, with irreducibility, alternating containment and odd-degree symmetry at the manuscript's exact threshold. The actual nonsymmetric-degree count has a square-root upper bound with one constant for all such arrays. `SharpCountReal` covers every real `X ≥ 0`, hence also the stated range `X ≥ 2`. |
| C | The alternating/symmetric classification holds from the same exact threshold with `C = 0`. `Conclusions` supplies the count with a bounded remainder, nonnegative leading constant, its vanishing if and only if eventual symmetry, positivity for positive parameter, and frequency triple `(1,0,0)`. The finite-table output supplies certified approximations and decisions. |
| D | The rational classification covers every positive degree, with precisely `n = 2*r*(r+1)`, `r ≥ 1`, exceptional. The number-field classification includes the equality endpoint `n = R_F`. For the monic reciprocal, existence of an irreducible reduction is equivalent to nonexceptionality, and the relative **natural** density is `1/n` in every nonexceptional positive degree. |
| E | The ascending Catalan section has full symmetric group in every positive degree over the rationals and in every degree `n ≥ R_F` over each number field. Its frequency triple is `(1,0,0)`. The proved generating-series identification connects these sections to the manuscript's normalized square-root expression. |

For A, `segment a r d` uses degree `d`; putting `d = s-r` gives the
manuscript's `f_{r,s}`. `block a (r,s)` makes this substitution explicitly.
Allowing arbitrary membership in `B` below three adds unused input data.
The asserted actual limit of the logarithmic maximum-modulus expression
is stronger than the manuscript's order-zero limsup assertion.

The definition in
[`PrimeSupplyThreshold`](../TaylorGalois/PrimeSupplyThreshold.lean) uses
exactly `Q = lcm(b*rad(b),6)` and the ceiling of
`max(exp(max(60,Q/5)),100*max(3,|a|,b,C+1,R_F))`.
Here `ramificationBound` is the **least positive** integer above which all
primes are unramified, the same value as the manuscript's maximum of one
and the ramified primes; it is not an enlarged unspecified bound. The
coprimality and denominator assumptions encode a nonintegral rational in
lowest terms and imply that `a` and every `a+b*n` are nonzero. Thus the
`IsSquare` tests in C and D agree with the manuscript's nonzero-square
tests, despite `IsSquare` itself allowing zero.

The computability assertion in C is represented by an executable algorithm
on a finite integer multiplication table of an integral basis, together
with existence and correctness of such a table for each number field.
It does not purport to extract an executable field presentation from an
arbitrary abstract Lean type. The expression in
[`CountFieldFormula.leading_formula`](../TaylorGalois/CountFieldFormula.lean)
matches the manuscript's finite sum over signed squarefree classes and
residue solutions modulo `4*b`; the approximation error is at most
`1/(N+1)` at precision `N`.

The coefficient and truncation identities in
[`BinomialSeries`](../TaylorGalois/BinomialSeries.lean) and
[`SekiSeries`](../TaylorGalois/SekiSeries.lean) identify the actual generating
series in C and E. The square-root branch in E is characterized by constant
term one. The common frequency definition in
[`Frequency`](../TaylorGalois/Frequency.lean) counts degrees from three
through `N` and divides by `N`, exactly as in the manuscript.

The surrounding computability and base-change discussion after A, the
extremal comparison after C, and the Catalan reduction-density consequence
after E are separate statements, not omitted conjuncts of these five
main theorem statements. Their status is outside this comparison.

## Theorem B and the separate numerical-loss corollary

The distinction between these two results is essential. In
[`SieveWindow`](../TaylorGalois/SieveWindow.lean), `Admissible C u` requires,
for every positive row degree `m`:

- every multiplier `u m i`, for `i ≤ m`, is nonzero;
- for **every prime** `p > m + C` and every `i ≤ m`,
  `padicValRat p (u m i) = 0`.

This is an all-large-prime unit hypothesis on the coefficients. It contains
no assertion about a Galois group or the distribution of primes.
`RowClassification` then asserts irreducibility, alternating containment
and symmetry in odd degree at `PrimeSupply.threshold`. The constants in
`SharpCount` and `SharpCountReal` precede the quantifier over the entire
multiplier array, so the sharp square-root estimate has the stated
uniformity. The index input is proved in
[`InertiaMain`](../TaylorGalois/InertiaMain.lean), rather than assumed by
the public theorem.

The separate numerical-loss corollary relaxes these coefficient
requirements: it allows a specified number of failed prime witnesses in
the manuscript's interval and progression, with integrality and unit
conditions only as specified there. The remaining explicit progression
lower estimate for that relaxation is **not a premise of Theorem B**.
See [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md) for its scope and status.

## Checks on the meanings of the conclusions

The common definitions in
[`CentralSign`](../TaylorGalois/CentralSign.lean) use the actual image of
the splitting-field Galois group on its roots, and the alternating group
on that same root set. The frequency labels in
[`TwoMeans`](../TaylorGalois/TwoMeans.lean) also require separability.
These are not abstract replacement groups or order-only proxies.

For A, [`PrescribeJoint`](../TaylorGalois/PrescribeJoint.lean) defines the
fields as the actual root fields of the indicated segment polynomials.
For C, the intermediate `LowerBound` premise in
[`CountFieldGalois`](../TaylorGalois/CountFieldGalois.lean) is discharged
before reaching `theorem_C`; the bounded-remainder exceptional count
concerns the actual nonsymmetric Galois images.

For D, the existence of a separate `NaturalChebotarev` predicate in the
library does not make it an assumption of `theorem_D`. The endpoint uses
the proved prime-norm route, and `RelativePrimeDensity` is the natural
limit of prime counts divided by `Nat.primeCounting`.

For E, `P` is the ascending-power Catalan section. The proved degree and
separability lemmas in [`SekiTransfer`](../TaylorGalois/SekiTransfer.lean)
ensure that fullness of its permutation image is symmetry on the intended
`n` roots.

The reviewed main endpoints do not import the new finite-Dusart or
numerical-loss modules. Their completion claim is therefore separate
from the remaining quantitative scope documented elsewhere.
