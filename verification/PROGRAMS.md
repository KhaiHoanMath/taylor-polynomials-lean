# Actual programs for rational coefficients

The `EffectiveProgram*` and `Computable*` development uses mathlib's
`Computable`, `Partrec`, `Primrec`, and `Nat.Partrec.Code`. It constructs
programs that evaluate the rational coefficients themselves. The
nonsemidecision results therefore apply to ordinary program indices for
entire Taylor series, including the positive order-zero promise.

The program-index interfaces are in `EffectiveProgramCoefficients`,
`EffectiveProgramConverse`, `EffectiveProgramBounds`, and
`EffectiveProgramLabelCompiler`, in the namespace
`TaylorGalois.Frequency.Programs` and its subnamespaces. The completed
continuation and its proof boundaries are also summarized in
[PROGRAMS_CONTINUATION.md](PROGRAMS_CONTINUATION.md).

## Main statements

- `positive_order_zero_convergence_no_semidecision`: for every fixed finite
  extension `F` of the rationals inside `Qbar`, neither convergence nor
  nonconvergence of the Galois-frequency triple is semidecidable from a
  total program for positive rational coefficients defining an entire
  function of order zero.
- `positive_order_zero_endpoint_no_semidecision`: with the additional
  promise that the triple converges, neither the property that the other
  frequency belongs to `{0,1}` nor its complement is semidecidable.
- `entire_convergence_no_semidecision` and
  `entire_endpoint_no_semidecision` give the corresponding statements with
  just the nonzero-coefficient and infinite-radius promises.
- `limitComputable_entire_attainable`: every limit-computable real number
  `t` in `[0,1]` is attained as the triple limit `(t,0,1-t)` by an actual
  total coefficient program. The coefficients are positive, the series is
  entire, and its order is zero.
- `limitComputable_entire_interval`: if `a` and `b` are limit-computable and
  `0 ≤ a ≤ b ≤ 1`, an actual total coefficient program has complete triple
  cluster set `{(t,0,1-t) | a ≤ t ≤ b}`. It has the same positive order-zero
  analytic properties.
- `limitComputable_iff_density` and
  `limitComputable_iff_numbered_density` in `EffectiveProgramDensity`
  characterize limit-computable reals in `[0,1]` exactly as densities of
  computable Boolean streams, also using standard program indices.

The theorem statements include the promises explicitly. In particular,
nonsemidecidability on the positive order-zero class is proved separately;
it is not inferred merely from an impossibility on a broader input class.

## Representation and promised inputs

A rational number is represented by a triple of natural numbers:

```
RationalCode := (Nat × Nat) × Nat
rationalValue ((p,m),d) = (p-m)/(d+1).
```

This representation is redundant and has no zero denominators. All
rational numbers have such a representation. Polynomial codes are lists
of rational codes in increasing degree order, with trailing zeros allowed.
The development proves primitive recursiveness of the exact arithmetic
operations on these representations, together with their semantic
correctness.

`CoefficientComputes c a` means that there is a sequence of rational codes
`q` such that, for every input `n`, the standard partial-recursion code `c`
evaluates to `encode (q n)`, and the decoded rational value is `a n`.
Consequently this definition includes totality on every natural input.
It does not assume that the program returns a preferred or reduced
rational representation.

`EntireCoefficients a` asserts that every coefficient is nonzero and that
the complex power series has infinite radius. `PositiveOrderZero a`
asserts positivity and the order-zero maximum-modulus limit used in
`Prescription.AnalyticConclusions`.

`UnderEntirePromise Q P` would be a recursively enumerable set of program
indices that agrees with `P` on every total coefficient program satisfying
`EntireCoefficients` and the additional promise `Q`. It imposes no behavior
on invalid inputs. Thus the negative results do not depend on an ability
to recognize or verify the promises from a program index.

## The coefficient construction

The construction is proved computable through finite certificates and
partial-recursive search.

1. `ComputableRationalArithmetic`, `ComputablePolynomialArithmetic`, and
   `ComputablePolynomialDivision` provide primitive-recursive rational
   and polynomial operations. Division is the bounded monic-division
   algorithm. Each operation has a theorem identifying its decoded value.
2. `ComputableIntegerPolynomials` enumerates all monic integer polynomials
   in a finite coefficient box. The coefficient bound already proved in
   `PrescribeIntegerBound` supplies completeness for potential factors.
   `PolynomialCode.irreducibleIntegerTest_iff`, in
   `ComputablePolynomialIrreducibility`, proves exact correctness of a primitive-recursive irreducibility test
   for the monic integer moduli used in certificates.
3. `ComputableCertificateChecker` encodes the algebraic certificates for
   Morse stages, root lists, and the required transpositions. Its finite
   tests are primitive recursive. `goodTest_sound` gives a genuine
   prescription step from a passing certificate, and `goodTest_exists`
   proves that an appropriate certificate exists at every valid stage.
4. `ComputableSearch` proves partial recursiveness of enumeration of
   arbitrary finite certificate codes, and of iteration with a
   partial-recursive step. It separates partial recursiveness of the
   search procedure from its mathematical termination argument.
5. `ComputablePrescriptionRun` maintains the finite coefficient prefix,
   positivity, normalization, and the Morse-stage invariant. Those
   invariants prove termination of every search and every finite run.
   `coefficientCode_computable` proves genuine uniform `Computable₂` for
   the resulting rational coefficient codes, from any uniformly
   computable Boolean family.
6. `CertificateCode.galoisRealization`, in
   `ComputableEntirePrescription`, verifies all fields of
   the existing `GaloisRealization` structure for these exact coefficients.
   Thus the computable construction has the full analytic, simultaneous
   Galois, and disjointness conclusions already packaged by that
   structure. Its coefficient upper-bound parameter is the constant one.

The use of a proposition asserting the existence of a successful
certificate is confined to the proof that the enumerating search halts.
The output of the search is still given by the partial-recursive
procedure, and the total function is proved extensionally equal to it.
No runtime or complexity bound is claimed for this exhaustive search.

## Uniform compilation and nonsemidecidability

`exists_typed_compiler` proves the standard parameter-compilation
construction with a full evaluation equation. It uses
`Nat.Partrec.Code.curry`, so a uniformly computable family is sent to its
program indices by a computable map.

`exists_entire_compiler` applies this result to the coefficient algorithm.
It provides a computable transformation from the original machine code
to a code evaluating the entire coefficient sequence. The construction
is independent of the chosen finite base field.

The Boolean reductions use the bounded halting test `Code.evaln`. A stream
switches between the full-density, half-density, and oscillating examples
when this bounded test first succeeds. The old frequency estimates prove
exact equivalences between convergence or an endpoint property and the
halting or nonhalting of the original machine. The uniform coefficient
compiler transfers these equivalences to actual Taylor coefficients.

`restrict_entire_promise` proves that any proposed semidecision procedure
would pull back through this computable compiler to a recursively
enumerable predicate on the original machine codes. In each direction,
that predicate would be the complement of the halting set, contradicting
mathlib's formal halting theorem. The generic theorems ending in
`_of_prescription` retain any additional promise satisfied by the relevant
constructed sequences; positivity and order zero are explicit instances.

## Limit-computable parameters

`LimitComputable t` means that a computable sequence of rational codes has
real values converging to `t`. No computable convergence rate is assumed.

For the forward density construction, the code-level rational clipping,
counting, and increment algorithms are proved to implement the existing
mathematical prescription of a Boolean sequence with the required
limiting density. For the converse, the actual computable finite-prefix
counts, divided by their lengths, supply rational approximations to the
density. The interval construction similarly implements the existing
alternating endpoint construction and proves its entire cluster set.

The coefficient compiler then realizes these Boolean streams by entire
rational coefficients, preserving their frequency limits and complete
cluster sets over every fixed finite base field.

## A complete rational Galois decision and the attainable converse

`GaloisCode.symmetricTest` is a total computable decision procedure for
arbitrary rational polynomial codes. Its specification is exact:

```lean
symmetricTest P = true ↔
  (PolynomialCode.value P).Separable ∧
    (Polynomial.Gal.galActionHom (PolynomialCode.value P) Qbar).range = ⊤
```

It enumerates finite certificates of both possible answers. Positive
certificates give a complete, distinct root list and realize every
transposition by an actual algebraic automorphism. Negative certificates
either exhibit a repeated root or put all the roots in an extension whose
degree is strictly smaller than `n!`. The zero polynomial is handled
separately. Completeness uses an integral primitive generator of the
actual splitting field; it proves that one of these finite certificates
always exists. `ComputableGaloisChecker` proves primitive recursiveness of
the verifier, and `ComputableGaloisDecision` proves termination and genuine
`Computable` status of the search.

The distinction between an auxiliary root field and the splitting field
is essential. A complete root list in an auxiliary number field provides
only an **upper bound** on the Galois-group order. The soundness theorem
`GaloisModel.model_degree_bound` proves precisely that bound. The negative
certificate uses it in the correct direction; it never equates the two
field degrees. Equality is supplied only in the separate mathematical
existence proof using the actual splitting field.

`RationalGalois.symmetric_frequency_limitComputable` now proves that every
existing symmetric frequency of an arbitrary computable rational
coefficient sequence is limit-computable. No entire-function or
nonzero-coefficient hypothesis is needed for this implication. Computing
each finite section, applying the verified Galois decision, and counting
the true outputs gives the required computable rational approximations.
The theorem also identifies the root action with the manuscript's action
over the rational base field inside `Qbar`.

Consequently
`RationalGalois.limitComputable_iff_entire_attainable` proves the full
attainable-value equivalence over the rationals: for `t ∈ [0,1]`,
`t` is limit-computable exactly when some actual total rational coefficient
program defines a positive entire function of order zero with Galois
frequency triple `(t,0,1-t)`. The forward realization remains available
over every fixed finite base field. A generic relative Galois algorithm
for an arbitrarily encoded number field is a separate interface; it is
not needed for the manuscript's rational attainable-value theorem.

`ComputableGaloisExamples` checks concrete finite packets, including
`X²−2`, `X³−1`, a repeated-root polynomial, zero, and a nonzero constant.
It also rejects a deliberately false negative packet. These are checks
of the exact algebraic verifier; no practical runtime bound is asserted
for the unbounded exhaustive search.

The files use the ordinary Lean kernel, with no `sorry`, additional axioms,
or `native_decide` proof steps.

## Exact order and all three rational Galois labels

`ComputableGaloisOrderModel`, `ComputableGaloisOrderChecker`, and
`ComputableGaloisOrder` extend the finite-certificate method to compute the
exact Galois-group order of every **nonzero** rational polynomial. The
output `GaloisOrderCode.summary P` is a pair consisting of a separability
Boolean and a natural number. Its two specifications are:

```lean
(summary P).1 = true ↔ (PolynomialCode.value P).Separable

PolynomialCode.value P ≠ 0 →
  (summary P).2 = Nat.card (PolynomialCode.value P).Gal
```

The zero polynomial returns the explicit pair `(false,0)`. The natural
number zero is a sentinel in this case; it is not identified with the
order of the zero polynomial's Galois group. Nonzero constants and
polynomials with repeated roots are covered by the exact-order theorem.
Separability is checked independently.

An accepted order certificate supplies a root-containing auxiliary field
and as many distinct induced root actions as the degree of that field.
These actions inject into the actual Galois group, providing the lower
bound that matches `model_degree_bound`. The verifier distinguishes the
actions on the polynomial's roots, not merely the conjugates of an
auxiliary primitive generator. Completeness chooses the actual splitting
field and uses its normality to express every generator conjugate as a
polynomial in that generator. Thus `check_complete` proves termination of
the total computable search, without a completeness hypothesis from the
caller or an assumption that an arbitrary auxiliary field is generated
by the listed roots.

`ComputableGaloisClassification` supplies the total computable Boolean
functions `GaloisOrderCode.alternatingTest`, `otherTest`, and `labels`.
For separable polynomials of actual degree at least two, the alternating
label is equivalent to `2 * |Gal(P)| = (degree P)!`: the alternating group
is the unique subgroup of index two in the full permutation group. The
other label is the complement of the union of the symmetric and
alternating labels. This computes exact group order and these three
root-action labels; it does not claim a full presentation or isomorphism
classification of every finite Galois group.

Actual degree is used throughout, so trailing zero coefficients cause no
ambiguity. In degrees zero and one, symmetric and alternating labels
have their conventional overlap. For a nonzero nth Taylor coefficient,
`RationalGalois.section_degree` proves that the nth section has degree n.
The frequency framework counts degrees at least three, where the
symmetric and alternating labels of these sections are disjoint.

`EffectiveProgramLabelsAll` transports the polynomial decision to every
total rational coefficient program. Its theorem
`RationalGalois.coefficient_program_all_labels` gives all three exact
computable section indicators over the rational base field, without an
entire-function promise. The theorem
`RationalGalois.coefficient_program_frequency_limits_computable` proves
that each component of any existing rational Galois-frequency limit is
limit-computable.

`EffectiveProgramPrefix` formalizes the uniform partial evaluation and
decoding of a finite coefficient prefix. `EffectiveProgramLabelCompiler`
then proves `RationalGalois.exists_galois_label_compiler`: one computable
map sends an ordinary coefficient-program index to an index returning
the exact Boolean triple at every degree. The compiler is defined on all
machine indices. Its target is proved total whenever the input satisfies
`CoefficientComputes`; it may be partial on other inputs. No algorithm
testing input-program totality is assumed.

`ComputableGaloisOrderExamples` verifies an exact quadratic certificate,
rejects duplicate induced actions, and checks a repeated-root polynomial
with trivial Galois group. It also proves that `X³−3X−1` has exact group
order three and receives the full alternating label. The cubic's
irreducibility is proved by reduction modulo two before kernel-checking
its finite root/action data. None of these examples executes the
unbounded certificate search.

## Arbitrary effective positive coefficient bounds

`EffectiveProgramBounds` extends the numbered construction to any positive
real bounds `ε_n`, for `n≥2`, supplied by a uniformly computable rational
approximation with error at most `2^(-k)` at precision `k`. This is the
normalization range of the prescription: its constant and linear
coefficients are fixed to one.

`ComputablePositiveBounds` searches for a precision at which the lower
end of the approximation interval is positive, and extracts a strictly
positive rational minorant of `ε_n`. The approximation and positivity
hypotheses prove that this search halts. `ComputableBoundedRun` then runs
the finite algebraic certificate construction with that minorant, and
`ComputableBoundedEntire` verifies the complete `GaloisRealization`
structure for the resulting coefficient sequence.

The public endpoint `EffectiveBounds.exists_coefficient_program` supplies
an actual `Nat.Partrec.Code` and its coefficient evaluation equation.
`exists_uniform_compiler` proves computability of the transformation in
the program parameter, including the bound-approximation data. The
strongest attainable-value endpoint is
`EffectiveBounds.limitComputable_iff_entire_attainable_with_bounds`:
for `t∈[0,1]`, limit computability is equivalent to the existence of one
positive entire order-zero rational coefficient program with
`a_n<ε_n` for every `n≥2`, whose triple tends to `(t,0,1-t)` over **every
fixed finite number field simultaneously**. Its reverse implication uses
the rational base field. Complete prescribed cluster intervals also
have realizations under the same arbitrary bounds.

This is a separate proved-computable certificate construction. Its exact
search order and coefficient values are not identified with the older
`Prescription.Effective.coefficientsQ` implementation.

## Cluster sets and lower/upper frequency pairs

`EffectiveProgramSpectrum` proves an exact comparison of two classes:
computable Boolean sets and rational coefficient programs for positive
entire functions of order zero. Their attainable scalar symmetric-frequency
cluster sets over the rational base field coincide. Consequently their
attainable lower/upper-frequency pairs coincide as well, including nonconvergent cases whose endpoints
have no additional limit-computability assumption.

The endpoints are
`RationalGalois.computable_cluster_iff_entire_symmetric_cluster` and
`RationalGalois.computable_density_extrema_iff_entire_symmetric_extrema`.
The converse computes the exact symmetric set from the coefficient
program; the forward direction applies the full prescription and proves
that the finite frequency discrepancy tends to zero. Boundedness and
the cluster-point characterization of liminf and limsup transfer both
extrema. These statements compare the two classes directly; they do not
formalize an external arithmetical-hierarchy characterization of all
possible density pairs.

## Verification entry point

With the repository's pinned Lean and mathlib versions, the complete
program endpoints and finite certificate examples can be checked with:

```sh
lake build TaylorGalois.EffectiveProgramBounds \
  TaylorGalois.EffectiveProgramSpectrum \
  TaylorGalois.EffectiveProgramLabelCompiler \
  TaylorGalois.ComputableGaloisExamples \
  TaylorGalois.ComputableGaloisOrderExamples
```

All new program and coefficient modules were also checked individually
with Lean 4.33.1 during development. Axiom audits of the main decision,
exact-order, label-compiler, bounded-construction, attainable-value and
spectrum endpoints report only `propext`, `Classical.choice`, and
`Quot.sound`.
