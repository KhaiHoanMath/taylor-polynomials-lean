# Actual programs for rational coefficients

The `EffectiveProgram*` and `Computable*` development uses mathlib's
`Computable`, `Partrec`, `Primrec`, and `Nat.Partrec.Code`. It constructs
programs that evaluate the rational coefficients themselves. The
nonsemidecision results therefore apply to ordinary program indices for
entire Taylor series, including the positive order-zero promise.

The final interface is `TaylorGalois.EffectiveProgramCoefficients`, in the
namespace `TaylorGalois.Frequency.Programs`.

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

## Remaining distinction from the full attainable-frequency equivalence

The unrestricted converse for arbitrary computable rational coefficient
sequences is **not** asserted here. Its missing ingredient is a proved
computability theorem for the finite-polynomial Galois indicator

```
n ↦ decide ((trunc a n).Separable ∧ groupOver F (trunc a n) = ⊤)
```

from an arbitrary coefficient program. Such a theorem, followed by the
already-proved `density_limitComputable`, would establish that every
attainable symmetric frequency is limit-computable. The finite algebraic
checker in this development verifies the particular prescription
certificates; it is not presented as a general Galois-group recognition
algorithm.

In particular, `PrescribeModel.Model` and the complete root-list tests
certify that the roots lie in an auxiliary number field. They do not
certify that its primitive generator lies in the algebra generated by
exactly those roots. The auxiliary field can therefore be larger than
the splitting field, and its defining-polynomial degree cannot simply be
used as the Galois-group order. Reading the exact group order from this degree would require a finite,
checked expression for the generator in the roots, its existence theorem,
and the resulting equality of field degrees. An alternative could combine
positive transposition certificates with certificates that place all
roots in an extension of degree strictly below the symmetric-group
order. That route still needs new completeness and group-cardinality
proofs. Over a fixed finite base field either approach must also handle
the base-field presentation and the relative compositum-degree
calculation. Those interfaces are not supplied by the current root-list
verifier.

The new construction also does not assert equality of its search order
or its exact coefficient outputs with the preexisting
`Prescription.Effective.coefficientsQ`. It is a separate provably
computable realization of the required prescription, currently with the
constant-one upper-bound parameter. General computability for arbitrary
effectively supplied positive real bound streams would require an
additional parameterized version.

These distinctions leave the actual coefficient-index nonsemidecision
results and the entire attainability direction unconditional within
their stated hypotheses. The files use the ordinary Lean kernel, with no
`sorry`, additional axioms, or `native_decide` proof steps.

## Verification entry point

With the repository's pinned Lean and mathlib versions, the final module
and its prerequisite modules can be checked with:

```sh
lake build TaylorGalois.EffectiveProgramCoefficients
```

All new program and coefficient modules were also checked individually
with Lean 4.33.1 during development.
