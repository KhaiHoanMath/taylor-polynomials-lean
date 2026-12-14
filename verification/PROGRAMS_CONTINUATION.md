# Rational Galois decision and complete actual-program endpoints

This continuation closes the rational converse in the attainable-frequency theorem. It also supplies exact Galois-order computation, all three rational Taylor labels, a uniform compiler on ordinary machine indices, and the effective positive-bound interface.

## Main endpoints

In `TaylorGalois.Frequency.Programs.RationalGalois`:

- `limitComputable_iff_entire_attainable` identifies every limit-computable real in `[0,1]` with the symmetric-frequency limit of an actual rational coefficient program defining a positive entire series of order zero.
- `computable_cluster_iff_entire_symmetric_cluster` identifies the full scalar cluster sets attainable by these coefficient programs with those of computable sets.
- `computable_density_extrema_iff_entire_symmetric_extrema` gives the corresponding exact equivalence for lower/upper density pairs. No extra hypothesis that either endpoint is limit-computable is imposed.
- `coefficient_program_all_labels` computes the symmetric, alternating and other indicators for every section of every total rational coefficient program.
- `coefficient_program_frequency_limits_computable` shows that all three components of an existing rational Galois-frequency limit are limit-computable.
- `exists_galois_label_compiler` gives one computable transformation from a coefficient-program index to an index returning the exact Boolean label triple. It is total on every valid total coefficient program. Its definition does not use an oracle deciding program totality.

The converse is explicitly over the rational base field. This is the base-field quantifier of the manuscript's attainable-frequency equivalence. The forward prescription retains its simultaneous statement over every fixed finite intermediate field of the algebraic closure.

## Why the finite Galois certificates are complete

The symmetric decision procedure has independently proved positive and negative certificates. The positive packet lists all roots in a finite auxiliary field and realizes every transposition on those roots. The negative packet witnesses repeated roots, or places all roots in a field whose degree is strictly below the factorial of the polynomial degree.

A root list in an auxiliary field proves only that the splitting-field degree is **at most** the auxiliary degree. No equality is inferred from that list. Negative completeness chooses an integral primitive generator of the actual splitting field, where equality is available.

The exact-order extension uses a matching lower bound. Its packet contains as many generator-conjugate actions as the auxiliary degree, with pairwise distinct actions on the actual polynomial roots. Consequently these actions inject into the actual polynomial Galois group. Together with the containment upper bound, this proves the exact group order. Distinct conjugates of the auxiliary generator alone would not suffice; the checker explicitly separates their induced root actions.

For completeness, the actual splitting field is normal, so every lifted Galois automorphism sends the chosen primitive generator to a polynomial expression in that generator. These expressions produce a finite accepted packet. Thus exhaustive certificate search is proved to terminate for every rational polynomial code, without a completeness assumption supplied by the caller.

The exact order and separability test decide the alternating action because, in degree at least two, the alternating group is the unique subgroup of index two in the full symmetric group. For nonzero polynomials, `GaloisOrderCode.summary_order` returns the actual Galois-group order. The zero polynomial has the explicit order-zero sentinel and is correctly marked nonseparable; no theorem identifies its actual group order with that sentinel.

The executable output consists of exact group order and the symmetric, alternating and other root-action labels. This interface does not construct a presentation or an isomorphism classification for arbitrary finite Galois groups. Totality and computability are proved without an efficiency bound.

## Effective positive real bounds

`EffectiveProgramBounds` supplies genuine coefficient programs below any positive real bound stream represented by a jointly computable rational approximation with error at most `2^(-k)`. To obtain a positive rational minorant, the algorithm searches until the approximation exceeds twice its error radius. Positivity proves termination, and the approximation error proves that the selected radius is below the requested real bound.

`EffectiveBounds.exists_uniform_compiler` compiles uniform input families into ordinary coefficient-program indices. `EffectiveBounds.limitComputable_iff_entire_attainable_with_bounds` preserves the exact attainable-value equivalence under these bounds, with one program realizing the prescribed limit simultaneously over every fixed finite number field. Bounds apply from degree two; the existing normalization is `a₀=a₁=1`.

## Conventions and verification

The polynomial classifier uses actual degree and the actual root set. Arbitrary coefficient programs can contain zero coefficients; the positive entire-series endpoints ensure that the nth Taylor section has degree exactly n. Degrees zero and one have the conventional symmetric/alternating overlap. The frequency definitions count degrees at least three, so their nonzero-coefficient instances have disjoint symmetric and alternating labels. The other label is always the complement of their union.

The proof modules contain no `sorry`, added axioms, or `native_decide`. Finite examples use kernel reduction of the certificate checker: a quadratic symmetric action, a nonsymmetric cubic, repeated roots, zero and constant polynomials, rejection of duplicate induced actions, and a cyclic cubic with exact order three and full alternating action. The cyclic cubic uses a short reduction-modulo-two irreducibility proof before reducing its root/action checks; this avoids materializing a large exhaustive divisor test in the kernel. These checks do not execute the unbounded exhaustive search, and no practical complexity bound is asserted.

The principal computability, correctness, compiler and spectrum endpoints are checked with `#print axioms`; their only dependencies are Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
