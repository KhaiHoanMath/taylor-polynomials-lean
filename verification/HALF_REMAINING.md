# The positive-margin half-integral gap is closed

The former remaining region `n≥2^80`, `n<100*ceil(C)` is now covered
under the original reduced cutoff. The complete public endpoint is
`TaylorGalois.Reciprocal.half_group_of_reduced_threshold` in
[HalfHighGroup](../TaylorGalois/HalfHighGroup.lean).

For every number field, odd numerator and nonnegative real margin,
it proves irreducibility, alternating containment and odd-degree
symmetry at exactly `ceil(max(100|a|,2C,R_F))`, with the original
nonzero rational-weight and prime-unit hypotheses. The exact
alternating/symmetric discriminant tests are in
[HalfHighClassification](../TaylorGalois/HalfHighClassification.lean).

The formerly missing small-block residue estimate is supplied by
proved factorial-kernel lower bounds for actual prime products and
an elementary upper bound for one unwanted residue class. See
[HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md) for the proof and concrete
examples at the former boundary.

The separate numerical prime-loss corollary still has its original
explicit-onset gap. [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md)
distinguishes that target from the new explicit logarithmic-loss
theorem in the full half-integral upper window.
