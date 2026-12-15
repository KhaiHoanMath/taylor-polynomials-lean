# Weighted large sieve and interval Brun–Titchmarsh

The seven adapted proof modules in `TaylorGalois/SharpBrunTitchmarsh/`
come from [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)
at the exact revision `2e04be24f8f987230120bb39cf7448a51cb2217a`.
They retain the original Meta copyright notices, the complete upstream
[LICENSE](LICENSE), and the verbatim repository [NOTICE](NOTICE).
The logarithm file also retains
its original credit to EnayatUllah and its earlier source revision.

The mathematical sources of the weighted Hilbert inequality, weighted
large sieve, arithmetic large sieve, and explicit squarefree-totient
estimates are identified in the adapted source comments. In particular,
the weighted proof follows Montgomery–Vaughan, *The large sieve* (1973).

| Local module | Upstream file under `MathlibExt/` |
| --- | --- |
| `LogInequalities` | `Analysis/SpecialFunctions/Log/Inequalities.lean` |
| `WeightedHilbert` | `NumberTheory/PrimeCounting/WeightedHilbert.lean` |
| `WeightedLargeSieve` | `NumberTheory/PrimeCounting/WeightedLargeSieve.lean` |
| `ArithmeticLargeSieve` | `NumberTheory/PrimeCounting/ArithmeticLargeSieve.lean` |
| `SquarefreeTotient` | `NumberTheory/PrimeCounting/SquarefreeTotient.lean` |
| `SquarefreeTotientWeighted` | `NumberTheory/PrimeCounting/SquarefreeTotientWeighted.lean` |
| `NumericalDenominator` | `NumberTheory/PrimeCounting/BrunTitchmarsh.lean` |

The adaptation changes import paths and makes compatibility adjustments for
the pinned Lean and Mathlib release. The imported `Real` file has moved;
conditional rewrites use `if_pos`/`if_neg`; an unavailable injected-sum
convenience lemma is expanded into `sum_image` and the nonnegative subset
inequality; and proof conversions use instance transparency to identify
the equivalent real algebra structures. These changes retain the same
mathematical statements and arguments. Applications of natural-number
division and squarefree-coprimality lemmas also supply the nonzero and
divisibility hypotheses explicitly required by the pinned API.
`NumericalDenominator` retains only
the upstream large-range denominator argument, exposes its two needed
endpoints, and strengthens `(2N−2)/log N` to `(2N−4)/log N` by the same
numerical proof with its available margin. The reverse patch reconstructs
the **entire** original `BrunTitchmarsh.lean`, including the omitted
small-range and cumulative-count parts.

`Interval.lean` is the new local translation argument. Its theorem
`interval_progression_bound` proves

\[
 |T| < \frac{2y}{\varphi(q)\log(y/q)}
\]

for every finite set `T` of primes with `x < p ≤ x+y` and
`p ≡ a (mod q)`, provided `q > 0`, `x ≥ 0`, and `y/q ≥ 15000`.
It has no coprimality condition on the residue class. It applies the
weighted arithmetic large sieve to arbitrary prime values of a linear
form, then translates primes in an arbitrary real interval into at most
`floor(y/q)+2` consecutive progression indices. The two-unit rounding
reserve preserves coefficient two. This wrapper is new local work, with
no unproved prime estimate among its arguments.

`provenance.json` records the local SHA-256 values, upstream SHA-256 and Git
blob hashes, mapping, and patch digest. The checker
`python3 verification/check_atlas_bt.py` reverses the patch and verifies
all exact upstream bytes as well as the license and notice. This checks provenance;
the Lean build and transitive axiom audit separately check the proofs.
