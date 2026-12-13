# Whole-manuscript scope — 13 December 2026

The checked headline results are Theorems A–E, with the exact statements
listed in [README](../README.md). The [December coverage report](DECEMBER.md)
describes the additional arithmetic, counting and bounded-alphabet results.
Neither a successful build nor an axiom audit establishes that every result
in the revised manuscript has been formalized.

This note records the broader statement-level audit of the supplied
13 December manuscript. Its remaining scope is wider than the earlier
five-item work list. The additional items below are not asserted as formal
theorems by this repository, and they are not silently assumed in the
completed headline or small-multiplier results.

## Completed conclusions relevant to the earlier work list

- Arbitrary logarithmic savings have unconditional endpoints in
  [LogSavingComplete](../TaylorGalois/LogSavingComplete.lean);
  `UniformPNT` and `PolylogPrimes` are proved.
- The positive `N=1` and signed rational families have complete
  classifications for `n ≥ k ≥ 1`. The signed theorem includes exactly
  the two exceptional pairs `(6,2)` and `(6,5)`.
- The small-multiplier proposition is complete for every
  `N ∈ {2,3,4,6,8,16}` and every positive even `k`, including its
  unconditional totient frequencies. See
  [SMALL_MULTIPLIERS.md](SMALL_MULTIPLIERS.md).
- The general-denominator polynomial-weight theorem has its stated
  appendix cutoff, including the `100J` prefix term.
- Actual four-prime divisor discrepancies, finite polynomial-sieve
  estimates and exact probability-space identifications are checked.
  Their scope is stated in [RANDOM_POLYNOMIALS.md](RANDOM_POLYNOMIALS.md).
- The period-two proposition for `(a+bX)/(1-cX²)`, with nonzero rational
  parameters `a,b,c`, holds from degree three, including its
  previously omitted cubic endpoint. For `P/(1-X^d)` with `d ≥ 3` and
  `deg P = d-1`, the complete-block factorization and lower other-frequency
  bound `liminf o_f(N) ≥ 1/d` are proved in
  [FrequencyPeriodic](../TaylorGalois/FrequencyPeriodic.lean).

## Remaining mathematical and formalization scope

| Manuscript statement | Checked scope and remaining work |
| --- | --- |
| Full bounded-alphabet measure/category and effective oscillation results | Their deductions retain `FourPrimeEstimate`. Actual Fourier and finite-sieve estimates do not yet supply the complete small-factor, factor-degree and permutation-group argument. The uniform-law deduction uses the same input. |
| Reduced half-integral cutoff | The stated reduced cutoff is checked through degree 1,036,784. Its infinite range remains unfinished. |
| Numerical prime-loss corollary | `Slice.numerical_loss` in `SliceMain.lean` proves the eventual conclusions with the stated loss allowance; the manuscript's explicit starting degree remains unfinished. |
| `prop:mittag` / `cor:bounded` | The bounded-multiplier Mittag–Leffler families with denominators `(mj)!` and `(mj+1)!`, their explicit thresholds, and their exceptional-set estimate have no fully discharged endpoint identified here. The Allen–Filaseta irreducibility input and the explicit prime-interval arguments still need formalization and assembly. |
| `prop:factorial-powers` | The signed reciprocal-factorial-power family, factor-degree divisibility by `n/gcd(n,k)`, the stated irreducibility/alternating-containment thresholds, and its eventual other-frequency zero have no fully discharged endpoint identified here. |
| `thm:automatic` | The finite-state matrix criterion is proved, but the existing limit criterion takes a limiting matrix and convergence as arguments. Construction of the relevant power-subsequence limit, its rationality, and the recurrent-class decision procedure are not supplied by that theorem. |
| `thm:attainable` and `thm:undecidable`, at the level of numbered coefficient programs | The effective realizations and Boolean switching reductions are proved. The required computability equivalence, encoding into the program numbering, and evaluation correctness remain outside the current entire-function development. The separate bounded-alphabet `Partrec` template results do not discharge this task. |

The classical exponential assertions—Schur's exact rational groups and
discriminant formulas, the displayed number-field frequency formula
`eq:exponential-base`, and Weinbaum's shifted exponential frequencies—are
background results and applications discussed in the manuscript. No
corresponding complete project endpoint was identified in this audit;
they should not be counted as formalized merely because they are cited.

The reciprocal polynomial-weight results do not automatically cover the
pure factorial families. Their coefficient form contains the factor
`a/b+j` in the denominator and requires the numerator polynomial to be
nonzero at `−a/b`. Cancelling that denominator factor to obtain a pure
factorial power violates this condition. Likewise, the completed
polylogarithm results concern `1/j^k`, not `1/(j!)^k`.

## Exact boundaries of the existing interfaces

In [FrequencyTransfer](../TaylorGalois/FrequencyTransfer.lean),
`Frequency.DigitSystem.matrix_limit_criterion` assumes a matrix `L` and
the convergence of every entry of `D.transition ^ k n` to `L`. Its proved
conclusion is the equivalence between convergence of the output average
and constancy of the corresponding limiting output column. It does not
assert existence or computability of `L`.

In [EffectiveFrequency](../TaylorGalois/EffectiveFrequency.lean),
`convergence_switch` and `other_switch` take arbitrary Boolean tests and
prove the required semantic equivalences. The
[proof guide](REVIEW.md) explicitly records the missing Turing-machine
indexing layer. [AlphabetPromise](../TaylorGalois/AlphabetPromise.lean)
contains genuine `Partrec` non-RE statements for a different explicit
bounded-alphabet template family; its full applications retain their
probability input.

Generic base change is already covered: `alternating_base_change_iff` in
[CentralTransfer](../TaylorGalois/CentralTransfer.lean) and
`Prescription.GaloisRealization.base_change` in
[PrescribeBaseChange](../TaylorGalois/PrescribeBaseChange.lean) have their
stated hypotheses and actual action conclusions. Their existence does
not by itself supply the missing exponential specialization.

The unrestricted positive-multiplier Galois-frequency assertion in
`rem:katz-multipliers` is a question in the manuscript. It is distinct
from the now-complete six-multiplier theorem and should not be listed as
an established theorem whose proof merely awaits transcription.

The repository's [statement audit](Statements.lean) exposes actual theorem
types, and the [validation record](VALIDATION.md) reports the checks on the
code. This scope note records which manuscript assertions those checks
do and do not cover.
