# Whole-manuscript scope — 14 December 2026

The checked headline results are Theorems A–E, with the exact statements
listed in [README](../README.md). The [December coverage report](DECEMBER.md)
describes the additional arithmetic, counting and bounded-alphabet results.
Neither a successful build nor an axiom audit establishes that every result
in the revised manuscript has been formalized.

This note records the broader statement-level audit of the supplied
13 December manuscript. Its remaining scope is wider than the earlier
five-item work list. Each row distinguishes the formalized conclusions from
the remaining assertions; a partial result is not counted as its stronger
manuscript statement.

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
- Rational irreducibility of the actual random polynomials is now
  unconditional for the uniform laws with at least 35 letters and for a
  constructed positive law with at least 26 letters. The finite and iid
  statements have an eventual bound `A*n^(-1/1000000)` and no probability
  theorem supplied as a premise. The complete common-degree sieve and
  repeated-factor Frobenius merging are included; see
  [RANDOM_CONTINUATION.md](RANDOM_CONTINUATION.md).
- The reduced half-integral cutoff now gives irreducibility in every
  degree, with no upper degree bound, and full symmetric groups in every
  prime degree. The full finite classification through 1,036,784 remains
  available. See [HALF_INFINITE.md](HALF_INFINITE.md).
- Signed reciprocal-factorial powers have unconditional irreducibility for
  every degree `n>k≥1`, for every choice of signs. Together with the exact
  `max(50,2k,B_F)` alternating-containment threshold, this completes the
  manuscript's factorial-power proposition and gives a stronger
  irreducibility range. Other frequency zero is also proved. See
  [FACTORIAL_FAMILIES.md](FACTORIAL_FAMILIES.md).
- The first Mittag–Leffler family with unit multipliers has irreducibility
  in every positive degree for every positive step, alternating containment
  at the explicit `max(50,4m,B_F)` threshold, and other frequency zero.
  The shifted family's exact logarithmic exceptional count and the
  even-step unit exceptional cutoff are also checked.
- Automatic frequencies have constructed rational power-subsequence limits
  and a total exact convergence decision. No limiting matrix or convergence
  hypothesis is supplied to the final algorithm. See [AUTOMATIC.md](AUTOMATIC.md).
- The numbered-program undecidability theorem now applies to actual total
  rational coefficient programs, including the positive-coefficient,
  entire, order-zero promise. Neither convergence nor nonconvergence is
  semidecidable; under a convergence promise, neither endpoint status nor
  its complement is semidecidable. Every limit-computable value in the unit
  interval, and every interval with limit-computable endpoints, has a
  coefficient-program realization. See [PROGRAMS.md](PROGRAMS.md).
- The period-two proposition for `(a+bX)/(1-cX²)`, with nonzero rational
  parameters `a,b,c`, holds from degree three, including its
  previously omitted cubic endpoint. For `P/(1-X^d)` with `d ≥ 3` and
  `deg P = d-1`, the complete-block factorization and lower other-frequency
  bound `liminf o_f(N) ≥ 1/d` are proved in
  [FrequencyPeriodic](../TaylorGalois/FrequencyPeriodic.lean).

## Further manuscript statements and remaining work

| Manuscript statement | Checked scope and remaining work |
| --- | --- |
| Full bounded-alphabet measure/category and effective oscillation results | Their deductions retain `FourPrimeEstimate`. Small integer factors and the full finite common-degree sieve now give unconditional rational irreducibility. The alternating/symmetric-group failure estimate still needs the additive-statistic, partition-anatomy and quantitative primitive-group arguments. |
| Reduced half-integral cutoff | Irreducibility is complete in every degree, and the full symmetric group is proved in every prime degree. The group classification for composite degrees beyond 1,036,784 remains unfinished. |
| Numerical prime-loss corollary | `Slice.numerical_loss` in `SliceMain.lean` proves the eventual conclusions with the stated loss allowance; the manuscript's explicit starting degree remains unfinished. |
| `prop:mittag` / `cor:bounded` | The first family is complete for `B=1` and every positive step. General Newton-edge and Galois-order ingredients, the exact logarithmic exceptional count and the even-step unit exceptional cutoff are proved. The general Allen–Filaseta irreducibility inputs and remaining shifted-family narrow-prime thresholds are not yet assembled into the full propositions. |
| `prop:factorial-powers` | Complete. The closed Sylvester–Schur argument proves signed irreducibility for every `n>k≥1`, covering all stated numerical alternatives. Alternating containment has the exact `max(50,2k,B_F)` cutoff without an irreducibility hypothesis; other frequency zero is unconditional. |
| `thm:automatic` | Existence and rationality of a limiting power subsequence, rationality of every existing frequency, and total exact convergence and endpoint decisions are proved. The paper's particular period `lcm(1,...,s)` and the identification of the endpoint test with its recurrent-state graph formulation remain separate identifications. |
| `thm:undecidable`, at the level of numbered coefficient programs | Complete for the stated convergence and endpoint nonsemidecidability claims, using actual `Nat.Partrec.Code` coefficient programs. The stronger promise of positive coefficients and an entire function of order zero is explicit. Endpoint tests retain the convergence promise. |
| `thm:attainable` | The limit-computable Boolean-density equivalence is complete, as are positive, entire, order-zero coefficient-program realizations for every limit-computable value and interval. The converse for arbitrary total coefficient programs still requires a verified general algorithm recognizing the relevant Galois labels; see [PROGRAMS.md](PROGRAMS.md). |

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

The older interface `Frequency.DigitSystem.matrix_limit_criterion` in
[FrequencyTransfer](../TaylorGalois/FrequencyTransfer.lean) still accepts a
limiting matrix. It is now applied to the constructed rational limit in
[AutomaticUniversal](../TaylorGalois/AutomaticUniversal.lean).
[AutomaticUniversalDecision](../TaylorGalois/AutomaticUniversalDecision.lean)
searches finite exact projection certificates and proves that the search
terminates. This closes the former limit-existence and rationality gaps,
with the differences in period and graph formulation recorded above.

In [EffectiveFrequency](../TaylorGalois/EffectiveFrequency.lean),
`convergence_switch` and `other_switch` take arbitrary Boolean tests and
prove the required semantic equivalences. The new
[numbered coefficient-program layer](../TaylorGalois/EffectiveProgramCoefficients.lean)
proves primitive-recursive arithmetic, partial-recursive certificate
search, termination and a computable compiler to the rational coefficients.
Its nonsemidecidability endpoints no longer assume such a compiler.
The indexed construction uses constant-one upper bounds. It is not
identified with the older `coefficientsQ` procedure for arbitrary
effectively supplied positive real bound streams; that more general
indexed interface is outside the new theorem's scope.
[AlphabetPromise](../TaylorGalois/AlphabetPromise.lean)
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
