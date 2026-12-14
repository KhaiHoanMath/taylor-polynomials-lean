# Whole-manuscript scope — 14 December 2026

The headline Theorems A–E have complete Lean proofs, with their exact
statements listed in [README](../README.md). This continuation also closes
several further manuscript assertions. The entire revised manuscript is
**not yet fully formalized**: the remaining mathematical inputs are listed
below, and no successful build or axiom audit is treated as discharging
a hypothesis still present in a theorem type.

The reference is the supplied 13 December manuscript. LaTeX labels are
used where available because proposition numbering can change.

## Completed conclusions

| Manuscript result or family | Checked scope | Entry point |
| --- | --- | --- |
| Theorems A–E | Complete, including the uniform sharp exceptional bound in B | [Main theorem table](../README.md#main-results) |
| Arbitrary logarithmic savings | `UniformPNT` and `PolylogPrimes` are proved; the final conclusions are unconditional | [LogSavingComplete](../TaylorGalois/LogSavingComplete.lean) |
| Positive `N=1` and signed rational families | Complete for every `n ≥ k ≥ 1`, including exactly the signed exceptional pairs `(6,2)` and `(6,5)` | [DECEMBER](DECEMBER.md) |
| Six small multipliers | Complete eventual classifications and totient frequencies for every `N ∈ {2,3,4,6,8,16}` and every positive even `k` | [SMALL_MULTIPLIERS](SMALL_MULTIPLIERS.md) |
| General polynomial-weight appendix cutoff | Complete for all denominators at the general cutoff, including the `100J` prefix term | [PrimeSupplyBudgetPolynomialTail](../TaylorGalois/PrimeSupplyBudgetPolynomialTail.lean) |
| Reduced half-integral binomial cutoff | Complete alternating/symmetric classification in every degree `n ≥ ceil(max(100|a|,R_F))`, including all composite degrees | [HALF_TWIN_COVER](HALF_TWIN_COVER.md) |
| Reduced half-integral reciprocal rows, margin zero | Irreducibility, alternating containment and odd-degree symmetry in every degree at the same reduced cutoff; every weight through the degree is nonzero and a unit at all primes above the degree | [HalfReducedBinomial](../TaylorGalois/HalfReducedBinomial.lean) |
| Positive-margin half-integral rows | The exact reduced cutoff works for every degree below `2^80`; all degrees are covered with the additional bound `100*ceil(C) ≤ n` | [HalfReducedBinomial](../TaylorGalois/HalfReducedBinomial.lean) |
| Polynomial weights at the reduced half-integral cutoff | Complete in every degree under the exact reduced appendix hypotheses, over every number field | [HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md) |
| `prop:factorial-powers` | Complete, with the stronger signed irreducibility range `n>k≥1`, the exact `max(50,2k,B_F)` alternating threshold and other frequency zero | [FACTORIAL_FAMILIES](FACTORIAL_FAMILIES.md) |
| First Mittag–Leffler family with unit multipliers | Complete for every positive step, with irreducibility in every positive degree, explicit alternating threshold and other frequency zero | [FactorialMittagUnit](../TaylorGalois/FactorialMittagUnit.lean) |
| Bounded-alphabet measure/category and effective oscillation | Complete: `FourPrimeEstimate` is proved for every positive law satisfying the Fourier test; the constructed law works from 26 letters and the uniform law from 35 | [BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) |
| Both bounded Mittag–Leffler families | Full other-frequency-zero conclusions for all fixed multiplier bounds and all fixed number fields, allowing independent coefficient rows in each degree | [FACTORIAL_FAMILIES_COMPLETION](FACTORIAL_FAMILIES_COMPLETION.md) |
| General factorial progressions and fixed exponential shifts | Density-one rational irreducibility for every fixed positive step and nonnegative factorial shift, with a unit constant multiplier and bounded nonzero leading multiplier | [FactorialGeneralDensity](../TaylorGalois/FactorialGeneralDensity.lean), [FactorialShiftIrreducible](../TaylorGalois/FactorialShiftIrreducible.lean) |
| Fixed positive factorial shifts of the exponential | Rational alternating containment has density one and other frequency zero for every fixed positive shift; the full frequency triple is `(1,0,0)` for every odd shift | [FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md) |
| `thm:automatic` | Complete with exactly `lcm(1,...,s)`, a constructed rational limit, recurrent-state graph endpoint tests, and identification of the executable certificate matrix with that canonical limit | [AUTOMATIC](AUTOMATIC.md) |
| `thm:undecidable` | Convergence and nonconvergence are nonsemidecidable for actual `Nat.Partrec.Code` coefficient programs. Under a full-triple convergence promise, so are membership and nonmembership of the other-frequency limit in `{0,1}`. The positive, entire, order-zero promises are retained | [PROGRAMS](PROGRAMS.md) |
| `thm:attainable` | Complete over the rational base field used in the manuscript: attainable symmetric frequencies are exactly the limit-computable values in `[0,1]`, with positive entire order-zero realizations | [EffectiveProgramConverse](../TaylorGalois/EffectiveProgramConverse.lean) |
| Effective arbitrary positive coefficient bounds | One actual coefficient program realizes each limit-computable value in `[0,1]` simultaneously over every fixed number field, below any positive computable real bound stream for degrees at least two | [EffectiveProgramBounds](../TaylorGalois/EffectiveProgramBounds.lean) |
| Attainable cluster sets and lower/upper pairs | Exact equality for scalar symmetric frequencies over the rationals with the corresponding classes for computable Boolean sets, including nonconvergent cases | [EffectiveProgramSpectrum](../TaylorGalois/EffectiveProgramSpectrum.lean) |
| Schur's unshifted exponential sections | Exact rational root-action groups and both discriminant formulas, in all stated degrees | [ExponentialRational](../TaylorGalois/ExponentialRational.lean), [ExponentialDiscriminant](../TaylorGalois/ExponentialDiscriminant.lean) |
| `eq:exponential-base` | Complete over every number field: `(1/2,1/2,0)` if minus one is a square and `(3/4,1/4,0)` otherwise | [EXPONENTIAL_FIELD](EXPONENTIAL_FIELD.md) |
| Periodic rational functions | The period-two family is other from degree three; complete-block factorization and `liminf o_f(N) ≥ 1/d` for `P/(1-X^d)`, `d≥3`, `deg P=d-1` | [FrequencyPeriodic](../TaylorGalois/FrequencyPeriodic.lean) |

The certified random-polynomial laws have unconditional rational
irreducibility and alternating-or-symmetric Galois probability estimates.
The final power saving is `A*n^(-1/2048000000)`, eventually in the degree,
for every positive normalized law satisfying the Fourier test. The starting
degree may depend on the law. The actual finite coefficient law is identified
with the iid Taylor-row model; finite initial degrees are absorbed into the
constant required by `FourPrimeEstimate`. See
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md).

## Remaining assertions

| Manuscript statement | Exact remaining work |
| --- | --- |
| Uniform exact `2C` cutoff for arbitrary positive-margin half-integral rows | The remaining region has `n ≥ 2^80` and `n < 100*ceil(C)`, together with the original cutoff assumptions. Prime degrees and the supported composite class are already covered. The unrestricted short-cycle test is proved; the required quantitative small-block residue estimate remains. |
| Numerical prime-loss corollary | `Slice.numerical_loss` proves the eventual conclusions with the specified allowance. The manuscript's explicit starting degree still needs the explicit progression and interval sieve estimates; see [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md). |
| Sharp numerical ranges in `prop:mittag` | Both bounded-family other-frequency conclusions are proved. The first family has a larger explicit elementary cutoff, with the manuscript cutoff proved for `B≤5` and `B≤m`. The sharp universal first- and second-family starting degrees remain; see [the exact scope](FACTORIAL_FAMILIES_COMPLETION.md). |
| Weinbaum's even positive factorial shifts of the exponential family | Density-one irreducibility, actual inertia cycles, primitivity, alternating containment and other frequency zero are proved. Every odd shift already has the full triple `(1,0,0)`. For even positive shifts, discriminant nonsquareness in density one remains; see [FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md). |

The unrestricted positive-multiplier Galois-frequency assertion in
`rem:katz-multipliers` is a **question** in the manuscript. It is distinct
from the complete six-multiplier theorem and is not an established theorem
whose proof merely awaits formalization.

## Precise interfaces and interpretation

The attainable converse uses a total computable full-symmetry test for
arbitrary rational polynomials, with sound and complete algebraic
certificates. An auxiliary field containing all roots supplies only an
upper bound on the splitting-field degree. Equality is used in the
completeness proof with the actual splitting field. The resulting converse
is over the rational base field, as in `thm:attainable`; the forward
prescription works over every fixed number field. No generic decision of
relative Galois groups over an arbitrarily encoded number field is claimed.

The automatic interface retains the manuscript's reachable finite digit
system, initial zero-loop and bounded rational output assumptions. Its
canonical-period theorem and graph tests apply under those exact
hypotheses. Neither irreducibility of the transition matrix nor a single
recurrent class is assumed.

The new half-integral certificate covers exactly the degrees from
1,036,785 through `2^80−1`. It meets the earlier finite range and the
existing analytic range without a gap. It uses finitely many certified
twin primes and assumes no theorem about infinitude of twin primes.
The positive-margin finite theorem uses the manuscript's exact `2C`
cutoff, while the all-degree positive-margin theorem additionally requires
`100*ceil(C) ≤ n`. The polynomial-weight reduced cutoff is now complete in every degree: the
sharper elementary range starts at `10^6` and overlaps the finite proof through
1,036,784. See [HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md).
The unrestricted high-window short-cycle test is proved at the exact
`2C` margin in [HalfHighShort](../TaylorGalois/HalfHighShort.lean). The
remaining analytic input for the full group conclusion is the quantitative
avoidance of small block-divisor residue classes in that high window;
[HALF_REMAINING](HALF_REMAINING.md) states the precise missing estimate.

Pure factorial families are not obtained by cancelling the denominator
in the reciprocal polynomial-weight theorem: that cancellation violates
its nonvanishing condition at `−a/b`. They have their own proofs.
The Schur exponential source has its original attribution, license,
pinned revision and exact adaptation record in
[schur_exponential/SOURCE.md](schur_exponential/SOURCE.md).

[Statements.lean](Statements.lean) exposes actual theorem types and
[VALIDATION](VALIDATION.md) records the compiler, provenance and transitive
axiom checks. Declaration counts include finite certificates and generated
infrastructure; they are not counts of distinct mathematical results.
