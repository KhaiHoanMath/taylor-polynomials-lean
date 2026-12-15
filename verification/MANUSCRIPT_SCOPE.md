# Whole-manuscript scope — 15 December 2026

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
| Positive-margin half-integral rows | Complete at exactly `ceil(max(100|a|,2C,R_F))`, in every degree, with irreducibility, alternating containment, odd-degree symmetry and exact discriminant tests | [HalfHighClassification](../TaylorGalois/HalfHighClassification.lean), [HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md) |
| Explicit logarithmic prime losses in the full half-integral upper window | Complete from `n≥2^80` with the product budget `2^floor(n/2000)` or the sufficient binary-log cardinal budget; this is a separate interval from the manuscript corollary | [HalfHighLoss](../TaylorGalois/HalfHighLoss.lean), [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md) |
| Polynomial weights at the reduced half-integral cutoff | Complete in every degree under the exact reduced appendix hypotheses, over every number field | [HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md) |
| `prop:factorial-powers` | Complete, with the stronger signed irreducibility range `n>k≥1`, the exact `max(50,2k,B_F)` alternating threshold and other frequency zero | [FACTORIAL_FAMILIES](FACTORIAL_FAMILIES.md) |
| First Mittag–Leffler family with unit multipliers | Complete for every positive step, with irreducibility in every positive degree, explicit alternating threshold and other frequency zero | [FactorialMittagUnit](../TaylorGalois/FactorialMittagUnit.lean) |
| Bounded-alphabet measure/category and effective oscillation | Complete: `FourPrimeEstimate` is proved for every positive law satisfying the Fourier test; the constructed law works from 26 letters and the uniform law from 35 | [BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) |
| Both bounded Mittag–Leffler families | Full other-frequency-zero conclusions for all fixed multiplier bounds and all fixed number fields, allowing independent coefficient rows in each degree | [FACTORIAL_FAMILIES_COMPLETION](FACTORIAL_FAMILIES_COMPLETION.md) |
| Sharp Mittag–Leffler cutoffs | First family complete at its original `N₁` for every bound; second-family rational irreducibility at the sharp range, without exceptions for `m≥3`; exact group ranges for `m∈{2,3,4,6,12}`, retaining the manuscript's exceptional-set condition at `m=2` | [FACTORIAL_SHARP_CUTOFFS](FACTORIAL_SHARP_CUTOFFS.md) |
| Second Mittag–Leffler cutoff, every step on a finite range | Exact original `N₂` through degree 220,014,741, for every `m≥3` and for `m=2` outside the manuscript's exceptional set; actual number-field discriminant classifications | [FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md) |
| Numerical prime-loss deductions at the exact onset | Coefficient-two progression sieve, every block and short-cycle upper loss, exact theta applicability domain, and the full actual-polynomial Galois deduction from two visible theta endpoint bounds | [NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md), [NUMERICAL_LOSS_SIEVE](NUMERICAL_LOSS_SIEVE.md) |
| General factorial progressions and fixed exponential shifts | Density-one rational irreducibility for every fixed positive step and nonnegative factorial shift, with a unit constant multiplier and bounded nonzero leading multiplier | [FactorialGeneralDensity](../TaylorGalois/FactorialGeneralDensity.lean), [FactorialShiftIrreducible](../TaylorGalois/FactorialShiftIrreducible.lean) |
| Fixed positive factorial shifts of the exponential | Complete rational Galois-frequency triple `(1,0,0)` for every fixed positive shift, including all even shifts and the degrees divisible by four | [FactorialShiftGaloisComplete](../TaylorGalois/FactorialShiftGaloisComplete.lean), [FACTORIAL_SHIFT_DENSITY](FACTORIAL_SHIFT_DENSITY.md) |
| Local even-shift discriminant and square-class fibers | Actual tame residue and pair Legendre formulas, uniform finite multiplicity and distinct-class bounds, and density zero for each fixed positive square-class representative at fixed positive product length | [FACTORIAL_SQUARE_CLASS_FIBERS](FACTORIAL_SQUARE_CLASS_FIBERS.md) |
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
| Numerical prime-loss corollary | `Slice.numerical_loss` proves the eventual conclusions with the specified allowance. The coefficient-two interval sieve, every upper loss, the theta domain check, the lower-count conversion, and the entire short-cycle/block/Galois assembly are proved at the required onset. The explicit progression theta estimate itself remains unproved; see [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md). |
| General-step numerical group range in `prop:mittag` | The first-family sharp cutoff and second-family sharp rational irreducibility are complete. When `n<220014742`, the second-family original group cutoff is proved for every `m≥3` and for `m=2` outside the manuscript's exceptional set. For steps outside `{2,3,4,6,12}`, the range `n≥220014742` still requires the unbounded Dusart prime-interval tail. See [FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md). |

The [analytic input source review](ANALYTIC_INPUT_REVIEW_2026-12-15.md)
records the precise missing constants and upstream hypotheses in the
inspected candidate libraries for these two inputs.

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
cutoff. The new high-window factorial-kernel proof closes every degree
at and above `2^80` under that same cutoff; the extra `100*ceil(C)`
condition has been removed from the public all-degree endpoint.
The polynomial-weight reduced cutoff is complete in every degree: the
sharper elementary range starts at `10^6` and overlaps the finite proof through
1,036,784. See [HALF_POLYNOMIAL_REDUCED](HALF_POLYNOMIAL_REDUCED.md).
The unrestricted high-window short-cycle test and small-block residue
avoidance are both proved. [HALF_HIGH_MARGIN](HALF_HIGH_MARGIN.md)
explains the factorial kernels, actual prime-product lower bounds,
residue-product upper bound and the resulting inertia tests.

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
