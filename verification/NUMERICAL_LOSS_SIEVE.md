# Exact upper bounds for the numerical prime-loss corollary

The coefficient-two interval progression sieve and the two block-exclusion
budgets are proved in Lean at the manuscript's numerical onset. The explicit
prime-supply lower bound is still missing. Consequently these results advance,
but do not complete, the exact-onset Galois corollary.

## An unconditional interval Brun–Titchmarsh theorem

In `TaylorGalois.Primes.SharpBrunTitchmarsh`, the theorem
`interval_progression_bound` has the following content. Let `q>0`, `x≥0`,
and `y/q≥15000`. If a finite set `T` consists of primes satisfying

\[
x<p\le x+y,\qquad p\equiv a\pmod q,
\]

then

\[
|T|<\frac{2y}{\varphi(q)\log(y/q)}.
\]

The endpoints `x,y` are real, and no coprimality premise on `a` is needed.
This is an actual finite-prime-count theorem with no prime-estimate
hypothesis. It is proved in
[Interval.lean](../TaylorGalois/SharpBrunTitchmarsh/Interval.lean).

The seven supporting modules adapt the weighted Hilbert inequality,
weighted large sieve, arithmetic large sieve, and squarefree-totient
denominator estimates from the pinned Atlas development. Their source,
license, exact hashes and reversible compatibility patch are recorded in
[atlas_bt/SOURCE.md](atlas_bt/SOURCE.md). The project supplies the interval
translation and strengthens the available denominator margin to handle
rounding of the progression indices while retaining the coefficient two.
The compiler and Mathlib pins are unchanged.

## The exact numerical conditions needed by the manuscript

Put

\[
Q=\operatorname{lcm}(b\operatorname{rad}(b),6),\qquad
\kappa=\frac{b}{8c},\qquad
T=\frac{\kappa n}{\varphi(Q)\log n},
\]

where `b≥2` and `c∈{1,2}`. The original threshold gives

\[
n\ge e^{60},\qquad Q\le5\log n,\qquad \kappa\ge\frac18.
\]

These deductions are `NumericalLoss.threshold_log_bounds` and the final
wrapper in [NumericalLossSieve](../TaylorGalois/NumericalLossSieve.lean).
For any `0<ell≤sqrt(n)`,
`NumericalLoss.block_interval_ratio` proves

\[
\frac{\kappa n}{Q\ell}\ge15000.
\]

Thus the interval theorem applies everywhere it is used. No further
starting-degree or sufficiently-large hypothesis is added. The proof uses
the ninth Taylor term of the real exponential to obtain
`sqrt(n)≥600000 log(n)` from `n≥exp(60)`.

## Smaller block: the strict two-thirds bound

Let `ell≥5` be prime with `ell≤sqrt(n)`. Suppose the actual Newton indices
satisfy

\[
a+bj=cp,\qquad \gcd(j,Q)=1,\qquad \ell\mid j.
\]

For primes in one class modulo `Q`, these relations imply that the discarded
primes occupy one class modulo `Q ell`. Coprimality of `ell` with `Q` follows
from an actual index in a nonempty discarded set; the empty case is handled
separately. Cancellation of `c` modulo `ell` follows from `c|Q`.

The theorem `NumericalLoss.index_divisor_loss_at_threshold` proves, for the
actual wider manuscript interval

\[
6\kappa n<p\le7\kappa n,
\]

that the discarded set `E` satisfies

\[
|E|<\frac{2\kappa n}
 {\varphi(Q)(\ell-1)\log(\kappa n/(Q\ell))}
\le\frac23T.
\]

The logarithmic inequality is proved in
[NumericalLossLogBudget](../TaylorGalois/NumericalLossLogBudget.lean).
For `ell≤10` it uses a three-quarters logarithmic lower bound; for
`ell>10` it uses a one-third bound and `ell−1≥9`. Together they give

\[
3\log n\le(\ell-1)\log(\kappa n/(Q\ell)).
\]

## Larger block: the strict one-percent bound

The elementary theorem `NumericalLoss.card_of_divisible_indices` proves

\[
|E|\le\lfloor n/d\rfloor+1
\]

for any distinct values `p` with indices `0≤j≤n`, `d|j`, and `a+bj=cp`,
provided `c>0`. It injects each `p` into the quotient `j/d`; the linear
relation makes this map injective. This step does not need primality.

If `n/d≤floor(sqrt(n))`, then `NumericalLoss.large_index_divisor_bound`
proves

\[
|E|\le\sqrt n+1<\frac{T}{100}.
\]

The last strict inequality follows from the tenth exponential Taylor term,
which gives `sqrt(n)≥10000(log(n))²` for `n≥exp(60)`. All constants are checked
in [NumericalLossLargeDivisor](../TaylorGalois/NumericalLossLargeDivisor.lean).

## The complete deduction from the remaining theta input

The explicit Bennett–Martin–O'Bryant–Rechnitzer progression estimate is not
proved by this development. The scalar conversion of its two endpoint
bounds into total supply `>4T/5` is now proved, using `3*phi(Q)≤Q` and the
original `Q≤5 log n` threshold. Both endpoints are proved to lie in its exact
piecewise domain.

The actual block-survivor count, short-cycle supply and final Galois bridge
are also proved from that visible lower input. The short-cycle argument
uses the upper sieve to remove the bottom eighth of the wide interval,
then excludes at most nine indices whose complements divide the degree.
It does not assume a second prime-supply theorem.

[NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md) gives the complete deduction
and the public theorem names. No lower estimate is included as a new axiom
or silently inferred from these upper bounds.

The existing `Slice.numerical_loss` theorem already proves the corresponding
eventual Galois conclusions and frequency assertions. Its narrower interval
and existential threshold cannot be identified with this explicit onset
without an additional proof. [NUMERICAL_PRIME_LOSS](NUMERICAL_PRIME_LOSS.md)
states the exact remaining target and explains this interval distinction.

The principal endpoints and their transitive axioms are exposed in
[Statements.lean](Statements.lean). The full proof-source build and
module-origin axiom audit are recorded in [VALIDATION](VALIDATION.md).
