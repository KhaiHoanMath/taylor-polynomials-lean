# Numerical prime-loss onset: remaining work

**Status.** The manuscript's numerical allowance, eventual group conclusions,
square-root exceptional count, and limiting frequencies are formalized. The
assertion that the group conclusions hold from the manuscript's specified
starting degree remains unfinished. The coefficient-two progression upper
estimate and both block-loss budgets are now proved at the required onset;
[NUMERICAL_LOSS_SIEVE](NUMERICAL_LOSS_SIEVE.md) records their exact statements.
The short-cycle supply and final Galois assembly are now proved from two
explicit endpoint theta estimates; their exact applicability domain is also
proved. The progression theta estimate itself is the remaining formalization
input. [NUMERICAL_LOSS_THETA](NUMERICAL_LOSS_THETA.md) exposes the actual
finite sums and the complete conditional deduction.

## Exact target

Write the nonintegral rational parameter as `a/b` in lowest terms, with
`b ≥ 2`, and let `C ≥ 0`. For a fixed number field `F`, set

\[
M=b\operatorname{rad}(b),\qquad Q=\operatorname{lcm}(M,6),\qquad
H=\max\{3,|a|,b,C+1,R_F\},
\]

\[
N(a,b,C,F)=\left\lceil
\max\left\{e^{\max(60,Q/5)},100H\right\}\right\rceil.
\]

The function `PrimeSupply.threshold` in
[PrimeSupplyThreshold](../TaylorGalois/PrimeSupplyThreshold.lean) defines this
exact threshold. Its `R_F` is the least positive bound above which every
rational prime is unramified in `F`.

Let `c = 2` when `a` and `b` are both odd, and `c = 1` otherwise. Put

\[
\kappa=\frac b{8c},\qquad U=6\kappa n,\qquad V=7\kappa n,
\qquad W=V-U=\kappa n.
\]

The prime-loss corollary permits the required coefficient valuations at
`j = (cp-a)/b` to fail for at most

\[
\frac{\kappa n}{100\varphi(Q)\log n}
=\frac{bn}{800c\varphi(Q)\log n}
\]

primes satisfying `U < p ≤ V` and `cp ≡ a+b (mod M)`. Together with the
other row hypotheses, including nonzero rational weights for every `i ≤ n`,
the target gives irreducibility, alternating containment, and symmetry in odd
degree for **every** `n ≥ N(a,b,C,F)`.

## What is already checked

`Slice.numerical_loss` in [SliceMain](../TaylorGalois/SliceMain.lean) proves
`LargeWithCount` for the actual Taylor-section Galois image. Its `Loss`
hypothesis, defined in [SliceSize](../TaylorGalois/SliceSize.lean), uses the
displayed allowance in a selected reduced residue class modulo `Q` and is
imposed eventually. [SliceProfile](../TaylorGalois/SliceProfile.lean) constructs
the needed residue and verifies the index congruences. A bound on failures in
the manuscript's class modulo `M` also bounds failures in this selected class.

The group argument in [SliceGroup](../TaylorGalois/SliceGroup.lean) and the
fixed-divisor estimates in [SliceAvoid](../TaylorGalois/SliceAvoid.lean) use
asymptotic progression limits. [ProgressionLimit](../TaylorGalois/ProgressionLimit.lean)
proves the fixed-modulus prime number theorem. The stronger
[UniformAP](../TaylorGalois/UniformAP.lean) uses the pinned Siegel–Walfisz
development, but its constants and starting degrees are existential. These
results do not identify their onset with the displayed `N`.

The separate `group_of_card_at_threshold` theorem in
[PrimeSupplyBudgetGroup](../TaylorGalois/PrimeSupplyBudgetGroup.lean) does have
an explicit onset. It allows only `E.card + 2 ≤ floor(sqrt n)` and requires
good weights at every remaining witness prime. The present corollary permits
order `n/log n` failures and constrains only its specified interval and
congruence classes. That elementary theorem therefore does not close this
remaining statement.

## A separate explicit logarithmic allowance for the full half-integral window

[HalfHighLoss](../TaylorGalois/HalfHighLoss.lean) now proves a group
theorem allowing order `n/log n` coefficient failures from the explicit
onset `n≥2^80`. This theorem uses the **full high window**
`3n/2<p≤2n` for denominator two. Its hypotheses are `a` odd,
`100|a|≤n`, `100J≤n`, unramified primes above `n`, and nonzero weights
through degree `n`. At every retained witness with `j≥J`, the original
three-vertex `GoodWeights` condition is imposed.

The exceptional prime set `E` may satisfy either the product budget

\[
\prod_{p\in E}p\le2^{\lfloor n/2000\rfloor}
\]

or the sufficient, fully explicit cardinal budget

\[
(\lfloor\log_2(2n)\rfloor+1)|E|\le\lfloor n/2000\rfloor,
\qquad p\le2n\quad(p\in E).
\]

The conclusions concern the actual mapped reciprocal row: irreducibility,
alternating containment and full symmetry in odd degree. The wrapper
`half_group_of_high_logarithmic_loss_at_margin` retains the exact `2C≤n`
margin and requires weights to be units at primes above `n+C` outside `E`.
The proof charges the exceptional product against the surplus in the
new high-window product estimates.

This closes an explicit full-window variant. The manuscript's narrower
interval, progression classes, allowance and exact starting degree
remain as specified above; this new theorem does not imply them.

## Explicit analytic inputs and their status

The manuscript's appendix uses the following inputs, for a reduced residue
`ρ` modulo `Q`.

1. **An explicit progression prime estimate:**
   \[
   \left|\theta(x;Q,\rho)-\frac{x}{\varphi(Q)}\right|
   <\frac{x}{160\log x}\qquad(x\ge x_0(Q)),
   \]
   where `x₀(Q) = 8·10⁹` for `Q ≤ 10⁵` and
   `x₀(Q) = exp(0.03 sqrt(Q) (log Q)³)` otherwise. The primary source is
   [Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.2 and (1.10)–(1.12)](https://personal.math.ubc.ca/~andrewr/pubs/EBPAP.pdf).

2. **The interval Brun–Titchmarsh bound with coefficient two — now proved
   in the required range.** For
   `n = mr`, `2 ≤ m ≤ r`, and a prime `ℓ ≥ 5` dividing `m`, after the
   coprimality reductions the unwanted primes occupy one reduced class
   modulo `Qℓ`. The required bound is
   \[
   E(m)\le E(\ell)
   <\frac{2W}{\varphi(Q)(\ell-1)\log(W/(Q\ell))}.
   \]
   The manuscript cites Montgomery–Vaughan, Theorem 2, equation (1.10).

The first estimate remains unproved in the checked dependency closure.
For the second, the new
[interval theorem](../TaylorGalois/SharpBrunTitchmarsh/Interval.lean) proves
the exact coefficient-two upper bound whenever `y/q≥15000`. At the original
onset, `NumericalLoss.block_interval_ratio` proves this condition for
`y=κn`, `q=Qℓ`, and `ℓ≤sqrt(n)`. The application to actual index-divisibility
sets is `NumericalLoss.index_divisor_loss_at_threshold`. Its coprimality
and lifted-congruence conditions are proved from the indices.

The weighted large-sieve proof is adapted from the pinned
[Atlas source](atlas_bt/SOURCE.md); the arbitrary-real-interval translation
and the numerical application are local proofs. The earlier pinned PNTAnd module
[`BrunTitchmarsh.lean`](https://github.com/kimihiro64/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/BrunTitchmarsh.lean)
proves `primesBetween_le`, an explicit bound
`2y/log z + 6z(1+log z)³` for all primes in an interval. It does not supply
the progression estimate above. The new weighted-sieve proof supplies the
required upper estimate independently of that older endpoint.

## Why the existing packet needs a different explicit argument

[Slice](../TaylorGalois/Slice.lean) uses
`0.81bn/c < p ≤ 0.82bn/c`. For this interval, the ratio of the sum of
endpoints to the width is `163`; in the manuscript's interval it is `13`.
Subtraction of two BMOR bounds incurs this ratio. Under only
`φ(Q) ≤ Q/3 ≤ 5 log(n)/3`, the narrow interval's resulting error bound can
exceed its main term. Substituting BMOR into `Slice.Profile.total` therefore does not
recover the claimed onset.

The explicit proof must use the wider manuscript interval. Its
appendix establishes total supply `> 4T/5`, smaller-factor loss `< 2T/3`,
and larger-factor loss `< T/100`, where `T = W/(φ(Q) log n)`. The latter
two bounds are now proved in Lean. Together with the displayed supply hypothesis they leave `> T/10` block
witnesses. The new short-cycle argument discards the bottom eighth of this
same wide interval using the sharp upper sieve; it needs no separate
narrow-interval lower estimate. Coefficient failures cost at most `T/100`.
The exact endpoint-to-count conversion and the complete inertia/Galois
assembly are now proved in [NumericalLossTheta](../TaylorGalois/NumericalLossTheta.lean).
Its remaining theta estimates are explicit theorem arguments. The current
eventual `Slice` proof continues to supply the unconditional exceptional-count
and frequency conclusions.
