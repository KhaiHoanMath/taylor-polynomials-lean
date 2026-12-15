# The exact-onset Galois deduction and its remaining theta input

The numerical prime-loss corollary has been reduced to two explicit
inequalities for actual prime sums. The interval sieve, every discarded-set
upper bound, the actual Newton indices, the short cycle, the block tests,
and the number-field Galois deduction are proved at the original threshold.
The two theta inequalities themselves remain unproved. This is a conditional
reduction of the remaining corollary, not a claim of an unconditional
numerical prime-distribution theorem.

The public endpoints are in
[NumericalLossTheta.lean](../TaylorGalois/NumericalLossTheta.lean):

- `group_at_threshold_of_theta_bounds` displays the two endpoint estimates
  for the selected reduced progression class.
- `group_at_threshold_of_uniform_theta_bounds` constructs that class from
  the coprime rational parameter and retains the manuscript's original
  congruence modulo `b * rad(b)`. Its two estimates are explicitly assumed
  for every reduced class.
- `group_at_threshold_of_progression_estimate` takes the precise
  progression theta estimate on its piecewise domain as an explicit
  argument and supplies both domain checks and the whole deduction.

The intermediate
[`group_at_threshold_of_packet_lower_bound`](../TaylorGalois/NumericalLossGroup.lean)
instead displays the sufficient prime-supply lower bound needed by its proof:
the actual wide packet has more than `4T/5` members. None of these inputs
is declared as an axiom or filled by an analytic theorem from the literature.

## Exact parameters and actual finite sums

Let `a/b` be in lowest terms, `b≥2`, and let `c` be the manuscript's scale:
two if both numerator and denominator are odd, and one otherwise. Put

\[
Q=\operatorname{lcm}(b\operatorname{rad}(b),6),\qquad
\kappa=\frac b{8c},\qquad
U=6\kappa n,\quad V=7\kappa n,\quad
T=\frac{\kappa n}{\varphi(Q)\log n}.
\]

The degree satisfies the original `PrimeSupply.threshold F a b C`, with
`C≥0`. In particular,

\[
n\ge e^{60},\qquad Q\le5\log n,\qquad
\frac3{16}\le\kappa\le\frac5{48}\log n.
\]

`NumericalLoss.theta Q r x` is the finite sum of `log p` over natural
primes `p≤x` with `p≡r mod Q`. Its definition uses `Nat.primesLE` and the
natural floor of the real endpoint. The membership lemmas handle those
floors exactly. The packet is the set difference of the two prime prefixes,
and its logarithmic mass equals `theta Q r V - theta Q r U`.

The remaining hypotheses are precisely

\[
\left|\theta(U;Q,r)-\frac U{\varphi(Q)}\right|
 <\frac U{160\log U},\qquad
\left|\theta(V;Q,r)-\frac V{\varphi(Q)}\right|
 <\frac V{160\log V}.
\]

They are inequalities for these actual sums, rather than abstract quantities
that happen to have the same names.

## The exact lower-count conversion

The condition `6|Q` is essential to the numerical margin. The elementary
theorem `three_mul_totient_le` proves

\[
3\varphi(Q)\le Q.
\]

It injects the reduced residues into the two possible classes `1,5 mod 6`
and the corresponding quotient. Thus
`phi(Q)≤(5/3)log n`, without replacing the original `Q/5` threshold by
the stronger `Q` threshold.

The logarithmic estimates in
[NumericalLossThetaBudget.lean](../TaylorGalois/NumericalLossThetaBudget.lean)
give

\[
\log n\le\log U,\quad \log n\le\log V,
\quad \log V\le\frac{27}{25}\log n.
\]

Subtracting the two displayed theta bounds therefore yields

\[
\sum_{p\in S}\log p>
\left(1-\frac{13}{96}\right)\frac{\kappa n}{\varphi(Q)}
=\frac{83}{96}\frac{\kappa n}{\varphi(Q)}.
\]

Each summand is at most `(27/25)log n`, so

\[
|S|>\frac{2075}{2592}T>\frac45T.
\]

The last comparison has the positive margin `7/12960`. All inequalities,
including positivity of denominators and the conversion from logarithmic
mass to cardinality, are Lean proofs. The endpoint
`intervalPacket_card_of_theta_bounds` applies them to the actual prime set.
The manuscript obtains the stronger intermediate factor `415/512` using
a sharper logarithmic estimate. The bound proved here suffices for the
same `4/5` count, exceptional-prime allowance and final cutoff.

## Every upper loss is supplied by a proof

[NUMERICAL_LOSS_SIEVE](NUMERICAL_LOSS_SIEVE.md) explains the sharp interval
Brun–Titchmarsh proof and the two block losses. For every factorization
`n=m*r`, `2≤m≤r`, the primes whose indices are divisible by `m` cost less
than `2T/3`; those divisible by `r` cost less than `T/100`. The coefficient
exception set costs at most `T/100`. Hence more than `T/10` primes survive
each block test. The relevant endpoint is `block_survivor_card`.

The short-cycle test needs no additional lower estimate for a narrower
interval. `bottom_eighth_prime_card_lt` proves that

\[
6\kappa n<p\le\frac{49}{8}\kappa n
\]

contains fewer than `T/3` primes of the selected progression. Moreover,
the actual indices satisfy `25j≤22n`. If `(n-j)|n`, the quotient
`n/(n-j)` lies in `range 9` and determines the index, hence the prime.
There are at most nine such primes. The theorem
`complement_divisor_loss` puts their count below `T/100` at the same onset.
After these exclusions and the coefficient exception set,
`short_survivor_card` still leaves more than `T/10` primes.

## From retained primes to the actual Galois group

The arithmetic profile constructs an integer index with

\[
a+bj=cp,\qquad \gcd(j,Q)=1.
\]

`wide_index` proves that it is a natural Newton witness, with

\[
2\le j,\qquad j+2\le n,\qquad
149n<200j,\qquad25j\le22n,\qquad p>n+C.
\]

In the upper part of the window, `short_index` also proves
`4(n-j)+7≤n`. The lower-count margin supplies two distinct primes and
therefore two distinct indices whose sum is not `n`. The existing weighted
Newton-polygon theorem gives irreducibility. The actual two-edge inertia
cycles satisfy both numerical tests in `Inertia.Tests`; the checked group
criterion then gives alternating containment and full symmetry in odd degree.

The conclusions concern

\[
f(X)=\sum_{i=0}^{n}u_i\frac{a}{a+bi}X^i
\]

mapped from the rationals to the chosen number field. Every `u_i` through
degree `n` is assumed nonzero. At each retained prime, `GoodWeights`
requires integrality of every weight and valuation zero at `0,j,n`.
The ramification condition is obtained from the original threshold.
The class-selection wrapper proves that these retained primes lie in
the manuscript's congruence `cp≡a+b mod b*rad(b)`.

## The precise analytic boundary

The required external mathematical result is the explicit progression
estimate of Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.2 with
(1.10)–(1.12), in the authors'
[paper](https://personal.math.ubc.ca/~andrewr/pubs/EBPAP.pdf). Its convenient
cutoff is

\[
x_0(Q)=
\begin{cases}
8\cdot10^9,&Q\le10^5,\\
\exp(0.03\sqrt Q(\log Q)^3),&Q>10^5.
\end{cases}
\]

[NumericalLossThetaDomain.lean](../TaylorGalois/NumericalLossThetaDomain.lean)
proves that both `U` and `V` are at least this exact cutoff at the original
onset. It does not prove the theta estimate. The finite residue and
numerical domain checks therefore introduce no further mathematical
assumption, but the progression estimate remains a substantial unfinished
analytic formalization.

The unconditional eventual conclusion and the frequency statements were
already proved in `Slice.numerical_loss`. This continuation does not change
their scope. A standard-axiom audit of the new implications checks their
proofs; it does not discharge their displayed theta hypotheses.
