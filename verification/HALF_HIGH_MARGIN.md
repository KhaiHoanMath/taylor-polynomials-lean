# The exact positive-margin half-integral cutoff

The public endpoint in `HalfHighGroup.lean` is

```lean
TaylorGalois.Reciprocal.half_group_of_reduced_threshold
```

For every number field `F`, odd integer `a`, real `C ≥ 0`, and degree

\[
n\ge \left\lceil\max\{100|a|,\,2C,\,R_F\}\right\rceil,
\]

it proves irreducibility, alternating containment, and full symmetry in
odd degree for the half-integral reciprocal row over `F`,

\[
g_n(X)=\sum_{j=0}^{n}u_j\frac{a}{a+2j}X^j.
\]

The weights are rational, are nonzero at every index through `n`, and
have valuation zero at every prime greater than `n+C`. These are the
original row hypotheses. There is no upper bound on the degree, no
primality condition on the degree, no restriction on its small prime
divisors, and no additional `100*ceil(C)` margin.

`half_dichotomy_of_reduced_threshold` gives the literal alternative
that the root-action image is either `A_n` or `S_n`. The more flexible
`half_group_large_of_high_margin_card` retains the appendix's
exceptional-set and initial-index budgets and requires only the
existing three-vertex `GoodWeights` condition at each retained prime.

The endpoint in
[`HalfHighClassification.lean`](../TaylorGalois/HalfHighClassification.lean),
`half_classification_of_reduced_threshold`, gives both equivalences at
the same cutoff:

\[
\operatorname{Gal}_F(g_n)=A_n
 \quad\Longleftrightarrow\quad \operatorname{disc}(g_n)\in F^2,
\qquad
\operatorname{Gal}_F(g_n)=S_n
 \quad\Longleftrightarrow\quad \operatorname{disc}(g_n)\notin F^2.
\]

The discriminant and root-action image are those of the actual polynomial
mapped to `F`. Irreducibility supplies separability, and the original
cutoff implies `n≥100`, so the alternating and symmetric groups are
distinct. The conclusion does not assume a discriminant formula for the
arbitrary rational weights.

## Direct examples at the maximal margin

`half_group_of_bounded_rational_weights` proves the group conclusion
whenever the reduced numerator and positive denominator of every weight
satisfy

\[
2|\operatorname{num}(u_i)|\le3n,
\qquad 2\operatorname{den}(u_i)\le3n\qquad(0\le i\le n).
\]

These inequalities imply that every weight is a unit at each prime
`p>3n/2`. Thus they use the endpoint `C=n/2` of the exact `2C` margin.
The row may depend on the degree. Over `ℚ`, the ramification condition
is automatic and the only degree bound is `n≥100|a|`.

[`HalfHighExamples.lean`](../TaylorGalois/HalfHighExamples.lean) applies
this to the explicit family

\[
\sum_{i=0}^{n}\frac{i+\lfloor n/2\rfloor}{1+2i}X^i.
\]

Every degree `n≥100` is irreducible with alternating containment, and
every odd degree in that range has the full symmetric group. The checked
specializations include the composite boundary degree `2^80` and all
odd degrees `2^80+2k+1`. They exercise the former unbounded gap directly.

The same module also proves `shiftedFactorialHalfRow_group` for

\[
\sum_{i=0}^{n}\frac{a}{(a+2i)((t+i)!)^r}X^i.
\]

For every odd integer `a`, every `t,r≥0`, and every number field `F`,
the degree bound is exactly `n≥max(100|a|,2t,R_F)`. The conclusion is
irreducibility, alternating containment, and symmetry in odd degree.
This application uses `C=t`; the factorial power is unrestricted and
the shift may grow with the degree up to `n/2`.

## High-window prime-product estimates

Put

\[
H_n=\{p\text{ prime}:3n<2p,\ p\le 2n\}.
\]

For `n ≥ 2^80`, the new factorial-kernel arguments prove

\[
\prod_{p\in H_n}p>2^{\lfloor527n/1000\rfloor}
\]

and, for `d=3` or `d=4` and either reduced class `r=1,d−1`,

\[
\prod_{\substack{p\in H_n\\p\equiv r\pmod d}}p
  >2^{\lfloor110n/1000\rfloor}.
\]

The exact statements are `Primes.HalfHigh.high_total_product` and
`Primes.HalfHigh.high_residue_product`. They assert actual products of
actual primes. No distribution hypothesis is left in their types.

For a prime `q ≥ 5`, `q ≤ sqrt(n)`, the independent upper estimate
`Primes.HalfHigh.prime_residue_product` proves, for every integer `a`,

\[
\prod_{\substack{p\in H_n\\p\equiv a\pmod{2q}}}p
  \le 2^{\lfloor4251n/10000\rfloor}.
\]

This upper estimate comes from an arithmetic progression of length
`floor(n/(4q))+2` and the fourth-power factorial valuation bound. The
explicit elementary inequality

\[
\bigl(16q(24q)^4\bigr)^5\le 2^{34q}\qquad(q\ge5)
\]

is proved by induction; the remaining square-root and rounding terms
fit the displayed exponent at `n ≥ 2^80`.

## Why these estimates suffice

For a possible imprimitive block factorization `m*r=n`, `2≤m≤r`, the
proof must find a Newton index `j` with neither `m|j` nor `r|j`.
The relation between index and prime is

\[
a+2j=p.
\]

The small block factor is handled in three exhaustive cases:

1. If `2|m`, use the reduced class modulo four opposite to `a mod 4`.
2. If `3|m`, use a nonzero class modulo three different from `a mod 3`.
3. Otherwise choose a prime divisor `q≥5` of `m`, and delete the single
   class `p≡a (mod 2q)` from the full high window.

Since `m≤sqrt(n)`, the progression estimate applies in the third case.
In each case the chosen prime forces `m∤j`.

The larger divisor requires only a finite exceptional set: if `r|j`
and `j≤n`, then `j=r*i` with `i≤m`. Thus all primes with such an index
belong to the image of `range(m+1)` under
`i ↦ (a+2*r*i).toNat`. Its cardinality is at most `sqrt(n)+1`.

`HalfHighTrim.lean` proves a general trimming lemma for an arbitrary
subset of the high window. One endpoint strip of length
`floor(n/100)+8` costs at most `2^(10*(floor(n/100)+8))`. Four additional
endpoint values and the small exceptional sets cost at most
`2^floor(n/1000)`. In the large-prime-divisor case the extra bad residue
class costs at most `2^floor(4251*n/10000)`. The strict product lower
bound still exceeds all these losses. All floor inequalities, including
the constant endpoint losses, are verified in Lean.

The retained prime satisfies both endpoint inequalities

\[
3n+2a+7\le2p,\qquad p+4\le2n+a,
\]

so its index lies in the required interior range. The existing
unrestricted short-cycle theorem supplies the other inertia test.
The resulting actual inertia permutations imply primitivity and
alternating containment through the existing group-theoretic proof.

Finally, `2C≤n` and `3n<2p` imply `p>n+C`. This is the precise place
where the original coefficient margin enters. The earlier certified
range covers every `n<2^80`, so the finite and infinite arguments meet
without a gap.

## Factorial kernels and finite certificates

The basic positive rational factorial ratio is

\[
\mathcal C(N)=
\frac{N!\,\lfloor N/30\rfloor!}
 {\lfloor N/2\rfloor!\,\lfloor N/3\rfloor!\,\lfloor N/5\rfloor!}.
\]

`HalfHighChebyshev.lean` proves uniform integer inequalities placing
this ratio between the exponential rates `1328/1000` and `1331/1000`,
up to a factor `(N+1)^10`. The proof uses the checked floor-Stirling
bounds from the adapted Nagura proof and rational bounds on logarithms.

For a prime with `p²>N`, the valuation of this ratio is the elementary
zero-or-one function

\[
t-\lfloor t/2\rfloor-\lfloor t/3\rfloor-\lfloor t/5\rfloor
 +\lfloor t/30\rfloor,\qquad t=\lfloor N/p\rfloor.
\]

Signed linear combinations of scaled copies of this function, together
with the existing character factorial ratios modulo three and four,
isolate the quotient `t=3`. At `N=6n`, this quotient corresponds to the
upper window `(3n/2,2n]`. A finite primorial envelope bounds all unwanted
contributions. The proof handles small primes and all floor errors
separately; it does not apply the large-prime valuation formula outside
its hypotheses.

The integer data are in `half_high_kernels.json`. Their common denominator
is 100,000. The two character kernels have cutoff 5,000 and the full-window
kernel has cutoff 15,000. The finite checks are divided among 50 source
modules. A general tail lemma proves every value beyond each cutoff using
the elementary zero-or-one bounds, so finite checking does not replace
an assertion over an unbounded domain.

Reproduce the certificate sources with

```sh
python3 scripts/generate_half_high_kernel_certificates.py --check
```

The generator uses exact Python integers and rational numbers. Its output
is not trusted as a proof: the finite assertions are checked again by
ordinary Lean kernel reduction, and the generic certificate theorem
proves their mathematical meaning. There is no `native_decide`, external
prime oracle, new axiom, or unproved prime-product premise in the final
group theorem.

The dependency audit and complete build evidence are recorded separately
in [VALIDATION.md](VALIDATION.md). The Nagura source provenance, license,
and reversible port are in [nagura/SOURCE.md](nagura/SOURCE.md).
