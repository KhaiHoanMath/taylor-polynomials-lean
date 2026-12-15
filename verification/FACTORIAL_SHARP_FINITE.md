# The exact second-family cutoff on a certified finite range

[FactorialSharpFinite.lean](../TaylorGalois/FactorialSharpFinite.lean)
connects an unconditional finite prime-interval theorem to the actual
second Mittag–Leffler polynomials. This closes the original numerical
Galois assertion in every degree below 220,014,742 that satisfies its
stated lower cutoff, for every step `m≥3` and for `m=2` outside the
manuscript's exceptional set. The formal proof of the infinite numerical
range remains unfinished outside the previously
completed steps `2,3,4,6,12`.

## Exact statement

Let

\[
P_{m,n,b}(X)=\sum_{j=0}^{n}\frac{b_jX^j}{(mj+1)!},
\]

where all integer multipliers are nonzero, `|b_j|≤B`, and `|b_0|=1`.
For a number field `F`, put

\[
B_F=\min\{[F:\mathbb Q]+1,2R_F\},
\]

\[
N_2(F,m,B)=\left\lceil\max\{179386,4m+1,2B,
2\exp((2m)^{1/3}),B_F\}\right\rceil.
\]

The definition `Mittag.secondSharpCutoff` is this exact expression, using
the real cube root and the natural ceiling. To make the remaining step-two
qualification explicit, write `odd(t)` for the largest odd divisor of a
positive integer `t`, and `part₆(t)` for its largest divisor coprime to six.
The manuscript's exceptional set is exactly

\[
E_{m,B}=\{n\ge1:\ \operatorname{odd}(mn+1)\le B
\ \text{or}\ \operatorname{part}_6(mn(mn+1))\le B\}.
\]

This is [`Mittag.exceptional`](../TaylorGalois/FactorialMittagExceptional.lean).
If

\[
m\ge2,\qquad N_2(F,m,B)\le n<220014742,
\]

and `n` is outside the manuscript's exceptional set, then the theorem
`Mittag.second_bounded_classification_finite` proves rational and relative
irreducibility and the equivalences

\[
\operatorname{Gal}_F(P_{m,n,b})=S_n
\iff\operatorname{disc}(P_{m,n,b})\notin F^2,
\]

\[
\operatorname{Gal}_F(P_{m,n,b})=A_n
\iff\operatorname{disc}(P_{m,n,b})\in F^2.
\]

The group and discriminant are those of the actual polynomial mapped to
`F`. For `m≥3`,
`Mittag.second_bounded_classification_finite_step_ge_three` proves the same
conclusion with **no exceptional-set hypothesis**. The rational
irreducibility input is the already proved sharp prime-power obstruction.

## How the numerical prime input is discharged

The attributed finite Dusart ladder proves, for every real number
`89693≤x<110007371`, that a prime satisfies

\[
x<p\le x\left(1+\frac1{(\log x)^3}\right).
\]

The source, exact import boundary and finite certificates are documented
in [dusart_finite/SOURCE.md](dusart_finite/SOURCE.md). This endpoint is
unconditional. The upstream conditional analytic tail is not imported.

Apply the finite theorem at the real number `x=n/2`. This handles both
even and odd degrees. The lower bound on `n` gives `x≥89693`; the strict
upper bound gives `x<110007371`. The exponential term in `N₂` gives

\[
2m\le(\log(n/2))^3.
\]

Consequently,

\[
\frac n2<p\le\frac n2\left(1+\frac1{2m}\right)
=\frac{(2m+1)n}{4m}.
\]

The remaining arithmetic is proved in `second_finite_prime_window`:

\[
p>B,\quad p>m,\quad n<2p,\quad p+3\le n,
\quad mn+1<p^2,\quad(2m-1)p<mn.
\]

These are exactly the hypotheses of the existing internal Newton edge
and number-field Galois bridge. In particular, the last strict inequality
follows from

\[
(2m-1)\frac{(2m+1)n}{4m}
=mn-\frac n{4m}<mn.
\]

No prime-supply or analytic-estimate hypothesis is retained in the final
classification theorem.

## A concrete simultaneous application

`secondSharpCutoff_le_one_million` proves

\[
m\le1000,\quad B\le500000,\quad B_F\le1000000
\quad\Longrightarrow\quad N_2(F,m,B)\le1000000.
\]

It bounds `(2m)^(1/3)` by 13, and uses a rational upper bound on `exp(1)`
to prove `exp(13)≤500000`. Thus
`second_bounded_classification_one_million` gives the complete Galois
classification at degree one million, simultaneously for every
`3≤m≤1000` and every permitted coefficient row and number field.
This application does not enumerate the polynomials or assume a computed
Galois group.

## Why the existing residue windows do not close the tail

For a prime `p>m`, let `k` be the inverse of `p` modulo `m`, chosen with
`1≤k<m`. The possible internal contact is uniquely

\[
j=(kp-1)/m,\qquad 0\le j<p.
\]

The existing class-one windows modulo three and four control `p`, but for
a general step they do not ensure `j+p≤n`. For example, the separately
kernel-checked values

\[
m=5,\qquad n=179386,\qquad p=100069
\]

satisfy primality, `p≡1 (mod 3)`, `p≡1 (mod 4)`, and both available window
bounds

\[
n<2p,\qquad 5p<3n,\qquad
p\le2(\lfloor n/3\rfloor+1).
\]

Nevertheless `k=4`, so `j=80055` and `j+p=180124>n`. More strongly, Lean
checked that **no** natural `j` satisfies simultaneously `j<p`, `j+p≤n`,
and `p | 5j+1`. Indeed, writing `5j+1=100069k` would give `0≤k≤3` and
`k≡4 (mod 5)`. This obstructs deriving the required contact from those
coarse prime-window properties alone. It does not assert that every prime
in those windows is unsuitable, or that the desired Galois theorem fails.

## Remaining boundary and verification

The original unbounded numerical group assertion still needs the analytic
prime-interval theorem beyond the finite endpoint. Existing eventual
all-step Galois-frequency results remain valid, and the earlier complete
small-step theorems remain unbounded. Their scopes are separate from this
finite-range extension.

The final integration and transitive-axiom evidence belong to
[VALIDATION.md](VALIDATION.md). A direct target is:

```sh
lake build TaylorGalois.FactorialSharpFinite
lake env lean verification/Statements.lean
lake env lean verification/Audit.lean
```
