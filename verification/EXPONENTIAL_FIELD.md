# Exponential sections over number fields — 14 December 2026

The new exponential development uses the actual polynomial

\[
E_n(X)=\sum_{j=0}^{n}\frac{X^j}{j!}.
\]

`Exponential.sectionQ n` is this polynomial over the rationals, and
`Exponential.sectionPoly F n` is its coefficient image over the number field
`F`. The section is identified with the existing reciprocal-factorial-power
family at exponent one. The Galois labels use `Means.symmetric` and
`Means.alternating`, so their conclusions concern the actual splitting-field
permutation image on all roots. They are not numerical discriminant proxies.

## Number-field classification and frequencies

Put

\[
R_F=\texttt{PrimeSupply.ramificationBound F},\qquad
N_F=\max(50,2R_F).
\]

The existence and specification of `R_F` are already proved in the project.
The definition `Exponential.fieldBound F` is `N_F`.
For every `n ≥ N_F`, `manuscript_exponential_field` proves irreducibility
over `F` and the exact labels

\[
\operatorname{Gal}(E_n/F)=A_n
\quad\Longleftrightarrow\quad
n\equiv0\pmod4\ \text{or}\
\bigl(n\equiv2\pmod4\ \text{and}\ -1\in F^{\times2}\bigr),
\]

with the symmetric label holding exactly when this condition fails.
The root-action statements include separability. In particular, every
sufficiently large odd degree has the symmetric group.

`Exponential.manuscript_exponential` and `Exponential.frequencies` then give
the complete frequency triple over every number field:

\[
(s_F,a_F,o_F)=
\begin{cases}
(\tfrac12,\tfrac12,0),& -1\text{ is a square in }F,\\
(\tfrac34,\tfrac14,0),& -1\text{ is not a square in }F.
\end{cases}
\]

There is no supplied irreducibility, square-class, Galois-containment or
convergence hypothesis in these endpoints. The rational specialization
`frequencies_rational` gives `(3/4,1/4,0)` for `sectionQ` itself.
Frequencies have the manuscript's degree convention: the numerator starts
at degree three and the denominator is the full cutoff.

## Proof

The exact discriminant formula in `ExponentialDiscriminant` is

\[
\operatorname{disc}(E_n)=
(-1)^{n(n-1)/2}(n!)^n
\left((n!)^{-(n-1)}\right)^2,
\qquad n\ge1.
\]

The final factor is a nonzero rational square. Thus only the signed
factorial expression

\[
d_n=(-1)^{n(n-1)/2}(n!)^n
\]

matters for its square class. `squareClass n` names this expression.
The arithmetic proof in `ExponentialSquareClass` works over `F`:

1. In odd degree, Bertrand's theorem supplies a prime `p` with
   `n/2 < p ≤ n`. Its valuation in `n!` is exactly one, so
   `v_p(d_n)=n` is odd. Since `n≥2R_F`, this prime is unramified in `F`.
   The proved valuation-extension construction gives a discrete integer
   valuation of `F` agreeing with `v_p` on nonzero rationals. A square has
   even valuation, which rules out a square root of `d_n` in `F`.
2. In even degree the factorial power is a nonzero square. The sign
   exponent is even for `n≡0 mod4` and odd for `n≡2 mod4`. This gives the
   stated dependence on the square class of minus one.

The factorial-family alternating-containment theorem supplies `A_n` at
`n≥max(50,2R_F)`. Its rational irreducibility input is discharged by the
ported proof of Schur's theorem. The discriminant sign criterion now
distinguishes the two possible groups. The prime-order witness used by
the project's two-means theorem is derived from this actual alternating
containment; it is not an additional assumption.

Finally `ExponentialResidues` counts the periodic degree sets `{0,2}` or
`{0}` modulo four. `ExponentialFrequency` transfers their densities through
the finite initial exceptional range and applies the already proved
two-means identity.

## Modules and public declarations

| Module | Main declarations |
| --- | --- |
| `ExponentialSquareClass` | `squareClass_odd_nonsquare`, `squareClass_mod_four_zero`, `squareClass_mod_four_two`, `squareClass_isSquare_iff` |
| `ExponentialField` | `fieldBound`, `alternating_containment`, `discriminant_square_iff`, `labels_iff`, `manuscript_exponential_field` |
| `ExponentialResidues` | `alternatingResidues`, `alternatingDensity`, `alternatingDegrees_density` |
| `ExponentialFrequency` | `frequencies`, `frequencies_of_square_neg_one`, `frequencies_of_nonsquare_neg_one`, `frequencies_rational`, `manuscript_exponential` |

The Schur proof provenance and adaptation are recorded separately in
[the source record](schur_exponential/SOURCE.md). These number-field and
frequency modules are new deductions using that proof and existing project
theorems. The cutoff above is a sufficient bound, not a claim that it is
the smallest possible one.

This completes the manuscript's displayed unshifted exponential
number-field frequency formula. [Weinbaum's theorem](https://arxiv.org/abs/2610.26873v2)
concerns the factorial-shifted sections
`sum_{j=0}^n X^j/(r+j)!` for a fixed positive integer `r`, and their
density-one symmetric-group conclusion. That separate family is not
asserted by these files.
