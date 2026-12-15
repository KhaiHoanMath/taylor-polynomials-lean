# Sharp numerical ranges for the two Mittag–Leffler families

The first bounded family now has its complete original numerical range,
for every multiplier bound. The second family has sharp rational
irreducibility for every step at least two outside the stated exceptional
set, and its complete improved Galois range for steps two and three.
An additional argument completes steps four, six and twelve at
`n≥max(50,2B,B_F)`, improving their manuscript starting degree.
For steps at least three, the new irreducibility proof actually removes
the exceptional set. In particular, the step-three Galois conclusion
holds in every degree at its improved cutoff.

The subsequent finite-ladder extension proves the original second-family
cutoff for **every step through degree 220,014,741**; see
[FACTORIAL_SHARP_FINITE](FACTORIAL_SHARP_FINITE.md). Outside the five listed
steps, the unbounded numerical range remains unfinished. Its remaining
analytic input is stated explicitly below.

## Polynomials and field bounds

Write

\[
P_{m,s,n,b}(X)=\sum_{j=0}^{n}\frac{b_jX^j}{(mj+s)!}\in\mathbb Q[X].
\]

This is the existing `Mittag.sectionPoly m s n b`. The condition
`Mittag.Bounded B b` says that all integer multipliers are nonzero,
their absolute values are at most `B`, and `|b_0|=1`. The first and
second families use `s=0` and `s=1`, respectively. All group statements
use the actual action on roots in the splitting field of
`P.map (algebraMap ℚ F)`.

For a number field `F`, retain the manuscript's exact bound

\[
B_F=\min\{[F:\mathbb Q]+1,2R_F\},
\]

where `R_F` is `PrimeSupply.ramificationBound F`. The definitions in
[FactorialSharpMain](../TaylorGalois/FactorialSharpMain.lean) are

\[
N_1=\max\{50,4m,2B,B_F\},\qquad
N_{2,\mathrm{small}}=\max\{50,4m+1,2B,B_F\}.
\]

The exceptional set uses the largest divisor coprime to the indicated
integer:

\[
\mathcal E_{m,B}=\{n\ge1:
(mn+1)_{(2)}\le B\ \text{or}\ (mn(mn+1))_{(6)}\le B\}.
\]

This is precisely `Mittag.exceptional m B n`, without replacing it by a
larger smooth-number exceptional set.

## Completed endpoints

All declarations below are in `TaylorGalois.Mittag`.

| Scope | Conclusion | Declaration |
| --- | --- | --- |
| First family, every `m>0`, `n≥50`, `2B≤n` | Rational irreducibility | `first_bounded_irreducible_sharp` |
| First family, every `m>0`, `n≥N₁` | Alternating containment over every stated number field | `first_bounded_alternating_sharp` |
| First family, every `m>0`, `n≥N₁` | Rational and relative irreducibility, and exact alternating/symmetric discriminant tests | `first_bounded_classification_sharp` |
| Second family, every `m≥2`, `n≥50`, `2B≤n`, `n∉𝓔ₘ,ᴮ` | Rational irreducibility | `second_bounded_irreducible_sharp` |
| Second family, every `m≥2`, `N₂≤n<220014742`, `n∉𝓔ₘ,ᴮ` | Rational and relative irreducibility, alternating containment and exact discriminant classification | `second_bounded_classification_finite` |
| Second family, every `m≥3`, `N₂≤n<220014742` | Same conclusions, with no exceptional-set hypothesis | `second_bounded_classification_finite_step_ge_three` |
| Second family, every `m≥3`, `n≥50`, `2B≤n` | Rational irreducibility in every degree, with no exceptional-set premise | `second_bounded_irreducible_step_ge_three_sharp` |
| Second family, `m=2,3`, `n≥N₂,small`, `n∉𝓔ₘ,ᴮ` | Alternating containment and exact discriminant classification over the number field | `second_bounded_alternating_small_step_sharp`, `second_bounded_classification_small_step_sharp` |
| Second family, `m=3`, `n≥N₂,small` | The same conclusions in every degree, with no exceptional-set premise | `second_step_three_alternating_sharp`, `second_step_three_classification_sharp` |
| Second family, `m∈{4,6,12}`, `n≥max(50,2B,B_F)` | Relative irreducibility and exact discriminant classification in every degree, with no exceptions | `second_bounded_alternating_residue_steps`, `second_bounded_classification_residue_steps` |
| Second family, even `m≥2`, unit multipliers, `n≥50` | Rational irreducibility in every degree | `second_unit_even_irreducible_sharp` |
| Second family, `m=2`, unit multipliers, `n≥max(50,B_F)` | Alternating containment and exact discriminant classification in every degree | `second_step_two_unit_alternating_sharp`, `second_step_two_unit_classification_sharp` |

The classification endpoints assert that the mapped polynomial is
irreducible and that

\[
\operatorname{Gal}_F(P)=A_n
\iff \operatorname{disc}(P)\text{ is a square in }F,
\qquad
\operatorname{Gal}_F(P)=S_n
\iff \operatorname{disc}(P)\text{ is not a square in }F.
\]

These are exact group tests; they do not assert a density of square
discriminants. The full other-frequency-zero conclusions for both
families were already established in the preceding continuation.

## Stronger end-multiplier statements

The arithmetic proof imposes no bound or nonvanishing condition on the
internal integer multipliers. Let `A=|b_n|>0`, and assume `|b_0|=1`.

The first-family theorem
`first_irreducible_of_twice_top_le_expanded_degree` proves irreducibility
under

\[
m>0,\qquad mn\ge50,\qquad 2A\le mn.
\]

For the shifted family,
`second_irreducible_of_four_top_le_expanded_degree` proves irreducibility
under

\[
m>0,\qquad mn+1\ge50,\qquad 4A\le mn+1,
\qquad n\notin\mathcal E_{m,A}.
\]

The theorem `second_irreducible_of_step_ge_three` removes the last
condition whenever `m≥3`. These stronger statements concern rational
irreducibility. The Galois proofs use the full bounded, nonzero row
condition to obtain exact coefficient valuations at their witness prime.

## Arithmetic proof

The starting point is the already proved local obstruction
`factor_tail_prime_power_dvd`. If `g` is a positive-degree factor, with
expanded degree `k=m*natDegree(g)`, then

\[
p>k+s,\qquad p^r\mid (mn+s)^{\underline{k}}
\quad\Longrightarrow\quad p^r\mid A.
\]

The new global argument proves that these simultaneous divisibilities
cannot hold in the stated numerical ranges. It keeps full prime powers,
which is stronger than merely exhibiting one large prime divisor.

For the first family, put `N=mn`. The theorem
`first_prime_power_obstruction` proves that, whenever

\[
N\ge50,\quad 1\le k\le N/2,\quad 1\le A\le N/2,
\]

some prime power above the threshold `p>k` divides the descending
factorial and does not divide `A`. For the shifted family, put
`N=mn+1`. The analogous theorem `second_prime_power_obstruction` works
with `k≥3`, `A≤N/4`, and the threshold `p>k+1`.

The proof has three parts.

1. **Large blocks.** Nagura's proved prime interval first forces
   `4k≤N` in any hypothetical counterexample. A Sylvester–Schur
   binomial envelope bounds the contributions of small primes. If
   `k≥300`, elementary prime counting gives `N²<k³`, while the mixed
   prime-power envelope gives `k≤3√N`. The resulting numerical
   contradiction excludes every such block.
2. **Bounded blocks.** For the remaining lengths, explicit integer
   inequalities force `N<3126`. The first family reduces to
   `4≤k<300`; the shifted family reduces to `5≤k<300`. Thus only a
   finite rectangle remains. Lengths one, two and three in the first
   family, and lengths three and four in the shifted family, are
   treated by separate elementary prime-part arguments.
3. **Finite certificates.** Each certificate lists pairwise coprime
   prime powers whose product is larger than `N/2` or `N/4`. Each
   prime power divides a specified term of the descending factorial,
   and its base prime is above the required threshold throughout an
   interval of block lengths. A proved Boolean checker verifies all
   witnesses by ordinary Lean kernel reduction.

The first certificate contains 3,076 endpoint rows, 4,214 block-length
intervals and 5,723 prime-power witnesses. The shifted certificate has
3,076 rows, 3,464 intervals and 3,925 prime-power witnesses. The two
Python generators reproduce the Lean files exactly and independently
check the integer witnesses. Python is not part of the proof's trusted
base: the Lean checker and kernel certify the generated data.

The shifted exceptional set appears only when an expanded factor has
degree one or two. In those cases the local obstruction forces,
respectively, `(mn+1)_(2)` or `(mn(mn+1))_(6)` to divide the leading
multiplier. For `m≥3` every positive-degree factor expands to degree at
least three, so neither exceptional case can occur. This is why the
stronger every-degree theorem has no exceptional-set premise.

## Galois groups and the remaining general-step prime estimate

The already proved Newton-edge and base-change arguments complete the
first-family Galois theorem at `N₁` once the new irreducibility theorem
is inserted. For the second family with `m=2,3`, Nagura gives

\[
n/2<p<3n/5,
\]

and these inequalities imply all the internal-edge requirements,
including `(2m−1)p<mn`. The field threshold remains exactly `B_F`.
Alternating containment in degree at least eight implies transitivity,
hence relative irreducibility; the existing discriminant-sign theorem
then supplies the exact classification endpoints.

### Three further fixed steps from residue primes

[FactorialResidueFinite](../TaylorGalois/FactorialResidueFinite.lean)
reuses the existing finite certificates to supply a prime `p≡1 (mod d)`
in `(3N/2,2N]`, for `d=3,4` and `3000≤N<2⁸⁰`. The initial certificates
contain primes congruent to one modulo twelve. The later twin-prime
certificates supply the desired classes because a twin pair beyond three
contains a member congruent to one modulo three and a member congruent
to one modulo four.

[FactorialResidueSupply](../TaylorGalois/FactorialResidueSupply.lean)
joins those finite certificates to the new proved high-window
prime-product estimates. Thus the same prime supply holds for every
`N≥3000`. Put `N=floor(n/3)+1`. At `n≥9000` it gives

\[
\frac n2<p\le2(\lfloor n/3\rfloor+1).
\]

[FactorialResidueSteps](../TaylorGalois/FactorialResidueSteps.lean)
uses the following contact indices directly:

| Step `m` | Prime class | Contact index `j₀` |
| --- | --- | --- |
| 4 | `p≡1 (mod 4)` | `(p−1)/4` |
| 6 | `p≡1 (mod 3)`, with `p` odd | `(p−1)/6` |
| 12 | `p≡1 (mod 4)` | `(p−1)/12` when `p≡1 (mod 12)`; `(5p−1)/12` when `p≡5 (mod 12)` |

In each case `p` divides `m*j₀+1`, `j₀<p`, and `j₀+p≤n`.
The last inequality for step twelve follows from
`j₀+p≤(17p−1)/12`; the others have more room. The constraints
`p>B`, `p>m`, `n<2p`, `p+3≤n`, and `mn+1<p²` also follow at the
displayed cutoff. The already proved `newton_edge` theorem therefore
supplies the internal edge, without requiring the general estimate
`(2m−1)p<mn`.

[FactorialResidueStepFinite](../TaylorGalois/FactorialResidueStepFinite.lean)
supplies the remaining degrees `50≤n<9000`. Its 33 triples give a prime,
an actual contact index, and the upper endpoint of a covered interval.
The proved checker verifies primality, divisibility and every numerical
inequality at the appropriate endpoint. There are 12 intervals for step
four, 11 for step six, and 10 for step twelve. All data are checked by
Lean's kernel; no prime table is assumed correct.

Joining these two ranges completes the Galois assertion for `m=4,6,12`
at 50, below the manuscript's constant 179386. It uses no unproved
arithmetic progression estimate and no hypothesis about infinitely many
twin primes; the twins appear only in the explicit finite range.

### Remaining general-step numerical input

The original all-step manuscript cutoff is

\[
N_2=\left\lceil\max\{179386,4m+1,2B,
2\exp((2m)^{1/3}),B_F\}\right\rceil.
\]

The rational irreducibility part is proved throughout this range,
and in fact without exceptions for `m≥3`. The numerical Galois conclusion
is now also proved whenever `n<220014742`, using a prime in the narrower
interval

\[
n/2<p\le(n/2)(1+1/(2m)).
\]

The manuscript obtains it from Proposition 5.4 of
[Dusart, *Explicit estimates of some functions over primes*](https://doi.org/10.1007/s11139-016-9839-4),
namely `x<p≤x(1+1/log³x)` for `x≥89693`. The finite ladder in
[DusartFinite](../TaylorGalois/DusartFinite.lean) proves this for every real
`89693≤x<110007371`. The wrapper applies it at the real `x=n/2`, including
odd degrees. The remaining analytic tail is `x≥110007371`; it is needed
for the unbounded numerical range outside `{2,3,4,6,12}`. Nagura's wider
interval is sufficient only for the stated small-step argument. The
existing eventual prime supply continues to give the unconditional
general-step frequency conclusions, without assigning them the displayed
numerical starting degree.

The exponential term in `N₂` ensures
`log³(n/2)≥2m`. The narrower window gives

\[
(2m-1)p\le mn-\frac{n}{4m}<mn,
\]

which is the general contact-index inequality. The other Newton-edge
conditions follow from `n≥50`, `n≥4m+1`, and `n≥2B`. These deductions are
proved in `second_finite_prime_window`. The finite classification retains
the original numerical cutoff, and visibly limits its upper degree range.

The prime-window implication with sharp irreducibility is
`second_bounded_alternating_of_prime_sharp`; for `m≥3`,
`second_alternating_of_prime_step_ge_three_sharp` also removes the
exceptional-set premise. Their prime hypotheses are retained visibly.

## Sources and verification

The local shifted Schur criteria are motivated by
[Filaseta](https://people.math.sc.edu/filaseta/papers/schurpaper.pdf) and
[Allen–Filaseta](https://people.math.sc.edu/filaseta/papers/schurpap0902.pdf).
The proof here supplies the relevant arithmetic within Lean using
prime-power bounds and finite certificates. The complete Nagura proof
is an attributed adaptation; its pinned upstream revision, license,
exact adaptation patch and source hashes are in
[nagura/SOURCE.md](nagura/SOURCE.md). No unrelated unproved statement
from its upstream context is imported.

The principal check targets are:

```sh
lake build TaylorGalois.FactorialFirstSharp
lake build TaylorGalois.FactorialSecondSharp
lake build TaylorGalois.FactorialSecondStrong
lake build TaylorGalois.FactorialSharpMain
lake build TaylorGalois.FactorialResidueSteps
python3 verification/generate_factorial_prime_parts.py
python3 verification/generate_factorial_shifted_prime_parts.py
python3 verification/check_nagura.py
```

All generated certificates use `decide +kernel`. The new proof sources
introduce no `sorry`, new axiom or `native_decide` call. The final
whole-library build and transitive-axiom evidence are recorded separately
in [VALIDATION.md](VALIDATION.md).
