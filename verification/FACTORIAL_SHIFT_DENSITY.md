# Symmetric density for every positive factorial shift

## Statement and verification status

For a fixed natural number `s > 0`, write

\[
E_{s,n}(X)=\sum_{j=0}^{n}\frac{X^j}{(s+j)!}.
\]

The checked rational Galois-frequency endpoint is

\[
\lim_{N\to\infty}
\bigl(\operatorname{freq} S_s(N),
      \operatorname{freq} A_s(N),
      \operatorname{freq} O_s(N)\bigr)=(1,0,0).
\]

The labels mean the full symmetric group, the exact alternating group,
and neither group, for the actual polynomial `Mittag.shiftedExpSection s n`.
The action is the project's canonical Galois action on its roots in a
splitting field. Frequencies count degrees from `3` through `N` and divide
by `N`, giving the same limit as the usual natural-density convention.

The entire chain, including the final `Mittag.shifted_symmetric_frequencies`
in [FactorialShiftGaloisComplete](../TaylorGalois/FactorialShiftGaloisComplete.lean),
has passed individual Lean checks. Its sole mathematical parameter
hypothesis is `0 < s`. The whole-library build and audit are separate gates:
[VALIDATION](VALIDATION.md) records their status, source revision, and logs.

This is the conclusion of Shachar Weinbaum's
[Theorem 1.1, *Galois Groups of Shifted Exponential Polynomials*, arXiv:2610.26873v2](https://arxiv.org/html/2610.26873v2).
The paper's final argument uses a zero-density estimate for Dirichlet
`L`-functions. The implementation below instead uses elementary
quadratic-character correlations and products of an arbitrary fixed
number of test primes. The local discriminant and square-class counting
steps connect the approaches. This note describes the implemented proof;
it does not claim a formalization of the paper's zero-density theorem.

## 1. The exceptional degree class

Density-one irreducibility is already proved for every fixed shift.
Actual inertia cycles give alternating containment in every sufficiently
large irreducible degree when `s > 0`. Odd shifts already have full
symmetric frequency one. For even positive shifts, degrees `1,2,3 mod 4`
are settled by the local discriminant and real-root arguments.
The set left to control is

\[
\mathcal B_s=\{n:n\equiv0\pmod4,
          \operatorname{disc}(E_{s,n})\text{ is a square in }\mathbb Q\}.
\]

No irreducibility or separability condition is imposed on this set.
The local calculation and density argument apply to the actual
polynomial discriminants without either additional hypothesis. See
[FACTORIAL_SHIFT_GALOIS](FACTORIAL_SHIFT_GALOIS.md) for the underlying
polynomial and Galois constructions.

## 2. A fixed gap and a common prime interval

For finite `S ⊆ {0,…,X}`, put `pairs_h(S)=#{n∈S : n+h∈S}`.
[FactorialShiftClosePairs](../TaylorGalois/FactorialShiftClosePairs.lean)
proves

\[
|S|\le\lfloor X/H\rfloor+1+
       \sum_{1\le h<H}\operatorname{pairs}_h(S),\qquad H>0.
\]

Choose one minimum from each occupied quotient block for division by `H`.
Every other element has a smaller member of its block, giving a pair
with distance between `1` and `H-1`.

If `X ≤ d|S_X|` holds frequently for fixed `d > 0`, this inequality and
finite pigeonholing produce one fixed gap

\[
1\le h<4d,\qquad
\operatorname{pairs}_h(S_X)>\left\lfloor\frac{X}{16d^2}\right\rfloor
\]

frequently. When all members of `S_X` are divisible by four, so is the gap.
In the application, `S_X=\mathcal B_s\cap[3,X]`.

Set `D=16d²` and `L=⌊X/(8D)⌋`.
[FactorialShiftPairIntervals](../TaylorGalois/FactorialShiftPairIntervals.lean)
extracts one fixed `j`, with `2 ≤ j < 16D`, and a block of pair starting
points `T_X ⊆ [jL,(j+1)L)` with more than `⌊X/(32D²)⌋` members frequently.
In particular, `X ≤ 32D²|T_X|`. For sufficiently large `X`, `2(s+h) ≤ L`.
Every prime in

\[
\frac{(2j+3)L}{4}<p\le jL
\]

then satisfies, simultaneously for all `n ∈ T_X`,

\[
s<p,\qquad p\le n+s,\qquad n+h+s<2p.\tag{1}
\]

The interval has positive proportional width because `j ≥ 2`.
[FactorialShiftPairPrimes](../TaylorGalois/FactorialShiftPairPrimes.lean)
applies the proved prime number theorem at the fixed modulus `1`.
For its finite prime set `P_X`, there is a fixed natural `K > 0` such that
eventually

\[
X\le K\ell_X|P_X|,\qquad
\ell_X=\lfloor\log_2X\rfloor+1,\qquad
p\le jX\quad(p\in P_X).\tag{2}
\]

The constants depend on the fixed block parameters. No explicit numerical
onset is asserted for this asymptotic prime supply.

## 3. The actual discriminants force character tests

Put

\[
P_{s,h}(n)=\prod_{i=1}^{h}(n+s+i),\qquad
D(n)=\operatorname{sf}(P_{s,h}(n)).
\]

Here `D(n)` is the positive squarefree representative selected by
`SquareClassFibers.productClass s h n`; its specification supplies a
natural `b` with `b²D(n)=P_{s,h}(n)`.

For `n,n+h ∈ \mathcal B_s`, the local discriminant formulas at a prime
satisfying (1) make both `s(n+s-p)!` and `s(n+h+s-p)!` squares modulo `p`.
The factors being divided are nonzero. Their quotient is the nonzero
square class of `P_{s,h}(n)`. The theorem for the original rational
sections is `shifted_section_square_discriminant_pair_legendre` in
[FactorialShiftDiscriminantScaling](../TaylorGalois/FactorialShiftDiscriminantScaling.lean):

\[
\left(\frac{P_{s,h}(n)}p\right)=1.
\]

[FactorialShiftSquareClassCharacters](../TaylorGalois/FactorialShiftSquareClassCharacters.lean)
proves that removing the square factor preserves this value. It uses the
integer-valued character from
[CountFieldCorr](../TaylorGalois/CountFieldCorr.lean),

\[
\chi_D(m)=
\begin{cases}
\left(\frac Dm\right),&m\text{ odd},\\
0,&m\text{ even}.
\end{cases}
\]

Thus the actual discriminants imply

\[
\chi_{D(n)}(p)=1\qquad(n\in T_X,\ p\in P_X).\tag{3}
\]

The finite integer family `productClassFamily s h T_X` has exactly the
cardinality of the natural class-image. Its members are squarefree and
have absolute value at most

\[
(X+s+h)^h\le2^hX^h\qquad(X\ge s+h).\tag{4}
\]

The proof uses these integer characters directly. Primitive Dirichlet
character packaging and conductor calculations are unnecessary for the
estimate used below.

## 4. Positive density forces many square classes

Set \(F_h=2^{(4h)2^{4h}}h!\). The exact fiber estimate proves, for finite
`T ⊆ {0,…,X}` and `h > 0`,

\[
|T|^{4h}\le M^{4h}F_h(X+s+h)^{3h},
\qquad M=\#\{D(n):n\in T\}.\tag{5}
\]

The finite proof and constants are detailed in
[FACTORIAL_SQUARE_CLASS_FIBERS](FACTORIAL_SQUARE_CLASS_FIBERS.md).
For linear-sized `T`, (5) implies growth of order at least `X^(1/4)`.
The density proof uses the following exact integer formulation: for any
fixed `d,C,k` and `h > 0`, eventually

\[
T\subseteq[0,X],\quad X\le d|T|
\quad\Longrightarrow\quad
C\ell_X^k<\#\{D(n):n\in T\}.\tag{6}
\]

This is `SquareClassFibers.eventually_many_productClasses` in
[FactorialShiftSquareClassGrowth](../TaylorGalois/FactorialShiftSquareClassGrowth.lean).
Substituting the contrary logarithmic bound in (5), bounding `X+s+h` by
`2X`, and cancelling `X^(3h)` bounds `X^h` by a fixed logarithmic power.
Since `h > 0`, this contradicts the proved fact that every fixed
logarithmic power is `o(X)`.

## 5. Elementary character amplification

For distinct squarefree integers `d,e`, the existing periodic character
proof gives

\[
\left|\sum_{m<N}\chi_d(m)\chi_e(m)\right|\le4|d||e|.
\]

The product character has period `4|de|`; a residue with character value
`-1` pairs its complete sum with its negative. The incomplete remainder
is bounded by one period. Also `|χ_d(m)| ≤ 1`.

The already proved `Sieve.chi_second_moment` uses the convenient larger
constant `16`: for a finite family `\mathcal D` of squarefree integers of
absolute value at most `R`, writing `M=|\mathcal D|`,

\[
\sum_{m<N}\left(\sum_{d\in\mathcal D}\chi_d(m)\right)^2
\le M\bigl(N+16MR^2\bigr).\tag{7}
\]

Let `P` be a finite prime set, with `p ≤ BX` for every member, and suppose
all characters in the family equal `1` at every member of `P`. For fixed
`k > 0`, let `\mathcal A_k(P)` be the products of the `k`-element subsets
of `P`. Unique factorization gives

\[
|\mathcal A_k(P)|=\binom{|P|}{k}.
\]

Multiplicativity gives `χ_d(a)=1` for every `a ∈ \mathcal A_k(P)`.
These products are at most `(BX)^k`, hence strictly below
`N=((B+1)X)^k` when `X,k>0`. If `2k ≤ |P|`, then

\[
|P|^k\le C_k|\mathcal A_k(P)|,\qquad C_k=2^k k!.\tag{8}
\]

[FactorialShiftPrimeProducts](../TaylorGalois/FactorialShiftPrimeProducts.lean)
proves all these statements. The contribution from `\mathcal A_k(P)`
to the left side of (7) is `|\mathcal A_k(P)| M²`. Combining (7) and
(8), under the explicit dominance condition

\[
32C_kR^2\le|P|^k,\tag{9}
\]

gives `|P|^k M ≤ 2C_kN`. Together with `X ≤ Kℓ_X|P|`, this yields

\[
M\le2C_k\bigl((B+1)K\ell_X\bigr)^k.\tag{10}
\]

The finite statement is `Sieve.prime_class_bound_power` in
[FactorialShiftPrimeAmplify](../TaylorGalois/FactorialShiftPrimeAmplify.lean).
It follows from the general finite-set moment and cancellation lemmas in
[FactorialShiftAmplify](../TaylorGalois/FactorialShiftAmplify.lean).

For the parameters in (4), take `R=2^hX^h` and `k=2h+1`.
The prime lower bound (2) forces `2k ≤ |P_X|` eventually. It also forces
(9) eventually: the extra power of `X` absorbs the fixed logarithmic
factor `32 C_k 2^(2h) K^k ℓ_X^k`. The formal statements are in
[FactorialShiftPolylogDominance](../TaylorGalois/FactorialShiftPolylogDominance.lean)
and [FactorialShiftCharacterPolylog](../TaylorGalois/FactorialShiftCharacterPolylog.lean).
The latter proves the uniform estimate

\[
M\le C(B,K,h)\ell_X^{2h+1},\qquad
C(B,K,h)=2\bigl(2^{2h+1}(2h+1)!\bigr)
             \bigl((B+1)K\bigr)^{2h+1}.
\]

The family may include `D=1`. Off-diagonal correlation applies to every
pair of distinct squarefree parameters. Therefore the argument does not
need to remove the principal square class or exclude every individual
perfect-power value of a consecutive product.

## 6. The contradiction and frequency assembly

The upper bound (10) contradicts (6) for the linear-sized block `T_X`.
[FactorialShiftSquarePairSparsity](../TaylorGalois/FactorialShiftSquarePairSparsity.lean)
packages the comparison as an implication about actual finite sets:
for fixed `s,h,d,B,K`, with `s > 0` even and `h > 0`, eventually `d|T|<X`
whenever `T ⊆ [0,X]` consists of the specified square-discriminant pairs
and admits a prime set satisfying the displayed count, upper bound,
and common-window conditions. The uniform character-family estimate
is proved within this argument.

The fixed-gap and block extraction consequently show that, for every
fixed integer `d > 0`, eventually

\[
d\,\#(\mathcal B_s\cap[3,X])<X.
\]

The checked `shifted_square_discriminant_zero_four_frequency_zero` in
[FactorialShiftSquareDiscriminantDensity](../TaylorGalois/FactorialShiftSquareDiscriminantDensity.lean)
converts this to `freq(\mathcal B_s) → 0`.

For every sufficiently large degree, a nonsymmetric section is either
reducible or belongs to `\mathcal B_s`. An irreducible section has
alternating containment; in degree zero modulo four a nonsquare
discriminant then gives the full symmetric group, and the other three
classes were settled earlier. Both exceptional sets have density zero.
Their complement has symmetric frequency one. Exact alternating and
other-group frequencies are zero. The odd-shift theorem supplies the
other parity of `s`.

[FactorialShiftDensityTools](../TaylorGalois/FactorialShiftDensityTools.lean)
proves the reciprocal-count, subset, union, and complement frequency
lemmas used here. The final checked endpoints in `TaylorGalois.Mittag` are:

| Declaration | Conclusion for fixed `s > 0` |
| --- | --- |
| `shifted_nonsymmetric_frequency_zero` | Nonsymmetric sections have frequency zero |
| `shifted_symmetric_frequency_one` | The full symmetric group has frequency one |
| `shifted_alternating_frequency_zero` | The exact alternating group has frequency zero |
| `shifted_symmetric_frequencies` | The actual Galois-frequency triple tends to `(1,0,0)` |

## Scope and reproduction

This is a density theorem over `ℚ` for each fixed positive shift. It does
not assert eventual irreducibility in every degree, an explicit numerical
onset for the asymptotic prime supply, or the same statement over every
number field. The zero shift belongs to the separate classical
exponential development. Other manuscript boundaries are tracked in
[MANUSCRIPT_SCOPE](MANUSCRIPT_SCOPE.md).

The principal target commands are:

```sh
lake build TaylorGalois.FactorialShiftSquarePairSparsity
lake build TaylorGalois.FactorialShiftSquareDiscriminantDensity
lake build TaylorGalois.FactorialShiftGaloisComplete
lake env lean verification/Statements.lean
lake env lean verification/Audit.lean
python3 verification/check_shift_hensel.py
```

The mathematical proof uses ordinary Lean proofs. Individual target
checks, source provenance, the complete library build, and the
transitive axiom audit are separate gates recorded in
[VALIDATION](VALIDATION.md).
