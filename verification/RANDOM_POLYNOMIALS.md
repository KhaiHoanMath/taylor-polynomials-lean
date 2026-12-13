# Checked random-polynomial inputs and the remaining probability gap

This note describes the unconditional results added in the `Random*` modules and
`AlphabetProbabilityEndpoint.lean`. **They do not discharge
`Alphabet.FourPrimeEstimate`.** The hypotheses displayed below are mathematical
hypotheses of proved theorems; no random-polynomial conclusion is supplied as an
axiom or silently assumed.

The mathematical reference is L. Bary-Soroker, D. Koukoulopoulos and G. Kozma,
[*Irreducibility of random polynomials: general measures*](https://arxiv.org/abs/2007.14567),
*Inventiones Mathematicae* **233** (2023), 1041–1120. The new proofs independently
formalize finite Fourier and polynomial Farey arguments from Sections 4–6. The
four-prime result specializes the finite averaging step in Lemma 6.3 to
`s = 1`, `γ = 1/2`, and the product of primes `210`.

## 1. Uniform geometric mixing for one polynomial modulus

Let `A ≥ 2` be the alphabet size, and let `p : Fin A → ℝ` satisfy

\[
p(a)>0\quad\text{for every }a,\qquad \sum_a p(a)=1.
\]

The index `a : Fin A` represents the integer coefficient `a.val + 1`. For a
coefficient vector `a : Fin n → Fin A`, the definition `monicPolynomial` is

\[
F_a(X)=X^n+\sum_{i=0}^{n-1}(a_i+1)X^i.
\]

Its monicity and degree `n` are proved; the degree statement requires a
nontrivial coefficient semiring. Probabilities are explicit finite sums with
product weights `∏ i, p(a_i)`.

Fix a positive integer `P`, which need not be prime. The theorem
[`positive_law_remainder_mixing`](../TaylorGalois/RandomPolynomialMixing.lean)
proves the existence of a real number `β` with `0 ≤ β < 1` such that, for **every**
monic `f : (ZMod P)[X]` with unit constant coefficient, every length `n`, and every
polynomial `C`,

\[
\left|\Pr\bigl(f\mid F_a-C\bigr)-P^{-d}\right|
   \le \beta^{\lfloor n/d\rfloor},\qquad d=\deg f.
\]

The displayed formula concerns `d > 0`. The Lean statement also covers `d = 0`
with Lean's natural-number division convention. The constant `β` is uniform in
`f`, `n`, and `C`; it may depend on the fixed `P` and the coefficient law. No
uniformity in `P` or explicit numerical value of `β` is asserted.

The proof has three checked ingredients:

1. Exact finite-character Fourier inversion for sums of independent variables,
   followed by a discrepancy bound using nontrivial characters.
2. A strict scalar Fourier gap. Positivity of the masses of the adjacent
   letters `1` and `2` makes every nontrivial character average have norm less
   than one. There are only finitely many characters for fixed `P`.
3. A block contraction argument. In a quotient by a monic degree-`d` polynomial
   with unit constant coefficient, every block of `d` consecutive powers
   contains a direction detected by each nontrivial character. Thus every full
   block contributes a contraction factor.

The more general `powerBasis_sum_discrepancy_le` permits coefficient laws that
vary with the index, provided they have a common scalar Fourier bound.

## 2. Exact joint divisor identities

The modules `RandomJointDivisors` and `RandomJointPhases` treat a finite family
of positive integer moduli `qᵢ` and monic polynomials `fᵢ : (ZMod qᵢ)[X]` of
degrees `dᵢ`. The same coefficient vector is used in every reduction. There is
no assumption that the reductions are independent, that the `qᵢ` are distinct
or prime, that the degrees agree, or that the constant coefficients are units.

Write `Rᵢ = (ZMod qᵢ)[X]/(fᵢ)`, let `ξᵢ` be the class of `X`, and put
`N = ∏ i, qᵢ^dᵢ`. The quotient-cardinality formula and a bijection between
characters of the product ring and tuples of coordinate characters are proved.
For a character `ψᵢ` and `x ∈ Rᵢ`, `scalarPhase ψᵢ x` is the unique residue
`r ∈ ZMod qᵢ` for which

\[
\psi_i(mx)=e^{2\pi i m\widetilde r/q_i}\quad(m\in\mathbb N),
\]

where `r̃` is its standard representative. This is constructed from mathlib's
finite `ZMod` character equivalence; `scalarPhase_apply` proves the displayed
formula. Set

\[
\Theta_{\boldsymbol\psi,j}
 =\sum_i\frac{\widetilde{\operatorname{scalarPhase}(\psi_i,\xi_i^j)}}{q_i}.
\]

For target polynomials `Cᵢ`, with classes `C̄ᵢ ∈ Rᵢ`, the theorem
[`jointRemainderProbability_intervalFourier`](../TaylorGalois/RandomJointPhases.lean)
proves the exact identity in the complex numbers

\[
\Pr\bigl(\forall i,\ f_i\mid F_n-C_i\bigr)
 =\frac1N\sum_{\boldsymbol\psi}
   \left(\prod_i\psi_i(\xi_i^n-\overline C_i)\right)
   \prod_{j=0}^{n-1}\Phi_p(\Theta_{\boldsymbol\psi,j}).
\]

Here `Φₚ(x) = ∑ a, p(a) exp(2πi(a+1)x)` is the existing `intervalFourier`.
The identity is algebraic and holds even without positivity or normalization
of the real coefficient weights. When `∑ a, p(a) = 1`,
`jointRemainderProbability_interval_discrepancy` proves

\[
\left|\Pr\bigl(\forall i,\ f_i\mid F_n-C_i\bigr)-\frac1N\right|
 \le\frac1N\sum_{\boldsymbol\psi\ne\boldsymbol0}
       \prod_{j=0}^{n-1}|\Phi_p(\Theta_{\boldsymbol\psi,j})|.
\]

Only the tuple consisting entirely of trivial characters is omitted. Individual
coordinates may still be trivial. This is an actual joint divisibility bound,
proved from the explicit event; it is not a hypothesis asserting the desired
bound. Its phases have not yet been identified with reciprocal-series
coefficients of reduced fractions.

## 3. Polynomial Farey separation and finite large-sieve bounds

For a finite field `K` and natural number `d`, `FareyPair K d` consists of pairs
`(G,H)` such that

- `H` is monic of degree `d`;
- the polynomial degree of `G` is strictly less than `d`;
- `G` and `H` are coprime.

The numerator condition uses polynomial `degree`, so the zero polynomial is
handled correctly. Define the reciprocal power series

\[
R_{G,H}(T)=\frac{T^dG(T^{-1})}{T^dH(T^{-1})}.
\]

Its denominator has constant coefficient one. The theorem
[`fareyFingerprint_injective`](../TaylorGalois/RandomFareySeparation.lean)
proves that the first `2d` positive-degree coefficients of this series uniquely
determine the pair. Its proof cross-multiplies truncated power series, applies a
degree bound, and uses coprimality and monicity. It does not assume an analytic
large-sieve theorem.

Consequently, for `m ≤ 2d` and nonnegative weights `w_j : K → ℝ`,

\[
\sum_{(G,H)}\prod_{j=0}^{m-1}w_j\bigl([T^{j+1}]R_{G,H}\bigr)
\le |K|^{2d-m}\prod_{j=0}^{m-1}\sum_{x\in K}w_j(x).
\]

This is `polynomial_large_sieve`. The subsequent elimination lemmas prove the
two-, three-, and four-field versions by iteration, with the full cardinality
and cutoff factors retained.

## 4. The actual four-prime Fourier cutoff estimate

Set `λ = 199/200` and write the coefficient Fourier transform as

\[
\Phi_p(x)=\sum_{a=0}^{A-1}p(a)e^{2\pi i(a+1)x}.
\]

Assume `p(a) ≥ 0`, `∑ a, p(a) = 1`, and the repository's actual
`Fourier26.FourierTest p`. The latter says that, whenever `qr = 210` and `q > 1`,

\[
\sum_{k=0}^{q-1}\left|\Phi_p\left(\frac{k}{q}+\frac{\ell}{r}\right)\right|
 <\lambda\sqrt q\qquad(\ell\in\mathbb Z).
\]

### Parameter order and hypotheses

The theorem takes four primes `q₁,q₂,q₃,q₄` with

\[
q_1(q_2(q_3q_4))=210,
\]

and the explicitly stated coprimalities

\[
\gcd(q_3,q_4)=1,\quad
\gcd(q_2,q_3q_4)=1,\quad
\gcd(q_1,q_2q_3q_4)=1.
\]

The corresponding degrees must satisfy `d₁ ≤ d₂ ≤ d₃ ≤ d₄`. The primes are
therefore ordered **together with their assigned degrees**; the theorem does
not fix the order to `2,3,5,7` while allowing arbitrary unsorted degrees. Let
`D = d₄`.

For each of the four Farey pairs, let `cᵢⱼ` be the representative in
`{0,…,qᵢ−1}` of `[T^(j+1)] Rᵢ`. The definition `fourFareySum` is

\[
\mathcal S_n(\mathbf d)=
 \sum_{(G_1,H_1),\ldots,(G_4,H_4)}
 \prod_{j=0}^{n-1}
 \left|\Phi_p\left(\sum_{i=1}^4\frac{c_{ij}}{q_i}\right)\right|.
\]

All reduced pairs of the specified degrees are included. No restriction on
`Hᵢ(0)` is needed for this Fourier-average estimate.

### Checked bound

For every natural-number cutoff `M` and every `n ≥ 2M`,
[`fourPrime_farey_cutoff_long`](../TaylorGalois/RandomFourPrimeAverage.lean)
proves

\[
\boxed{
\frac{\mathcal S_n(\mathbf d)}{\prod_{i=1}^4q_i^{d_i}}
 \le 210^{\max(D-M,0)}\lambda^{2\min(D,M)}.
}
\]

The subtraction in the Lean exponent `d₄ - M` is truncated natural-number
subtraction. In particular, `fourPrime_farey_normalized_four_long` proves
`λ^(2D)` as the bound whenever `n ≥ 2D`. The theorem
`fourPrime_farey_capped` retains the sharper individual factors
`∏ i, qᵢ^(max(dᵢ−M,0))` at length `2 min(D,M)`.

The CRT identities in `RandomFourierCRT` identify each suffix sum over finite
fields with the appropriate shifted grid sum in `FourierTest`. Combined with
the four-field large sieve, they supply the actual constants above. Bounds for
longer products use `|Φ_p(x)| ≤ 1`. There is no assumed Fourier-to-Galois theorem
in this derivation.

## 5. An unconditional computable lower endpoint

[`AlphabetProbabilityEndpoint.lean`](../TaylorGalois/AlphabetProbabilityEndpoint.lean)
defines the computable word with every actual coefficient equal to `2`, for any
alphabet containing `2`. Its rows are

\[
1+2X+\cdots+2X^n.
\]

Their rational Galois groups are `S_n` for all positive `n`, by the already
proved positive rational-family classification. Thus the rational
other-group frequency is identically zero, and the frequency tends to zero
over every number field. The associated power series has radius one.

This is one explicit endpoint word. It does **not** assert a zero-frequency
continuation of every prescribed finite prefix. The latter is needed for the
stronger dense and oscillatory bounded-alphabet constructions.

## 6. What still separates these results from `FourPrimeEstimate`

`Alphabet.MonicEstimate p` asks for constants `c > 0` and `K ≥ 0` such that the
probability of a monic row whose Galois group is neither symmetric nor
alternating is at most `K / n^c`, for every `n ≥ 8`. `FourPrimeEstimate` asks for
this conclusion for every strictly positive normalized law satisfying
`FourierTest`.

The following mathematical and integration steps remain:

1. **Character/Farey identification and divisor summation.** The exact joint
   character formula and its discrepancy inequality are now proved, including
   unequal degrees and zero constant coefficients. For each monic `H` over
   `F_q`, the next step is a bijection from numerators `G` of degree less than
   `deg H` to quotient characters `ψ_G`, satisfying
   `scalarPhase ψ_G (X^j) = [T^(j+1)] reciprocalSeries (deg H) G H`.
   One must then reduce `G/H` by its gcd, count monic denominator multiples,
   handle the trivial coordinates through reduced denominator `1`, and sum
   over degrees. This is the remaining link between the checked joint
   discrepancy formula and the checked Farey average. The resulting averaged
   estimate must also be combined with the fixed-modulus mixing bound.
2. **Factor-degree sieve.** Prove the small-factor estimates, polynomial
   factorization statistics, and the sieve that excludes proper factors of
   the remaining degrees. These are the substantive irreducibility arguments
   of Part III of the reference.
3. **Permutation-group sieve.** Relate finite-field factorization types to
   permutations in the rational Galois group and prove the partition and
   group estimates that exclude the remaining transitive subgroups. These
   are the substantive arguments in Part IV, including its extension of the
   Łuczak–Pyber estimate. Irreducibility alone is insufficient here.
4. **Probability-space integration.** Identify the finite weighted coefficient
   probabilities with the relevant cylinders of `Alphabet.iid p`, account for
   coefficient reversal in `monicRow`, and convert the combined estimates to
   the exact quantified `MonicEstimate` statement.

No external formalization with an unproved theorem, `sorry`, or a custom
probability axiom is used to fill these steps. The conditional bounded-alphabet
results in `AlphabetMain.lean` retain their stated `FourPrimeEstimate`
hypothesis.

## 7. Source and validation map

| Module | Checked contribution |
| --- | --- |
| `RandomFiniteFourier` | Finite product probabilities, character inversion, discrepancy |
| `RandomBlockProducts` | Block contraction product bounds |
| `RandomPowerBasisCharacters` | Detection by characters in consecutive power blocks |
| `RandomFourierGap` | Strict Fourier gap for positive interval laws |
| `RandomPolynomialMixing` | Monic polynomial model and uniform remainder mixing |
| `RandomJointDivisors` | Actual joint congruence event, exact Fourier identity, discrepancy |
| `RandomJointPhases` | Explicit scalar phases and identities using `intervalFourier` |
| `RandomFareySeparation` | Injectivity of the `2d`-coefficient Farey fingerprint |
| `RandomLargeSieve` | Finite one-field polynomial large sieve |
| `RandomSieveIteration` | Successive elimination through four finite fields |
| `RandomFourierLargeSieve` | Actual Fourier-test bounds for one field |
| `RandomFourierCRT` | CRT grid identities and four-prime marginal bounds |
| `RandomFourPrimeAverage` | Normalized four-prime estimates, including the even cutoff |
| `AlphabetProbabilityEndpoint` | Computable constant-2 lower endpoint over every number field |

All fourteen modules were compiled with the repository's pinned Lean toolchain.
The final edited modules were replayed without warnings. Transitive axiom
audits covering twenty-seven main results, including the uniform mixing
theorem, exact joint divisor identities, scalar-phase discrepancy bound,
Farey injectivity, four-field large sieve, cutoff theorem, and endpoint,
reported only `propext`, `Classical.choice`, and `Quot.sound`. The new source
contains no `sorry`, `admit`, custom axiom declaration, or `native_decide`.
