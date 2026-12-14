# Checked random-polynomial estimates and the remaining Galois probability gap

**Completion update, 14 December 2026.** The former remaining probability
input is now proved in `RandomGaloisProbability.fourPrimeEstimate`.
[BOUNDED_ALPHABET_COMPLETE](BOUNDED_ALPHABET_COMPLETE.md) gives the final
statements, proof chain and scope. This note preserves the preceding
stage of the development; descriptions below of an outstanding Galois
estimate record that earlier stage.


This note describes the unconditional results added in the `Random*` modules and
`AlphabetProbabilityEndpoint.lean`. **They do not discharge
`Alphabet.FourPrimeEstimate`.** The hypotheses displayed below are mathematical
hypotheses of proved theorems; no random-polynomial conclusion is supplied as an
axiom or silently assumed.

The mathematical reference is L. Bary-Soroker, D. Koukoulopoulos and G. Kozma,
[*Irreducibility of random polynomials: general measures*](https://arxiv.org/abs/2007.14567),
*Inventiones Mathematicae* **233** (2023), 1041–1120. The new proofs independently
formalize finite Fourier and polynomial Farey arguments from Sections 4–6,
finite prime-polynomial and Brun estimates from Section 8, and several
factor-count consequences. The four-prime result specializes the finite averaging step in Lemma 6.3 to
`s = 1`, `γ = 1/2`, and the product of primes `210`.

## 1. Uniform geometric mixing for one polynomial modulus

Let `A ≥ 2` be the alphabet size, and let `p : Fin A → ℝ` satisfy

$$
p(a)>0\quad\text{for every }a,\qquad \sum_a p(a)=1.
$$

The index `a : Fin A` represents the integer coefficient `a.val + 1`. For a
coefficient vector `a : Fin n → Fin A`, the definition `monicPolynomial` is

$$
F_a(X)=X^n+\sum_{i=0}^{n-1}(a_i+1)X^i.
$$

Its monicity and degree `n` are proved; the degree statement requires a
nontrivial coefficient semiring. Probabilities are explicit finite sums with
product weights `∏ i, p(a_i)`.

Fix a positive integer `P`, which need not be prime. The theorem
[`positive_law_remainder_mixing`](../TaylorGalois/RandomPolynomialMixing.lean)
proves the existence of a real number `β` with `0 ≤ β < 1` such that, for **every**
monic `f : (ZMod P)[X]` with unit constant coefficient, every length `n`, and every
polynomial `C`,

$$
\left|\Pr\bigl(f\mid F_a-C\bigr)-P^{-d}\right|
   \le \beta^{\lfloor n/d\rfloor},\qquad d=\deg f.
$$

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

$$
\psi_i(mx)=e^{2\pi i m\widetilde r/q_i}\quad(m\in\mathbb N),
$$

where `r̃` is its standard representative. This is constructed from mathlib's
finite `ZMod` character equivalence; `scalarPhase_apply` proves the displayed
formula. Set

$$
\Theta_{\boldsymbol\psi,j}
 =\sum_i\frac{\widetilde{\operatorname{scalarPhase}(\psi_i,\xi_i^j)}}{q_i}.
$$

For target polynomials `Cᵢ`, with classes `C̄ᵢ ∈ Rᵢ`, the theorem
[`jointRemainderProbability_intervalFourier`](../TaylorGalois/RandomJointPhases.lean)
proves the exact identity in the complex numbers

$$
\Pr\bigl(\forall i,\ f_i\mid F_n-C_i\bigr)
 =\frac1N\sum_{\boldsymbol\psi}
   \left(\prod_i\psi_i(\xi_i^n-\overline C_i)\right)
   \prod_{j=0}^{n-1}\Phi_p(\Theta_{\boldsymbol\psi,j}).
$$

Here `Φₚ(x) = ∑ a, p(a) exp(2πi(a+1)x)` is the existing `intervalFourier`.
The identity is algebraic and holds even without positivity or normalization
of the real coefficient weights. When `∑ a, p(a) = 1`,
`jointRemainderProbability_interval_discrepancy` proves

$$
\left|\Pr\bigl(\forall i,\ f_i\mid F_n-C_i\bigr)-\frac1N\right|
 \le\frac1N\sum_{\boldsymbol\psi\ne\boldsymbol0}
       \prod_{j=0}^{n-1}|\Phi_p(\Theta_{\boldsymbol\psi,j})|.
$$

Only the tuple consisting entirely of trivial characters is omitted. Individual
coordinates may still be trivial. This is an actual joint divisibility bound,
proved from the explicit event; it is not a hypothesis asserting the desired
bound. Its phases are now identified with reciprocal-series coefficients by
the proved character–numerator bijection described below.

## 3. Polynomial Farey separation and finite large-sieve bounds

For a finite field `K` and natural number `d`, `FareyPair K d` consists of pairs
`(G,H)` such that

- `H` is monic of degree `d`;
- the polynomial degree of `G` is strictly less than `d`;
- `G` and `H` are coprime.

The numerator condition uses polynomial `degree`, so the zero polynomial is
handled correctly. Define the reciprocal power series

$$
R_{G,H}(T)=\frac{T^dG(T^{-1})}{T^dH(T^{-1})}.
$$

Its denominator has constant coefficient one. The theorem
[`fareyFingerprint_injective`](../TaylorGalois/RandomFareySeparation.lean)
proves that the first `2d` positive-degree coefficients of this series uniquely
determine the pair. Its proof cross-multiplies truncated power series, applies a
degree bound, and uses coprimality and monicity. It does not assume an analytic
large-sieve theorem.

Consequently, for `m ≤ 2d` and nonnegative weights `w_j : K → ℝ`,

$$
\sum_{(G,H)}\prod_{j=0}^{m-1}w_j\bigl([T^{j+1}]R_{G,H}\bigr)
\le |K|^{2d-m}\prod_{j=0}^{m-1}\sum_{x\in K}w_j(x).
$$

This is `polynomial_large_sieve`. The subsequent elimination lemmas prove the
two-, three-, and four-field versions by iteration, with the full cardinality
and cutoff factors retained.

## 4. The actual four-prime Fourier cutoff estimate

Set `λ = 199/200` and write the coefficient Fourier transform as

$$
\Phi_p(x)=\sum_{a=0}^{A-1}p(a)e^{2\pi i(a+1)x}.
$$

Assume `p(a) ≥ 0`, `∑ a, p(a) = 1`, and the repository's actual
`Fourier26.FourierTest p`. The latter says that, whenever `qr = 210` and `q > 1`,

$$
\sum_{k=0}^{q-1}\left|\Phi_p\left(\frac{k}{q}+\frac{\ell}{r}\right)\right|
 <\lambda\sqrt q\qquad(\ell\in\mathbb Z).
$$

### Parameter order and hypotheses

The theorem takes four primes `q₁,q₂,q₃,q₄` with

$$
q_1(q_2(q_3q_4))=210,
$$

and the explicitly stated coprimalities

$$
\gcd(q_3,q_4)=1,\quad
\gcd(q_2,q_3q_4)=1,\quad
\gcd(q_1,q_2q_3q_4)=1.
$$

The corresponding degrees must satisfy `d₁ ≤ d₂ ≤ d₃ ≤ d₄`. The primes are
therefore ordered **together with their assigned degrees**; the theorem does
not fix the order to `2,3,5,7` while allowing arbitrary unsorted degrees. Let
`D = d₄`. The new wrapper `jointFareyAverage_fourPrime_cutoff` removes this
ordering assumption. It proves invariance under simultaneous permutation of
primes and degrees and applies `Tuple.sort`, obtaining the same estimate for
every degree vector with `D = max i, dᵢ`. Its hypotheses are primality,
pairwise coprimality, and `∏ i, qᵢ = 210`, for `q : Fin 4 → ℕ`.

For each of the four Farey pairs, let `cᵢⱼ` be the representative in
`{0,…,qᵢ−1}` of `[T^(j+1)] Rᵢ`. The definition `fourFareySum` is

$$
\mathcal S_n(\mathbf d)=
 \sum_{(G_1,H_1),\ldots,(G_4,H_4)}
 \prod_{j=0}^{n-1}
 \left|\Phi_p\left(\sum_{i=1}^4\frac{c_{ij}}{q_i}\right)\right|.
$$

All reduced pairs of the specified degrees are included. No restriction on
`Hᵢ(0)` is needed for this Fourier-average estimate.

### Checked bound

For every natural-number cutoff `M` and every `n ≥ 2M`,
[`fourPrime_farey_cutoff_long`](../TaylorGalois/RandomFourPrimeAverage.lean)
proves

$$
\boxed{
\frac{\mathcal S_n(\mathbf d)}{\prod_{i=1}^4q_i^{d_i}}
 \le 210^{\max(D-M,0)}\lambda^{2\min(D,M)}.
}
$$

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

## 5. Character numerators and exact gcd regrouping

For every prime `q` and monic `H : (ZMod q)[X]` of degree `d`,
[`characterNumeratorEquiv`](../TaylorGalois/RandomCharacterNumerator.lean)
constructs a bijection between additive characters of `F_q[X]/(H)` and proper
numerators `G` of degree less than `d`. It sends the trivial character to zero
and proves, for every `j ≥ 0`,

$$
\operatorname{scalarPhase}(\psi_G,\xi^j)
 =[T^{j+1}]\frac{T^dG(T^{-1})}{T^dH(T^{-1})}.
$$

The proof derives the polynomial linear recurrence, reconstructs its proper
numerator, proves injectivity on a quotient power basis, and uses equal finite
cardinalities. It covers degree zero and requires neither irreducibility of
`H` nor a nonzero constant coefficient. The actual joint discrepancy is then
reindexed by numerator tuples in `RandomDivisorNumerators`.

The modules `RandomReducedFractions*` prove a canonical finite equivalence
`(H,G) ↔ (ℓ,(H₀,G₀),D)` with `H=D H₀`, `G=D G₀`, the pair `(G₀,H₀)` reduced,
`deg H₀=ℓ`, and `D` monic of degree `d−ℓ`. Reciprocal-series cancellation is
proved. The zero numerator has reduced pair `(0,1)` and reduced degree zero.
The exact monic multiplier count is `q^(d−ℓ)`. This yields exact single-field
and joint finite-sum regrouping identities, including removal of precisely
the all-zero numerator and reduced-degree tuples.

If `H(0) ≠ 0`, then both the reduced denominator and the multiplier have
nonzero constants. `sum_joint_nonzero_unit_reciprocalSeries_le` retains the
restriction on the reduced denominator and bounds the multiplier count by the
total monic count. Its weight hypothesis is only nonnegativity. Thus gcd
cancellation, multiplier cardinalities, and individual trivial coordinates are
all proved parts of the averaging argument.

## 6. Bounds for the actual averaged divisor discrepancy

For `N(d)=∏ i, qᵢ^dᵢ`, `jointBoundedDiscrepancy` is the finite weighted quantity

$$
\Delta_{\mathbf q}(n;m)=
\sum_{\substack{0\le d_i\le m\\H_i\text{ monic},\ \deg H_i=d_i\\H_i(0)\ne0}}
\max_{\deg C_i<d_i}
\left|\Pr\bigl(\forall i,\ H_i\mid F_n-C_i\bigr)-N(\mathbf d)^{-1}\right|.
$$

The maximum is a finite supremum over all proper remainder representatives.
The same coefficient vector is used in every residue field. If
`δ_q(n;ℓ)=jointUnitFareyAverage q p n ℓ` denotes the reduced Fourier sum
normalized by `N(ℓ)`, retaining nonzero denominator constants, the checked
bound is

$$
\boxed{
\Delta_{\mathbf q}(n;m)\le(m+1)^r
\sum_{\substack{0\le\ell_i\le m\\\boldsymbol\ell\ne\boldsymbol0}}
\delta_{\mathbf q}(n;\boldsymbol\ell),\qquad r=|I|.
}
$$

There is also the sharper exact-degree version without the outer `(m+1)^r`.
This proves the probability-to-Farey reduction corresponding to (4.6) of the
reference, including maxima, degree summation, and zero-frequency deletion.

### Uniform weak estimates

Chinese remainders prevent cancellation between scalar characters from
pairwise coprime moduli. The joint block-contraction proof supplies one
`0 ≤ β < 1`, depending only on the fixed moduli and positive coefficient law.
The joint mixing theorem itself permits positive composite moduli. For prime
moduli, the actual averaged bound is

$$
\boxed{\Delta_{\mathbf q}(n;m)\le(m+1)^r P^m\beta^{\lfloor n/m\rfloor},
\qquad P=\prod_iq_i.}
$$

This is `positive_law_joint_bounded_discrepancy_mixing`. It holds for every
`n,m`, with natural division at zero interpreted as in Lean, and needs no
`FourierTest`. A separate theorem proves
`δ_q(n;d) ≤ N(d) β^(n/D)` for every nonzero degree tuple with all `dᵢ ≤ D`.
Its counting step uses the proved Farey fingerprint injection to obtain at
most `N(d)^2` reduced tuples. `positive_law_jointBoundedDiscrepancy_tendsto`
proves that the complete actual `Δ(n;m)` tends to zero for every fixed `m`,
including `m=0`.

### Explicit four-prime bound with three error terms

For a positive normalized law satisfying `FourierTest`, four pairwise coprime
primes with product `210`, and `λ=199/200`, the theorem
[`positive_law_fourPrime_bounded_discrepancy`](../TaylorGalois/RandomFourPrimeBoundedDiscrepancy.lean)
supplies one `0 ≤ β < 1` such that, for every natural `n,m,B,M` with `2M ≤ n`,

$$
\boxed{
\Delta_{\mathbf q}(n;m)\le(m+1)^8
\left[210^B\beta^{\lfloor n/B\rfloor}
+\lambda^{2\min(B,M)}
+210^{\max(m-M,0)}\lambda^{2M}\right].
}
$$

`B` is the small-degree threshold and `M` is the Fourier cutoff. The three
terms control small, intermediate, and large denominator degrees. Keeping
the large-degree term separate retains its contraction `λ^(2M)` when `m>M`.
The factor `(m+1)^8` accounts for two four-dimensional degree boxes. This is
an estimate for the actual summed maximum discrepancies, derived from the
original coefficient law and its concrete Fourier test. No divisor
discrepancy or random-polynomial irreducibility conclusion is an input.

### Checked asymptotic decay beyond half the degree

[`RandomRapidDiscrepancy.lean`](../TaylorGalois/RandomRapidDiscrepancy.lean)
now proves, under the same positive-law and four-prime Fourier hypotheses,

$$
 n^k\Delta_{\mathbf q}(n;\lfloor n/2\rfloor)\longrightarrow0
 \quad\text{for every }k\in\mathbb N.
$$

It also gives the uniform constant-over-power form: for every `k` there is
`K ≥ 0` such that `Δ(n;floor(n/2)) ≤ K/n^k` for every `n ≥ 1`.
The proof chooses an integer `T ≥ 2` with `210 β^T < 1`, sets
`B(n)=floor(sqrt(floor(n/T)))`, and checks the integer inequalities
`T B(n)^2 ≤ n`, `B(n) ≤ floor(n/2)`, and `n+1 ≤ 4 T B(n)^2`
when `B(n) ≥ 1`. The three errors reduce to polynomial factors times
geometric sequences. Mathlib's proved polynomial-times-geometric limit
then supplies every rate; no unspecified asymptotic estimate is assumed.

[`RandomLinearDiscrepancy.lean`](../TaylorGalois/RandomLinearDiscrepancy.lean)
extends both conclusions to the larger cutoff

$$
 m(n)=\lfloor n/2\rfloor+\lfloor n/2000\rfloor.
$$

Thus, for every natural `k`, `n^k Δ(n;m(n)) → 0`, and there is `K ≥ 0`
such that `Δ(n;m(n)) ≤ K/n^k` for all `n ≥ 1`. The proof uses the
kernel-checked rational inequality `210 (199/200)^2000 < 1`, together with
`2000 floor(n/2000) ≤ 2 floor(n/2)`. The large-degree term is at most
`[210 (199/200)^2000]^floor(n/2000)`. Choosing the square-root threshold
below `floor(n/2000)` reduces this error and the middle error to the same
geometric form. This establishes a fixed linear excess beyond half the
degree, with no additional Fourier or asymptotic hypothesis.

### Every sublinear excess is covered

[`RandomSublinearDiscrepancy.lean`](../TaylorGalois/RandomSublinearDiscrepancy.lean)
proves that the actual discrepancy is monotone in its degree cutoff and that,
for every real $\theta<1$,

$$
 \left\lceil n^\theta\right\rceil
 \le\left\lfloor n/2000\right\rfloor
 \quad\text{for all sufficiently large }n.
$$

Consequently, under the same positive-law and four-prime Fourier hypotheses,

$$
 n^k\Delta_{\mathbf q}
 \left(n;\left\lfloor n/2\right\rfloor+\left\lceil n^\theta\right\rceil\right)
 \longrightarrow0
 \qquad(\theta<1,\ k\in\mathbb N).
$$

The certified-law corollaries give one positive law for each alphabet of at
least 26 letters that works simultaneously for every such $\theta$ and
every power $k$. The uniform law works for every alphabet of at least 35
letters. Thus the sublinear-excess cutoffs required by the reference are
covered by checked comparison and monotonicity lemmas.

### Certified coefficient laws

[`RandomCertifiedDiscrepancy.lean`](../TaylorGalois/RandomCertifiedDiscrepancy.lean)
fixes the concrete moduli to `(2,3,5,7)` and discharges `FourierTest` using
the repository's exact certificates. For every alphabet length `A ≥ 26`,
`exists_positive_law_linear_discrepancy` supplies a positive normalized
law for which all the rapid-decay and uniform inverse-polynomial conclusions
above hold. For every `A ≥ 35`, the two `uniform_law_linear_discrepancy_*`
theorems give those conclusions for the uniform law `p(a)=1/A`.
These corollaries have no unproved Fourier or probability estimate among
their hypotheses. Their conclusions concern averaged divisibility
discrepancy, rather than Galois-group probabilities.

## 7. Finite factor statistics from the actual discrepancy

The new finite sieve layer independently formalizes the prime-polynomial and
Brun arguments corresponding to Section 8 of the reference. It operates on
the actual coefficient-vector mass. The same sampled vector is reduced in
all residue fields.

### Prime counts and Euler products

Let $\mathcal P_q(\ell)$ be the monic irreducible polynomials over
$\mathbb F_q$ of degree at most $\ell$, with nonzero constant coefficient.
The algebraic counting argument in `RandomPrimePolynomial` proves

$$
 d\,I_q(d)\le q^d\qquad(d>0),
$$

where $I_q(d)$ counts monic irreducibles of exact degree $d$. The product
of all such degree-$d$ polynomials divides $X^{q^d}-X$, which proves the
inequality by degrees.

`RandomPolynomialEuler` constructs an injective map from monic polynomials
of degree at most $\ell$ into the finite box of their irreducible-factor
exponents. Summing reciprocal norms over that box and bounding the finite
geometric series proves

$$
 \prod_{\substack{P\text{ monic irreducible}\\\deg P\le\ell}}
       (1-q^{-\deg P})\le\frac1{\ell+1}.
$$

Removing the single prime polynomial $X$ costs at most two. Grouping the
reciprocal-prime sum by degree gives the harmonic upper bound. The resulting
checked estimates are

$$
 \boxed{
 \prod_{P\in\mathcal P_q(\ell)}(1-q^{-\deg P})\le\frac2{\ell+1},
 \qquad
 \sum_{P\in\mathcal P_q(\ell)}q^{-\deg P}
       \le H_\ell\le1+\log\ell .}
$$

The statements cover $\ell=0$, using the empty-product convention and
Lean's value $\log0=0$. No prime-polynomial asymptotic is assumed.

### Simultaneous residual prime avoidance

Let $r$ be the number of residue fields, and let $D_i$ be monic
polynomials with nonzero constants. Put
$N(D)=\prod_iq_i^{\deg D_i}$. Define the actual event

$$
 E(D,\ell)=
 \left\{\forall i,\ D_i\mid F_n\ ;\quad
 \forall i,\ \forall P\in\mathcal P_{q_i}(\ell),\ D_iP\nmid F_n\right\}.
$$

If natural numbers $v,m$ satisfy

$$
 \deg D_i+2v\ell\le m\quad\text{for every }i,
 \qquad 6r(1+\log\ell)\le2v+1,
$$

`joint_small_prime_avoidance_log` proves

$$
 \boxed{
 \Pr(E(D,\ell))\le
 \frac2{N(D)}\left(\frac2{\ell+1}\right)^r
 +(2v+1)\Delta_{\mathbf q}(n;m).}
$$

The fully explicit coarser choice $v=3r(\ell+1)$ is also proved. Its degree
expenditure is $6r(\ell+1)\ell$, and its error multiplier is
$6r(\ell+1)+1$. The finite inequalities need only nonnegative coefficient
weights; normalization makes the mass a probability.

The proof first establishes weighted Bonferroni inequalities and compares
truncated intersection moments with a finite Bernoulli model. Componentwise
coprimality makes the products of distinct prime tuples injective. Their
actual divisibility errors therefore embed into the existing $\Delta$
sum. Neither a divisor-sieve conclusion nor independence between the original
reductions is an input.

### Distinct-factor moments and upper tails near the model mean

For a finite componentwise-coprime family of monic polynomial tuples,
each nonconstant in at least one coordinate and with nonzero constants, let $Z$ count the tuples dividing the sampled
reductions. Put $\mu=\sum N(P)^{-1}$, the model mean. If every coordinate degree of a
factor tuple is at most $\ell$, and $k\ell\le m$, then

$$
 \mathbb E\binom Zk\le e_k+\Delta_{\mathbf q}(n;m),
 \qquad e_k\le\frac{\mu^k}{k!}.
$$

Consequently, for $k\le K$,

$$
 \boxed{
 \Pr(Z\ge K)\le
 \frac{\mu^k/k!+\Delta_{\mathbf q}(n;m)}{\binom Kk}.}
$$

The threshold $K$ and the moment order $k$ are separate. In particular,
if $\eta\ge0$ and $\mu\le\eta(K+1-k)$, the proved bound is

$$
 \Pr(Z\ge K)\le\eta^k+\Delta_{\mathbf q}(n;m).
$$

For all prime atoms up to degree $\ell$ in $r$ residue fields,
$\mu\le r(1+\log\ell)$. Thus the estimate can be used at thresholds
arbitrarily close to this model mean. The statistic counts **distinct** prime
factors; multiplicity estimates and the full smooth-part distribution remain
separate tasks.

### A genuine inverse-square roughness bound

For the four primes with product $210$, take $D_i=1$ and
$b(n)=\lfloor\sqrt{\lfloor n/96\rfloor}\rfloor$. For $n\ge96$,

$$
 24(b(n)+1)b(n)\le\lfloor n/2\rfloor.
$$

The explicit finite sieve and the already proved
$\Delta(n;\lfloor n/2\rfloor)=O(n^{-3})$ yield one $C\ge0$ such that

$$
 \boxed{
 \Pr\left(\forall i,\ \text{the reduction modulo }q_i\text{ has no factor in }
        \mathcal P_{q_i}(b(n))\right)\le\frac C{n^2}
 \quad(n\ge96).}
$$

If $\Delta(n;\lfloor n/2\rfloor)\le K/n^3$, the proof permits the
explicit constant $C=32\cdot96^2+50K$. The theorem retains the positive-law
and `FourierTest` hypotheses. Its
certified-law corollaries supply a positive law for every alphabet of at
least 26 letters and the uniform law for every alphabet of at least 35
letters. The event is simultaneous finite-field roughness; it is not
rational irreducibility or a Galois-group event.

## 8. Exact iid and Taylor-reversal identification

For every predicate $E$ on $n$ coefficient letters, `iid_prefix_event`
identifies its cylinder probability under `Alphabet.iid p` with the explicit
finite mass

$$
 \sum_{a:\operatorname{Fin}(n)\to\operatorname{Fin}(A)}
       \mathbf1_{E(a)}\prod_i p(a_i).
$$

Reversing the finite vector preserves this mass. The theorem
`monicRow_eq_monicPolynomial` identifies the actual monic reversal
`Alphabet.monicRow w n` with `monicPolynomial` evaluated at the reversed first
$n$ letters. Therefore `iid_monicRow_event` proves, for every predicate
$E:\mathbb Q[X]\to\mathrm{Prop}$, the exact identity

$$
 \Pr_{\operatorname{iid}(p)}(E(\operatorname{monicRow}(w,n)))
 =\sum_a\mathbf1_{E(F_a)}\prod_i p(a_i).
$$

This closes the probability-space and reversal identification. Converting a
proved finite Galois estimate to `MonicEstimate` no longer requires a new
probability model; the substantive finite Galois estimate is still missing.

### Rational reducibility and the zero-root exception

The checked algebraic bridge in `RandomRationalFactors` proves that a monic
integer polynomial of degree $n\ge2$ which is reducible over $\mathbb Q$
has a monic integral divisor of some degree
$1\le d\le\lfloor n/2\rfloor$. Its reductions remain monic, preserve the
same degree $d$, and divide the corresponding reductions of the original
polynomial. `RandomRationalFactorEvents` converts this implication into a
finite weighted union bound for the actual common-factor-degree events.

For a prime $q$, put

$$
 z_q=\sum_{\substack{a\in\{0,\ldots,A-1\}\\q\mid a+1}}p(a).
$$

`monicPolynomial_X_pow_mass` proves the exact identity
$\Pr(X^s\mid F_n\bmod q)=z_q^s$ for $s\le n$.
The event is precisely the vanishing of the first $s$ coefficients.
For a positive normalized law, `exists_uniform_X_adic_rate` supplies the
single rate $\beta=1-p(0)<1$, valid for every rational prime.

Outside these zero-root exceptions, a common degree-$d$ factor yields,
in coordinate $i$, a monic divisor with nonzero constant coefficient
of degree $d-r_i$, with $0\le r_i<s$ and $r_i\le d$.
Write $U_{\mathbf q}(d,s)$ for this actual simultaneous shifted-degree
event. The final checked bound is

$$
 \Pr_{\operatorname{iid}(p)}
 \bigl(\operatorname{monicRow}(w,n)\text{ is reducible over }\mathbb Q\bigr)
 \le
 \sum_i z_{q_i}^{\,s}
 +\sum_{d=1}^{\lfloor n/2\rfloor}\Pr(U_{\mathbf q}(d,s)),
 \qquad n\ge2,\ s\le n.
$$

This is
`iid_monicRow_reducible_le_X_power_and_shifted_factors`.
The simpler unshifted common-factor bound is also transported to the actual
iid Taylor rows. These statements prove the algebraic and probability-space
reductions. They do not yet bound all of the shifted-factor events on the
right-hand side.

## 9. An unconditional computable lower endpoint

[`AlphabetProbabilityEndpoint.lean`](../TaylorGalois/AlphabetProbabilityEndpoint.lean)
defines the computable word with every actual coefficient equal to `2`, for any
alphabet containing `2`. Its rows are

$$
1+2X+\cdots+2X^n.
$$

Their rational Galois groups are `S_n` for all positive `n`, by the already
proved positive rational-family classification. Thus the rational
other-group frequency is identically zero, and the frequency tends to zero
over every number field. The associated power series has radius one.

This is one explicit endpoint word. It does **not** assert a zero-frequency
continuation of every prescribed finite prefix. The latter is needed for the
stronger dense and oscillatory bounded-alphabet constructions.

## 10. What still separates these results from `FourPrimeEstimate`

`Alphabet.MonicEstimate p` asks for constants $c>0$ and $K\ge0$ such
that the probability of a monic row whose Galois group is neither symmetric
nor alternating is at most $K/n^c$, for every $n\ge8$.
`FourPrimeEstimate` asks for this conclusion for every strictly positive
normalized law satisfying `FourierTest`.

The analytic averaging, sublinear cutoff comparison, finite iid model,
Taylor reversal, rational-factor reduction, and zero-root exception are now
checked. The remaining substantive steps are the following.

1. **Small factors over the integers.** The cyclotomic and noncyclotomic
   small-factor estimates must be proved for the interval coefficient laws.
   In particular, the finite-field union bound alone cannot remove bounded
   integer factors. The reference's Section 7 uses anti-concentration and
   quantitative Mahler-measure arguments for this step.
2. **Finite-field factor anatomy and common degrees.** The complete
   distribution of the smooth part, multiplicities of repeated factors,
   concentration estimates for the relevant additive factor statistics,
   and the common-divisor-degree sieve of Sections 9–10 remain. The checked
   Brun estimate and sharp distinct-factor upper tails are inputs to these
   arguments; they do not by themselves bound all shifted-factor events.
3. **The Frobenius and permutation-group sieve.** A generic
   factorization-partition-to-Galois-cycle statement, including repeated
   finite-field factors, and the quantitative bad-transitive-group estimate
   of Sections 11–12 remain. Irreducibility alone does not give the required
   symmetric-or-alternating conclusion.

Once the finite Galois probability estimate is established, the exact iid
identities above provide its probability-space transport. The remaining
constant choices and finitely many initial degrees must then be assembled
into the quantified `MonicEstimate` statement.

### Exact group-theoretic handoff

The still-unformalized Proposition 12.1 of the reference has the following
scope. Let $\mu$ be a probability measure on partitions $\rho$ of $n$.
Assume fixed constants
$C\ge1$, $0<t<1$, $0<\kappa\le1$, and $0<\delta\le1/10$, with:

- For integers $2\le k,\ell\le n/4$,
  $\mu(\{k,\ell\}\subseteq\rho)\le C/(k\ell)$. The inclusion is as
  multisets, so $k=\ell$ requires two occurrences.
- For integers $n^{1-\delta/2}\le k\le n/2$, the probability that a
  submultiset of $\rho$ has sum $k$ is at most $Ck^{-\delta}$.
- For every $f:\mathbb N\to\{0,1\}$ and integer
  $1\le m\le n/\log n$, put $L_f(m)=\sum_{k=1}^m f(k)/k$. Then
  $$
   \mu\left(\sum_{\substack{k\in\rho\\k\le m}}f(k)
                 \le tL_f(m)\right)\le C e^{-\kappa L_f(m)}.
  $$
  The sum over the partition counts multiplicity.

For every fixed $0<\varepsilon<\delta/2$, its conclusion is the bound

$$
 \mu\left(
   \begin{array}{c}
   \text{some element of a transitive subgroup not containing }A_n\\
   \text{has cycle partition an }n^\theta\text{-merging of }\rho
   \end{array}\right)
 \ll_{C,t,\kappa,\delta,\varepsilon}
 (\log n)^2 n^{-\kappa(\delta/4-\theta/2)},
$$

uniformly for $0\le\theta\le\delta/2-\varepsilon$ and sufficiently large
$n$. A $y$-merging groups equal input parts in blocks of cardinality at
most $y$, replacing each block by its sum; unequal parts cannot be joined.
The cycle partition includes fixed-point parts of size one, whereas
mathlib's `Equiv.Perm.cycleType` omits fixed points.

The required algebraic precursor is Lemma 11.3: for a monic square-free
integer polynomial, if the maximum multiplicity in its finite-field
factorization is $M$, a lifted Frobenius has cycle partition an
$M$-merging of that factorization partition. The group
argument also uses Babai's minimal-support bound for primitive groups not
containing the alternating group. The repository's existing prime-cycle
criteria do not supply this general estimate.

### A concrete source lead for the integer small-factor step

A read-only source review identified
[`exists_uniform_quantitative_log_mahler_bound`](https://github.com/ckkogler/odlyzko-poonen-lean/blob/e79540e23d591907eed55268f1ada10340d1de69/OdlyzkoPoonen/Analysis/UniformQuantitativeMahler.lean)
at commit `e79540e23d591907eed55268f1ada10340d1de69` of
`ckkogler/odlyzko-poonen-lean` (0BSD, Lean 4.35.0-rc2).
Its statement is a uniform quantitative Mahler bound for noncyclotomic
monic irreducible integer polynomials with nonzero constant coefficient,
without a binary coefficient-law assumption. The inspected custom import
closure contains 54 modules. This source has **not** been imported, replayed
with this repository's pinned toolchain, or used in a proof here.
Its binary probability applications would still require an independent
adaptation to the general positive interval laws, and the cyclotomic
anti-concentration step remains separate.

No external formalization with an unproved theorem, `sorry`, or a custom
probability axiom is used to fill these steps. The conditional bounded-alphabet
results in `AlphabetMain.lean` retain their stated `FourPrimeEstimate`
hypothesis.

## 11. Source and validation map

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
| `RandomReciprocalRecurrence` | Proper numerator reconstruction from linear recurrences |
| `RandomCharacterNumerator` | Quotient-character bijection and every reciprocal coefficient |
| `RandomDivisorNumerators` | Actual discrepancy reindexed by nonzero numerator tuples |
| `RandomReducedFractions` | Canonical monic gcd decomposition and series cancellation |
| `RandomReducedFractionsSum` | Exact reduced-degree sum with multiplier cardinalities |
| `RandomReducedFractionsJoint` | Finite-family gcd equivalence and regrouping |
| `RandomReducedFractionsNonzero` | Exact zero-tuple deletion |
| `RandomReducedFractionsUnits` | Nonzero constants retained through reduction |
| `RandomJointMixing` | Uniform CRT mixing for actual simultaneous congruences |
| `RandomAveragedDiscrepancy` | Maximal remainder discrepancy and exact-degree averaging |
| `RandomAveragedUnits` | Denominator constants restricted to nonzero values |
| `RandomBoundedDiscrepancy` | Complete bounded-degree Δ-to-Farey reduction |
| `RandomBoundedMixing` | Unconditional actual Δ bound for every n and m |
| `RandomFareyMixing` | Nontrivial reduced characters and block contraction |
| `RandomFareyAverageMixing` | Normalized small-degree Farey average estimates |
| `RandomFourPrimeDiscrepancy` | Sorting and the four-prime bound for every degree vector |
| `RandomFourPrimeBoundedDiscrepancy` | Three-term estimate for actual averaged discrepancy |
| `RandomDiscrepancyLimit` | Actual discrepancy tends to zero at each fixed degree cutoff |
| `RandomRapidDiscrepancy` | Every polynomial decay rate through half the degree, including uniform K/n^k bounds |
| `RandomLinearDiscrepancy` | Every polynomial decay rate through floor(n/2)+floor(n/2000) |
| `RandomCertifiedDiscrepancy` | Certified positive laws from 26 letters and uniform laws from 35 letters |
| `AlphabetProbabilityEndpoint` | Computable constant-2 lower endpoint over every number field |
| `RandomSublinearDiscrepancy` | Cutoff monotonicity and every real sublinear excess |
| `RandomPrimePolynomial` | Exact finite-field prime count upper bound |
| `RandomBonferroni` | Weighted finite Bonferroni inequalities |
| `RandomBrun` | Bernoulli comparison and the finite upper-bound sieve |
| `RandomDiscrepancyFamily` | Injective divisor families embedded in actual Δ |
| `RandomDivisorProducts` | Coprime tuple products, degree bounds, and injectivity |
| `RandomBrunEuler` | Explicit exponential and Euler bounds for Brun truncation |
| `RandomDivisorSieve` | Actual joint divisor-event Brun bound |
| `RandomPolynomialBrun` | Actual Euler-form residual avoidance bound |
| `RandomPolynomialEuler` | Unique-factorization encoding in a finite exponent box |
| `RandomPolynomialEulerBound` | Euler product at most 1/(m+1) |
| `RandomUnitPrimeEuler` | Omission of X and Euler product at most 2/(m+1) |
| `RandomPrimeAtoms` | Coprime prime atoms in individual reduction coordinates |
| `RandomSmallPrimeSieve` | Explicit simultaneous residual-prime avoidance |
| `RandomPrimeHarmonic` | Harmonic and logarithmic reciprocal-prime bounds |
| `RandomLogPrimeSieve` | Logarithmic-order actual small-prime sieve |
| `RandomFactorMoments` | Distinct-factor binomial moments with one Δ error |
| `RandomElementaryFactorial` | Sharp factorial bound for elementary symmetric moments |
| `RandomFactorCountTail` | Binomial and geometric upper tails near the model mean |
| `RandomRationalFactors` | A common small monic integral factor and all reductions |
| `RandomRationalFactorEvents` | Actual rational reducibility to common-degree union bounds |
| `RandomXAdic` | Exact prefix-zero law and one strict rate for every prime |
| `RandomFactorXReduction` | Zero-root removal and shifted unit-factor-degree events |
| `RandomIidBridge` | Exact finite cylinder mass and reversal invariance |
| `RandomMonicRowBridge` | Actual Taylor reversal and iid reducibility bounds |
| `RandomRoughPolynomial` | Actual O(n^-2) four-field roughness bound and certified laws |

All sixty-one modules in this map compile with the repository's pinned
Lean toolchain. The previous thirty-five-module layer had separate
transitive audits for its Fourier, Farey, averaging, asymptotic, and
certified-law endpoints. The new finite-sieve, factor-moment, iid, and
roughness layer has a thirty-target transitive axiom audit. The
rational-factor and X-adic bridge has a separate nine-target audit.
The accepted dependencies are only `propext`, `Classical.choice`, and
`Quot.sound`. No new source contains `sorry`, `admit`, a custom axiom
declaration, or `native_decide`. See [VALIDATION.md](VALIDATION.md) for the
assembled repository build and complete declaration audit.
