# Galois groups of Taylor polynomials

[![Lean](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)

Lean 4 proofs of **Theorems A–E** of Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families* (24 October 2026).

The [proof guide](verification/REVIEW.md) explains how the formal arguments fit together and where they differ from the paper. The [statement audit](verification/Statements.lean) exposes the hypotheses, the definitions of the conclusions and the axiom dependencies.

## Main results

All five declarations are in the `TaylorGalois` namespace. Each link opens the module containing the assembled proof.

| Theorem | Lean declaration | Conclusion |
| --- | --- | --- |
| A | [`Prescription.theorem_A`](TaylorGalois/PrescribeMain.lean) | Prescribed symmetric and pointed groups, negative simple zeros, order zero, full symmetric groups of proper segments, total reality and joint linear disjointness |
| B | [`Reciprocal.theorem_B`](TaylorGalois/SieveMain.lean) | Irreducibility and alternating containment at the explicit threshold, symmetry in odd degree, uniform exceptional count and limiting frequencies |
| C | [`Binomial.CountField.theorem_C`](TaylorGalois/BinomialMain.lean) | Binomial Galois classification, $c_{s,F}\sqrt X+O(1)$ exceptional count, positivity and vanishing criteria and frequency triple |
| D | [`Central.theorem_D`](TaylorGalois/MarksNatural.lean) | Central-binomial groups in every positive degree, the number-field statement, and the irreducible-reduction criterion with relative natural density $1/n$ |
| E | [`Catalan.theorem_E`](TaylorGalois/CatFrobMain.lean) | Symmetric groups for Catalan sections over the rationals and over number fields at the ramification cutoff, and the frequency triple |

## Reading the statements

The groups act on the roots in a splitting field or an algebraic closure. [Letters](TaylorGalois/Letters.lean) transports each action to `Fin n`, including the point stabilizer in A. The symbol $\top$ denotes the full permutation group. Alternating containment and exact equality are separate conclusions. The [threshold module](TaylorGalois/PrimeSupplyThreshold.lean) uses the least positive bound above which every rational prime is unramified, so $R_{\mathbb Q}=1$.

* **A.** The construction realizes each required transposition independently. The [effective construction](TaylorGalois/EffectiveMain.lean) produces exact rational coefficients and certifies uniform approximation on closed disks. [PrescribeFrequency](TaylorGalois/PrescribeFrequency.lean) derives the frequency consequences after base change.
* **B.** [Cubic amplification](TaylorGalois/SieveAmplify.lean) yields the stronger bound $O(\sqrt X(1+\log X)^3)$. The constant is independent of all multiplier choices, even when they change with the degree. The [half-integral proposition](TaylorGalois/InertiaHalfUniform.lean) gives the sharper cutoff for $s=1/2$.
* **C.** The [coefficient identity](TaylorGalois/BinomialSeries.lean) identifies the sections of $(1-X)^{-s}$. From a multiplication table of an integral basis, [the evaluator](TaylorGalois/CountFieldEnumerate.lean) computes the signed square classes and approximates $c_{s,F}$ with certified error. [A separate test](TaylorGalois/CountFieldDecision.lean) decides eventual symmetry exactly.
* **D.** The [group calculation](TaylorGalois/InertiaAll.lean) covers the full degree range. In nonexceptional degrees the density proof uses [fixed-coset counts](TaylorGalois/MarksField.lean) and a [prime ideal theorem](TaylorGalois/TauberianPrimeIdeal.lean). The [Dirichlet density](TaylorGalois/MarksDirichlet.lean) is also proved.
* **E.** [Catalan irreducibility](TaylorGalois/Seki.lean) and the [large-block exclusion](TaylorGalois/CatTraceGlobal.lean) are both proved in the project.

The verification covers the five main theorem statements and selected further results. The [proof guide](verification/REVIEW.md) gives the scope of the effective constructions. Some later examples and applications in the paper remain outside the formalization.

## Executable results

* [`coefficientsQ`](TaylorGalois/PrescribeEffective.lean) takes a Boolean membership program and a rational approximation program for the positive bounds. A proof certifies the input. The search terminates, but the enumeration in degrees above two can be prohibitively slow.
* [`approximateDisk`](TaylorGalois/EffectiveMain.lean) returns a rational polynomial within $2^{-k}$ of the entire function throughout the closed disk of rational radius $R$.
* [`effective_interval`](TaylorGalois/EffectiveFrequency.lean) realizes the exact frequency cluster set $\{(t,0,1-t):\alpha\le t\le\beta\}$ from two rational sequences converging to the endpoints.
* [`evaluate`](TaylorGalois/CountFieldEnumerate.lean) returns a rational lower approximation with error at most $1/(N+1)$. [`vanishes`](TaylorGalois/CountFieldDecision.lean) uses the finite congruences to detect a zero constant.

The [executable examples](verification/Examples.lean) include a certificate over $\mathbb Q(\sqrt2)$, two deliberately invalid inputs, and sample multiplication tables.

## Reproducing the checks

The project pins Lean 4.33.1 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With Git, elan and Python 3.10 or later installed, run

```bash
git clone https://github.com/KhaiHoanMath/taylor-polynomials-lean.git
cd taylor-polynomials-lean
lake exe cache get
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
lake env lean verification/Examples.lean
python3 verification/check_tables.py
```

[GitHub Actions](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules. The [audit](verification/Audit.lean) checks the transitive axioms of all declarations originating in the project modules, including private and generated declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of conditional results are visible in their types. The [Python checks](verification/check_tables.py) are independent of the Lean proofs and use only the standard library.

## Related developments

The project follows the author's [binomial power sums](https://github.com/KhaiHoanMath/binomial-power-sums), [generalized Laguerre](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials), and [Jacobi](https://github.com/KhaiHoanMath/arithmetic-of-jacobi-polynomials) repositories. See [source acknowledgements](verification/NOTICE.md) for the adapted proofs.
