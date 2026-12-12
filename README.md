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
| C | [`Binomial.CountField.theoremC`](TaylorGalois/InertiaMain.lean) | Binomial Galois classification, $c_{s,F}\sqrt X+O(1)$ exceptional count, positivity and vanishing criteria and frequency triple |
| D | [`Central.theorem_D`](TaylorGalois/MarksNatural.lean) | Central-binomial groups in every positive degree, the number-field statement, and the irreducible-reduction criterion with relative natural density $1/n$ |
| E | [`Catalan.theorem_E`](TaylorGalois/CatFrobMain.lean) | Symmetric groups for Catalan sections over the rationals and over number fields at the ramification cutoff, and the frequency triple |

## Reading the statements

The groups act on the roots in a splitting field or an algebraic closure. The symbol $\top$ denotes the full permutation group. Alternating containment and exact equality are separate conclusions. The [threshold module](TaylorGalois/PrimeSupplyThreshold.lean) uses the least positive bound above which every rational prime is unramified, so $R_{\mathbb Q}=1$.

* **A.** The construction realizes each required transposition independently. [PrescribeFrequency](TaylorGalois/PrescribeFrequency.lean) derives the frequency consequences after base change.
* **B.** [Cubic amplification](TaylorGalois/SieveAmplify.lean) yields the stronger bound $O(\sqrt X(1+\log X)^3)$. The constant is independent of all multiplier choices, even when they change with the degree.
* **C.** The [finite formula](TaylorGalois/CountFieldFormula.lean) and [certified rational evaluator](TaylorGalois/CountFieldCompute.lean) use the signed squarefree classes of the field as input.
* **D.** The [group calculation](TaylorGalois/InertiaAll.lean) covers the full degree range. In nonexceptional degrees the density proof uses [fixed-coset counts](TaylorGalois/MarksField.lean) and a [prime ideal theorem](TaylorGalois/TauberianPrimeIdeal.lean). The [Dirichlet density](TaylorGalois/MarksDirichlet.lean) is also proved.
* **E.** [Catalan irreducibility](TaylorGalois/Seki.lean) and the [large-block exclusion](TaylorGalois/CatTraceGlobal.lean) are both proved in the project.

The scope is the five main theorem statements. The verification also covers selected corollaries and supporting results. The separate computability assertion following Theorem A and several later examples are outside this scope.

## Reproducing the checks

The project pins Lean 4.33.1 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With Git, elan and Python 3.10 or later installed, run

```bash
git clone https://github.com/KhaiHoanMath/taylor-polynomials-lean.git
cd taylor-polynomials-lean
lake exe cache get
lake build
lake env lean verification/Audit.lean
lake env lean verification/Statements.lean
python3 verification/check_tables.py
```

[GitHub Actions](.github/workflows/lean.yml) downloads the cache for the imported mathlib modules. The [audit](verification/Audit.lean) checks the transitive axioms of all declarations originating in the project modules, including private and generated declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of conditional results are visible in their types. The [Python checks](verification/check_tables.py) are independent of the Lean proofs and use only the standard library.

## Related developments

The project follows the author's [binomial power sums](https://github.com/KhaiHoanMath/binomial-power-sums), [generalized Laguerre](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials), and [Jacobi](https://github.com/KhaiHoanMath/arithmetic-of-jacobi-polynomials) repositories. See [source acknowledgements](verification/NOTICE.md) for the adapted proofs.
