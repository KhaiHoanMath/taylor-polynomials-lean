# Galois groups of Taylor polynomials

[![Lean](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/KhaiHoanMath/taylor-polynomials-lean/actions/workflows/lean.yml)

A **partial Lean 4 formalization** of Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, manuscript of 24 October 2026. Theorem and section labels refer to that version. Some proofs use alternative arguments with different ranges or conclusions. The full Theorems A–E remain open in this formalization.

Start with [the selected Lean statements](verification/Statements.lean) for the exact hypotheses, [the mathematical review](verification/REVIEW.md) for the comparison with the manuscript, and [the import list](TaylorGalois.lean) for the complete development.

## Central-binomial sections

For $C_n(X)=\sum_{j=0}^n\binom{2j}{j}X^j$, write $G_n$ for the permutation group of its roots over $\mathbb Q$. In Lean, [`Central.image`](TaylorGalois/CentralSign.lean) is the range of the action of the Galois group on the root set in the splitting field. The following statements concern this actual image.

| Statement | Lean entry point |
| --- | --- |
| $C_n$ is irreducible for every $n\ge 1$. The number field result assumes that all primes $p>n$ are unramified. | [`central_irreducible`](TaylorGalois/BinomialIrreducible.lean), [`central_irreducible_field`](TaylorGalois/BinomialNumberField.lean) |
| For every $n\ge 2$, $G_n\le A_n$ iff $n=2r(r+1)$ for some integer $r\ge1$. | [`sign_iff`](TaylorGalois/CentralSign.lean) |
| $G_n=A_n$ in the exceptional case and $G_n=S_n$ otherwise, for every $1\le n\le 10^7$. | [**Full range**](TaylorGalois/CentralRange.lean), [degrees 1–3](TaylorGalois/CentralSmall.lean), [4](TaylorGalois/CentralFour.lean), [5](TaylorGalois/CentralFive.lean), [6 and 10](TaylorGalois/FrobGroups.lean), [7](TaylorGalois/CentralSeven.lean), [8–9](TaylorGalois/CentralGroups.lean), [`consecutive`](TaylorGalois/ShiftedGroups.lean) |
| For every $n=2r(r+1)$ with $r\ge1$, the monic reversal $X^nC_n(1/X)$ is irreducible over $\mathbb Q$ and reducible modulo **every** prime. | [`exceptional_reciprocal`](TaylorGalois/CentralReduction.lean) |
| For $3\le n\le X$ the number of trivial signs is $\lfloor(\sqrt{2X+1}-1)/2\rfloor$ for every natural $X$. The same count holds for equality with $A_n$ when $X\le10^7$. | [`count_sign`](TaylorGalois/CentralSign.lean), [`count_alternating`](TaylorGalois/ShiftedGroups.lean) |

Over a number field $F$, the [group formula](TaylorGalois/CentralField.lean) is $A_n$ if $n$ is even and $(-1)^{n/2}(2n+1)$ is a square in $F$, and $S_n$ otherwise. There are two proven ranges.

* With all rational primes $p>n$ unramified in $F$, [`unramified_classification`](TaylorGalois/UnramifiedSmall.lean) covers $1$–$5$, $7$–$9$, $14$–$21$ and $26$–$10^7$. This is the manuscript's ramification hypothesis, with no bound on the field degree. The [relative argument](TaylorGalois/UnramifiedGroups.lean) also proves alternating containment for general half-integral reciprocal rows with unit weights on the prime-pair intervals.
* With $[F:\mathbb Q]<n$, [`certified_field`](TaylorGalois/CentralRange.lean) covers $5\le n\le10^7$. Only the odd degrees require every prime $p>n$ to be unramified. The [general base change theorem](TaylorGalois/BaseChange.lean) proves that alternating containment persists for any separable rational polynomial of degree at least five exceeding $[F:\mathbb Q]$.

The combined rational result is [`Central.certified`](TaylorGalois/CentralRange.lean). The exact classification also applies whenever there is a prime $j$ with $2j+1$ prime and $j+3\le n<2j$. The proof uses [ramification](TaylorGalois/NewtonOrder.lean) and [Jordan's prime-cycle theorem](TaylorGalois/PermutationJordan.lean). Only finitely many [prime pairs](TaylorGalois/PrimeWindows.lean) are needed for the stated interval. Seven small degrees use [integer translations](TaylorGalois/ShiftedCertificate.lean). Degrees six and ten use [Frobenius](TaylorGalois/FrobBridge.lean) at 5 and 29. No conjecture about the distribution of prime pairs enters the proof.

## Coverage of the manuscript

| Part | Proved here | Remaining steps |
| --- | --- | --- |
| A, §2 | [Prescribed irreducibility](TaylorGalois/Prescription.lean) and [transitivity](TaylorGalois/Transitivity.lean), negative integer roots at the other indices, strict Hutchinson inequalities, [entire functions and shifts](TaylorGalois/EntirePrescription.lean), [total reality](TaylorGalois/Realization.lean), [simultaneous Morse conditions](TaylorGalois/HutchinsonStage.lean) | The prescribed symmetric groups, uniqueness and irreducible complement of the distinguished root, simultaneous Hilbert specialization, joint linear disjointness and effective selection |
| §3 | [Factor degrees](TaylorGalois/Reciprocal.lean), ramification divisibility, [Marggraff](TaylorGalois/PermutationMarggraff.lean), Jordan, [order recognition](TaylorGalois/PermutationRecognition.lean) and block arguments | The general [two-cycle criterion](TaylorGalois/Permutation.lean) takes classification data as a hypothesis. A general local inertia construction and Frobenius realization are missing. |
| B, §4 | [Interval criteria over number fields](TaylorGalois/ReciprocalInterval.lean), all-degree [half rows](TaylorGalois/ReciprocalNumberField.lean), [arithmetic witnesses](TaylorGalois/WitnessGroups.lean), [finite character bound](TaylorGalois/ReciprocalCharacters.lean) | Uniform analytic prime estimates, general local discriminant tests, alternating containment for every large degree and the character second moment |
| C, §4.6 | [Binomial discriminants](TaylorGalois/BinomialDiscriminant.lean), [affine transfer](TaylorGalois/BinomialGalois.lean), even-degree classification under alternating containment, [square-class counts](TaylorGalois/BinomialCount.lean) | Uniform eventual classification, the full number field asymptotic and its leading constant |
| D, §4.7 | See the exact statements above. Both [degree-six finite-field factorizations](TaylorGalois/BinomialSix.lean) are checked. | Unrestricted tail, degrees 6, 10–13 and 22–25 over fields of unrestricted degree, existence and density of irreducible reductions in nonexceptional degrees |
| E, §5 | [Root bound](TaylorGalois/CatalanBounds.lean), [squarefree residual factor](TaylorGalois/CatalanReduction.lean), [exclusion of two blocks](TaylorGalois/CatalanGalois.lean), [prime packets](TaylorGalois/CatalanPackets.lean), [conditional group criterion](TaylorGalois/PermutationCatalan.lean), [small degrees](TaylorGalois/CatalanSmall.lean) | Seki's general irreducibility theorem, local cycles, large-degree prime estimates, other finite Galois groups and number field transfer |
| §§6–7 | [The period-two rational family](TaylorGalois/FrequencyPeriod.lean), [two means](TaylorGalois/TwoMeans.lean) using group orders, [cluster sets](TaylorGalois/Frequency.lean), [transfer results](TaylorGalois/FrequencyTransfer.lean) | Other arithmetic families, the modular version of the criterion, and consequences requiring the full prescription theorem |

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
