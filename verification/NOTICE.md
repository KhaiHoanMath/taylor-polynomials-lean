# Source acknowledgements

The interval proof in [Primes.lean](../TaylorGalois/Primes.lean) uses and modifies the argument in [Mathlib.NumberTheory.Bertrand](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean), by Patrick Stevens and Bolton Bailey. The original copyright is held by Patrick Stevens, 2020. Those portions are covered by the [Apache License 2.0](Apache-2.0.txt). We modify the small-prime count, allow more exceptions above the midpoint and check new finite intervals.

The discriminant proof in [GaloisSign.lean](../TaylorGalois/GaloisSign.lean) adapts [Khai-Hoan Nguyen-Dang’s Laguerre formalization](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/blob/c363daf4b1200772b7f1cc3b0663be3fdde23c89/Laguerre/GaloisSign.lean) to an arbitrary nonzero leading coefficient.

The mathematical reference for the section numbers and finite data is Khai-Hoan Nguyen-Dang, *Galois groups of Taylor polynomials: prescriptions and arithmetic families*, manuscript dated 24 October 2026 and revised 13 December 2026.

## Additional mathlib adaptations

[SekiLucas](../TaylorGalois/SekiLucas.lean) adapts the order criterion from Mathlib.NumberTheory.LucasPrimality, copyright 2020 Bolton Bailey. It checks explicit modular exponentiation certificates.

[MarksLatticeCone](../TaylorGalois/MarksLatticeCone.lean) uses portions of Mathlib.Algebra.Module.ZLattice.Covolume, copyright 2024 Xavier Roblot. [MarksLatticeMixed](../TaylorGalois/MarksLatticeMixed.lean) and [PrimeSupplyClasses](../TaylorGalois/PrimeSupplyClasses.lean) adapt the ideal-class counting identities from Mathlib.NumberTheory.NumberField.Ideal.Asymptotics, copyright 2025 Xavier Roblot. The adaptations carry quantitative errors through the lattice and ideal counts.

[TauberianWienerIkehara](../TaylorGalois/TauberianWienerIkehara.lean) is a backport of Mathlib.NumberTheory.LSeries.WienerIkehara, copyright 2026 The PrimeNumberTheoremAnd contributors. [TauberianCompact](../TaylorGalois/TauberianCompact.lean) is a backport of Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport, copyright 2026 Terence Tao. [TauberianAux](../TaylorGalois/TauberianAux.lean) includes the supporting lemmas needed for the pinned Lean and mathlib versions. The source headers record the contributors, source paths, and Git blob identifiers.

The adapted mathlib sources retain their notices and are distributed under the [Apache License 2.0](Apache-2.0.txt).


## Mathematical inputs kept as hypotheses

[AlphabetMain](../TaylorGalois/AlphabetMain.lean) states the one-degree random-polynomial estimate of L. Bary-Soroker, D. Koukoulopoulos and G. Kozma, *Irreducibility of random polynomials: general measures*, Invent. Math. **233** (2023), 1041–1120, [arXiv:2007.14567](https://arxiv.org/abs/2007.14567), Theorem 8 and (2.9), as the explicit hypothesis `FourPrimeEstimate`. The Fourier verification and the deductions from that input are formalized; the input theorem itself is not yet proved in this project.

[ExtremalLog](../TaylorGalois/ExtremalLog.lean) states uniform prime supply for logarithmically growing moduli as `PolylogPrimes` and deduces it from the explicitly stated hypothesis `UniformPNT`. These are propositions supplied as theorem arguments. Neither is introduced as an axiom. The unconditional qualitative comparisons use only the project's proved prime number theorem in fixed progressions.
