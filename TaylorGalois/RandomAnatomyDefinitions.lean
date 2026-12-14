import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Elementary definitions for random partition anatomy

These definitions carry no probability or prime-asymptotic imports.
Deterministic partition and permutation arguments can therefore reuse
the exact cutoffs without importing their analytic probability bounds.
-/

noncomputable section
namespace TaylorGalois.RandomPolynomial

def hasLargePrimeDivisor (y : ℝ) (k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ p ∣ k

def smallPartCutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/2 : ℝ)/3⌋₊

end TaylorGalois.RandomPolynomial
