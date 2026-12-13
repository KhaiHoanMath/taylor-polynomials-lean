import TaylorGalois.UniformAP
import TaylorGalois.LogSaving
import TaylorGalois.ExtremalConclusions

/-!
# Unconditional arbitrary logarithmic savings

The proved uniform progression theorem discharges the analytic prime-supply
hypotheses in the extremal comparison and in the polylogarithm remainder.
The constants are chosen before the cutoff and, for reciprocal arrays,
before the complete admissible multiplier array.
-/

namespace TaylorGalois.Extremal
open Filter Binomial.CountField

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    {a : ℤ} {b : ℕ} {C : ℝ}

theorem comparison_log_unconditional (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
      (count (excess F E a b u) ⌊X⌋₊ : ℝ) ≤ c * √X / (1 + Real.log X)^B :=
  comparison_log F E (polylogPrimes hb C) he ha hb hC B

theorem same_field_log_unconditional
    (hs : (¬∃ L : IntermediateField ℚ F, Module.finrank ℚ L = 2) ∨
      b ∉ ({2,3,4,6,10,12} : Finset ℕ))
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (B : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
      (count (excess F F a b u) ⌊X⌋₊ : ℝ) ≤ c * √X / (1 + Real.log X)^B := by
  have he : ComparisonField F F a b := hs.elim
    (comparison_of_no_quadratic F a b) (comparison_of_ordinary F a)
  exact comparison_log_unconditional F F he ha hb hC B

/-- One comparison extension works simultaneously for every logarithmic
saving exponent. Its relative degree is at most two. -/
theorem comparison_log_at_most_quadratic
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    ∃ L : IntermediateField F (AlgebraicClosure F), NumberField L ∧
      Module.finrank F L ≤ 2 ∧ ∀ B : ℝ,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
        (count (excess F L a b u) ⌊X⌋₊ : ℝ) ≤ c * √X / (1 + Real.log X)^B := by
  obtain ⟨L,hL,hdeg,he⟩ := exists_comparison_extension F a b
  let : NumberField L := hL
  exact ⟨L,hL,hdeg,fun B => comparison_log_unconditional F L he ha hb hC B⟩

end TaylorGalois.Extremal

namespace TaylorGalois.Polylog
open Filter Binomial.CountField

variable (F : Type*) [Field F] [NumberField F] {c : ℚ} {k : ℕ}

/-- Every positive weight has an arbitrary logarithmic saving after
removing the specified twisted-square family in weight one. -/
theorem residual_log_unconditional (hc : c ≠ 0) (hk : 0 < k) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (count (Residual F c k) ⌊X⌋₊ : ℝ) ≤ C * √X / (1 + Real.log X)^B :=
  residual_log F (Extremal.polylogPrimes (by decide) 0) hc hk B

/-- In every weight at least two the full exceptional set satisfies
the arbitrary logarithmic saving, including odd weights. -/
theorem higher_log_unconditional (hc : c ≠ 0) (hk : 2 ≤ k) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (count (Exceptional F c k) ⌊X⌋₊ : ℝ) ≤ C * √X / (1 + Real.log X)^B :=
  higher_log F (Extremal.polylogPrimes (by decide) 0) hc hk B

end TaylorGalois.Polylog
