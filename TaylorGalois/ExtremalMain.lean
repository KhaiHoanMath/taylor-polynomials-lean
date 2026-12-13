import TaylorGalois.ExtremalExtension
import TaylorGalois.SieveExcess
import TaylorGalois.ProgressionIntervals

/-!
# Optimal exceptional counts, Corollary 4.10

For any comparison field the excess is uniformly little-o of √X.
The exact maximum follows when the ground field serves as its own
comparison field. In particular this applies over the rationals.
-/

namespace TaylorGalois.Extremal
open Filter Topology Binomial.CountField

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    {a : ℤ} {b : ℕ} {C : ℝ}

/-- Uniform comparison without a rate of decay. -/
theorem comparison (he : ComparisonField F E a b) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
      rate (excess F E a b u) x < ε :=
  excess_uniform F E PrimeSupply.nearby_primes he ha hb hC

theorem upper_bound (he : ComparisonField F E a b) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) (u : ℕ → ℕ → ℚ) (hu : Reciprocal.Admissible C u) :
    limsup (rate (rowBad F a b u)) atTop ≤ constant E a b :=
  limsup_le F E ha hb (excess_little_o F E PrimeSupply.nearby_primes he ha hb hC u hu)

/-- The maximum, with the signed binomial array as explicit optimizer. -/
theorem extremal (he : ComparisonField F F a b) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) :
    IsGreatest (upperLimits F a b C) (constant F a b) ∧
    Reciprocal.Admissible C Binomial.multiplier ∧
    Tendsto (rate (rowBad F a b Binomial.multiplier)) atTop (𝓝 (constant F a b)) :=
  ⟨greatest_of_negligible F ha hb hC
    (excess_little_o F F PrimeSupply.nearby_primes he ha hb hC),
    multiplier_admissible hC, multiplier_limit F ha hb⟩

theorem extremal_odd (h : Odd (Module.finrank ℚ F)) (ha : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) :
    IsGreatest (upperLimits F a b C) (constant F a b) :=
  (extremal F (comparison_of_odd F a b h) ha hb hC).1

theorem extremal_rat (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    IsGreatest (upperLimits ℚ a b C) (constant ℚ a b) :=
  extremal_odd ℚ (by rw [Module.finrank_self]; exact odd_one) ha hb hC

end TaylorGalois.Extremal
