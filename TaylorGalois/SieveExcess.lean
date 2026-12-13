import TaylorGalois.SieveEscape
import TaylorGalois.ExtremalEscape

/-!
# Comparison with the binomial exceptional set

After removal of the degrees of the comparison field, all remaining
exceptions escape the bounded square classes. Thus the excess count,
divided by the square root of the cutoff, tends to zero uniformly in
the triangular array.
-/

namespace TaylorGalois.Extremal
open Filter Topology Sieve Reciprocal

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
  {a : ℤ} {b : ℕ} {C : ℝ}

theorem excess_uniform (hp : NearbyPrimes) (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Admissible C u →
      rate (excess F E a b u) x < ε := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  have ha' : a ≠ 0 := fun hz => PrimeSupply.nonintegral ha hb (hz.symm ▸ dvd_zero _)
  exact escape_rate_uniform hT ha' (by omega) (odd_supply ha hb ⌊C⌋₊)
    (eventual_escape F E hp he ha hb hC)

theorem excess_little_o (hp : NearbyPrimes) (he : ComparisonField F E a b)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (u : ℕ → ℕ → ℚ) (hu : Admissible C u) :
    Tendsto (rate (excess F E a b u)) atTop (𝓝 0) :=
  rate_of_uniform (excess_uniform F E hp he ha hb hC) u hu

end TaylorGalois.Extremal
