import TaylorGalois.CatFrobField
import TaylorGalois.CatalanAll
import TaylorGalois.CatFrobDegree
import TaylorGalois.PrimeSupplyThreshold

/-!
# Theorem E for Catalan Taylor polynomials

These are the original sections `P`, in ascending powers of X.
The least positive ramification bound is used with no enlargement.
-/

open Filter Topology
open scoped Classical

namespace TaylorGalois.Catalan
open Central Frequency PrimeSupply Reciprocal

variable {n : ℕ}

/-- In every positive degree the Galois group over ℚ is symmetric. -/
theorem symmetric_P (hn : 1 ≤ n) : image (P ℚ n) = ⊤ :=
  symmetric_P_of_Q ℚ hn (separable_Q_field ℚ hn) (symmetric_Q hn)

variable (F : Type*) [Field F] [NumberField F]

/-- The field result expressed directly as an unramifiedness condition. -/
theorem symmetric_P_unramified (hn : 1 ≤ n) (hu : UnramifiedAbove F n) :
    image (P F n) = ⊤ :=
  symmetric_P_of_Q F hn (separable_Q_field F hn)
    (symmetric_Q_field F hn hu (separable_Q_field ℚ hn) (symmetric_Q hn) even_prime_all)

/-- The exact cutoff from the paper, including the equality endpoint. -/
theorem symmetric_P_field (hn : ramificationBound F ≤ n) :
    image (P F n) = ⊤ := by
  obtain ⟨hl,hu⟩ := ramificationBound_spec F
  exact symmetric_P_unramified F (hl.trans hn) (fun p hp h => hu p hp (hn.trans_lt h))

theorem eventually_symmetric_P : ∀ᶠ n in atTop, image (P F n) = ⊤ := by
  filter_upwards [eventually_ge_atTop (ramificationBound F)] with n hn
  exact symmetric_P_field F hn

theorem triple_limit :
    Tendsto (triple (Means.S (P F)) (Means.A (P F)) (Means.O (P F))) atTop (𝓝 (1,0,0)) :=
  triple_limit_of_eventually_symmetric_P F (eventually_symmetric_P F)

/-- The frequency triple for the truncations of the generating function. -/
theorem triple_series :
    let s := fun n ↦ PowerSeries.trunc (n+1) (series F)
    Tendsto (triple (Means.S s) (Means.A s) (Means.O s)) atTop (𝓝 (1,0,0)) :=
  triple_series_of_eventually_symmetric F (eventually_symmetric_P F)

/-- Theorem E, combining all three assertions. -/
theorem theorem_E :
    (∀ n : ℕ, 1 ≤ n → image (P ℚ n) = ⊤) ∧
    (∀ n : ℕ, ramificationBound F ≤ n → image (P F n) = ⊤) ∧
    Tendsto (triple (Means.S (P F)) (Means.A (P F)) (Means.O (P F))) atTop (𝓝 (1,0,0)) :=
  ⟨fun _ hn => symmetric_P hn, fun _ hn => symmetric_P_field F hn, triple_limit F⟩

end TaylorGalois.Catalan
