import TaylorGalois.FactorialShiftGaloisThreeQuarters
import TaylorGalois.FactorialShiftDiscriminantScaling

/-! # Exact examples for the shifted-discriminant continuation

These examples instantiate the theorems for actual normalized rational
polynomials. Small finite-field nonsquareness checks use ordinary `decide`.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Filter Topology Frequency

-- The unramified factor has degree zero here.
example : ¬ IsSquare (((shiftedExpIntegral 2 5).map (Int.castRingHom ℚ)).discr) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact shifted_integral_discr_nonsquare_of_prime (p:=7) (r:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- A nonconstant unramified factor and a different even shift.
example : ¬ IsSquare (((shiftedExpIntegral 4 29).map (Int.castRingHom ℚ)).discr) := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact shifted_integral_discr_nonsquare_of_prime (p:=31) (r:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- The remaining congruence class also has effective local certificates.
example : ¬ IsSquare (((shiftedExpIntegral 2 4).map (Int.castRingHom ℚ)).discr) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have H := shifted_integral_square_discr_zero_mod_four_test (p:=5) (r:=1)
    (by decide : 0<2) (by decide : Even 2) (by decide) (by decide)
    (by decide) (by decide : 4%4=0) h
  exact (by decide : ¬ IsSquare ((2:ZMod 5)*(Nat.factorial 1:ZMod 5))) H

example : ∀ᶠ n : ℕ in atTop, n%4≠0 → Irreducible (shiftedExpSection 2 n) →
    Means.symmetric (shiftedExpSection 2 n) :=
  shifted_eventually_symmetric_of_nonzero_mod_four (by decide : 0<2)

example : Tendsto (triple (Means.S (fun k => shiftedExpSection 2 (4*k+1)))
    (Means.A (fun k => shiftedExpSection 2 (4*k+1)))
    (Means.O (fun k => shiftedExpSection 2 (4*k+1)))) atTop (𝓝 (1,0,0)) :=
  shifted_nonzero_mod_four_subsequence_frequencies (by decide : 0<2) (by decide)

example : ∀ᶠ n : ℕ in atTop, n%4=1 →
    ¬ IsSquare (shiftedExpSection 2 n).discr :=
  shifted_eventually_discr_nonsquare_one_mod_four (by decide : 0<2) (by decide)

end TaylorGalois.Mittag
