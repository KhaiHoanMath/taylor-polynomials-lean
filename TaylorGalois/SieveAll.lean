import TaylorGalois.SieveWindow
import TaylorGalois.PrimeSupplyOdd
import TaylorGalois.PrimeSupplyOddTwo
import TaylorGalois.PrimeSupplyOddThree
import TaylorGalois.PrimeSupplySmall

/-!
# Prime tests at odd indices for every denominator
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Filter

theorem odd_supply {a : ℤ} {b : ℕ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (C : ℕ) :
    OddSupply a b C := by
  by_cases h₂ : b = 2
  · subst b
    exact odd_witnesses_two h C
  by_cases h₃ : b = 3
  · subst b
    unfold OddSupply
    filter_upwards [odd_witnesses_three h C] with n hn
    obtain ⟨S,hS,hw⟩ := hn
    exact ⟨S,hS,fun p hp => (hw p hp).2⟩
  by_cases h₇ : 7 ≤ b
  · exact eventually_odd_witnesses_large h h₇ C
  unfold OddSupply
  filter_upwards [eventually_ge_atTop (bound a b C)] with n hn
  exact odd_witnesses_small h (by omega) (by omega) hn

end TaylorGalois.Reciprocal
