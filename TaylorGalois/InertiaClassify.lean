import TaylorGalois.InertiaSupply
import TaylorGalois.PrimeSupplyOddThree
import TaylorGalois.PrimeSupplySmall

/-!
# Uniform prime witnesses for rational sections

The block test is the only remaining input here. For denominator
three, the long and short intervals control complementary parities.
For four through six we distinguish factors divisible by two or
three from factors coprime to six.
-/

open TaylorGalois.Reciprocal TaylorGalois.Inertia TaylorGalois.Primes

namespace TaylorGalois.PrimeSupply

variable {a : ℤ} {b C n : ℕ}

theorem indices_three (h : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n) : Indices a 3 C n := by
  apply indices_of_block h (by decide) hn
  intro m r hm hmr he
  have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
  have hr : n/r ≤ n.sqrt := by
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  by_cases h2 : 2 ∣ m
  · exact Third.avoid_even h hn h2 hr (odd_witnesses_three_bound h hn)
  exact Third.avoid_odd h hn (by omega) (Nat.odd_iff.mpr (by omega)) hs hr
    (window_three (by unfold bound at hn; omega))

/-- The two numerical tests at the uniform integral cutoff. -/
theorem indices_all (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n) :
    Indices a b C n := by
  by_cases h2 : b = 2
  · subst b
    exact indices_two h hn
  by_cases h3 : b = 3
  · subst b
    exact indices_three h hn
  by_cases h7 : 7 ≤ b
  · exact indices_large h h7 hn
  apply indices_mid h (by omega) (by omega) hn
  intro m r hd hr
  rcases hd with hd|hd
  · exact avoid_two_block h (by omega) (by omega) hn hd hr
  exact avoid_three_block h (by omega) (by omega) hn hd hr

end TaylorGalois.PrimeSupply
