import TaylorGalois.WindowThreeIntervals
import TaylorGalois.PrimeSupplyRows

/-!
# Odd witness indices for denominator three

For even a choose the prime itself as the denominator a+3j. For odd a use
twice a prime in the opposite nonzero residue class. These choices make j
odd in the long and short windows respectively.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal Filter Primes

theorem odd_witnesses_three_bound {a : ℤ} {n C : ℕ} (h : a.natAbs.Coprime 3)
    (hbound : bound a 3 C ≤ n) :
    ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p ≤ 3*n ∧ n+C < p ∧ ∃ j : ℕ, Witness a 3 n p j ∧ Odd j := by
  have hnd := nonintegral h (by decide)
  unfold bound at hbound
  have hn : 2^80 ≤ n := by omega
  by_cases h₂ : (2:ℤ) ∣ a
  · let r := (a%3).toNat
    have hr : r = 1 ∨ r = 2 := by unfold r; omega
    refine ⟨_, (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n/1024 ≤ 85*n/100 by omega)).trans_lt (window_three hn r hr), ?_⟩
    intro p hp
    obtain ⟨hi,hpr,hres⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hp₁ := hpr.eq_two_or_odd.resolve_left (by omega)
    let j := ((p:ℤ)-a).toNat/3
    have he : (p:ℤ) = a + 3*j := by unfold j r at *; omega
    refine ⟨by omega,by omega,j,⟨hpr,by omega,?_,by omega,by omega,1,?_,by push_cast; omega⟩,
      Nat.odd_iff.mpr (by omega)⟩
    · rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    · rw [Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega)
  · let r := ((2*a)%3).toNat
    have hr : r = 1 ∨ r = 2 := by unfold r; omega
    refine ⟨_, window_three_short hn r hr, ?_⟩
    intro p hp
    obtain ⟨hi,hpr,hres⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    let j := (2*(p:ℤ)-a).toNat/3
    have he : 2*(p:ℤ) = a + 3*j := by unfold j r at *; omega
    refine ⟨by omega,by omega,j,⟨hpr,by omega,?_,by omega,by omega,2,?_,by push_cast; omega⟩,
      Nat.odd_iff.mpr (by omega)⟩
    · rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    · rw [Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega)

/-- An extra margin above the degree for the square-class sieve. -/
theorem odd_witnesses_three {a : ℤ} (h : a.natAbs.Coprime 3) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p ≤ 3*n ∧ n+C+n/200 < p ∧ ∃ j : ℕ, Witness a 3 n p j ∧ Odd j := by
  filter_upwards [eventually_ge_atTop (bound a 3 (2*C))] with n hn
  have hl : bound a 3 (C+n/200) ≤ n := by unfold bound at *; omega
  simpa only [Nat.add_assoc] using odd_witnesses_three_bound h hl

end TaylorGalois.PrimeSupply
