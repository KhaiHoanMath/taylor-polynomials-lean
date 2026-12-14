import TaylorGalois.HalfCompositeGroup

/-! # Explicit composite degrees beyond the former finite half-integral range -/

namespace TaylorGalois.Binomial
open Polynomial Central PrimeSupply Primes.HalfComposite

private theorem rational_half_threshold {a : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (ha : 100*a.natAbs ≤ n) : halfThreshold ℚ a 0 ≤ n := by
  have hR : ramificationBound ℚ ≤ 1 :=
    ramificationBound_le ℚ (by decide) (Inertia.unramified_rat 1)
  rw [halfThreshold,Nat.ceil_le,max_le_iff,max_le_iff]
  exact ⟨by exact_mod_cast ha,by simp,by exact_mod_cast hR.trans hn⟩

/-- All sufficiently large powers of three have the full symmetric
group for the half-integral parameter `3/2`, at the reduced cutoff 300. -/
theorem half_three_power (k : ℕ) (hk : 300 ≤ 3^k) :
    Irreducible (B (3/2:ℚ) (3^k)) ∧ image (B (3/2:ℚ) (3^k)) = ⊤ := by
  exact half_group_prime_power ℚ (a:=3) (p:=3) (k:=k)
    (by decide) (by decide) (Or.inl (by decide))
    (rational_half_threshold (by omega) (by simpa using hk))

/-- Products of powers of three and five are covered for parameter `15/2`. -/
theorem half_fifteen_smooth (k l : ℕ) (hkl : 1500 ≤ 3^k*5^l) :
    Irreducible (B (15/2:ℚ) (3^k*5^l)) ∧ image (B (15/2:ℚ) (3^k*5^l)) = ⊤ := by
  apply half_group_of_supported_small_primes ℚ (a:=15) (by decide)
    (rational_half_threshold (by omega) (by simpa using hkl))
  intro q hq hqn _
  rcases hq.dvd_mul.mp hqn with h | h
  · exact (hq.dvd_of_dvd_pow h).trans (by decide : 3 ∣ (15:ℤ).natAbs)
  · exact (hq.dvd_of_dvd_pow h).trans (by decide : 5 ∣ (15:ℤ).natAbs)

/-- A rough composite degree beyond four billion, with parameter `1/2`. -/
theorem half_fermat_prime_square :
    Irreducible (B (1/2:ℚ) (65537^2)) ∧ image (B (1/2:ℚ) (65537^2)) = ⊤ := by
  exact half_group_prime_power ℚ (a:=1) (p:=65537) (k:=2)
    (by decide) (by norm_num) (Or.inr (by decide))
    (rational_half_threshold (by norm_num) (by norm_num))

end TaylorGalois.Binomial
