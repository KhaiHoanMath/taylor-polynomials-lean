import TaylorGalois.TailIrreducibleExamples

/-!
# Irreducibility for the six small positive multipliers

For the multipliers N = 2, 3, 4, 6, 8, 16 and every positive even k,
the section of (1 + N X^k)/(1-X) is irreducible exactly in the
coprime degrees, throughout n ≥ k. This discharges the irreducibility
part of the small-multiplier proposition with no asymptotic cutoff.

The symmetric Galois-group assertion and its three-frequency conclusion
are not claimed here; the density below counts irreducibility only.
-/

namespace TaylorGalois.Tail
open Polynomial Filter Frequency Topology

/-- The six multipliers singled out in the manuscript. -/
def SmallMultiplier (N : ℕ) : Prop := N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 6 ∨ N = 8 ∨ N = 16

instance (N : ℕ) : Decidable (SmallMultiplier N) := by
  unfold SmallMultiplier
  infer_instance

private theorem small_prime_power {N : ℕ} (hN : SmallMultiplier N) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ N+1 = p^e ∧ (e = 1 ∨ e = 2) := by
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3,1,by decide⟩
  · exact ⟨2,2,by decide⟩
  · exact ⟨5,1,by decide⟩
  · exact ⟨7,1,by decide⟩
  · exact ⟨3,2,by decide⟩
  · exact ⟨17,1,by decide⟩

/-- Exact irreducibility in every degree at or beyond the coefficient change. -/
theorem small_multiplier_irreducible_iff {N k n : ℕ} (hN : SmallMultiplier N)
    (hk : 0 < k) (hk₂ : Even k) (hn : k ≤ n) :
    Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  refine ⟨fun hi => by_contra fun hc => positive_reducible N hk hn hc hi, ?_⟩
  intro hc
  obtain ⟨p,e,hp,he,hM,heq⟩ := small_prime_power hN
  apply (positive_prime_power_iff hk hn hp he hM ?_).mpr hc
  rcases heq with rfl | rfl
  · exact Nat.coprime_one_right _
  · have hkdiv : 2 ∣ k := even_iff_two_dvd.mp hk₂
    have hodd : Odd (n+1) := Nat.coprime_two_left.mp (hc.of_dvd_left hkdiv)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at hk₂
    omega

/-- The six multipliers have the claimed irreducibility density, independent
of the remaining Galois-group calculation. -/
theorem small_multiplier_irreducible_density {N k : ℕ} (hN : SmallMultiplier N)
    (hk : 0 < k) (hk₂ : Even k) :
    Tendsto (freq {n | Irreducible (positive N k n)}) atTop
      (𝓝 ((k.totient : ℝ) / k)) := by
  refine tendsto_of_error (tendsto_freq_sub_of_eventuallyEq ?_) (coprime_density hk)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact small_multiplier_irreducible_iff hN hk hk₂ hn

end TaylorGalois.Tail
