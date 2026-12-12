import TaylorGalois.PrimeSupplyTrim

/-!
# Progressions avoiding the smallest block sizes

When the step is 7, all four of the first powers of 7 in the
factorial estimate are retained. This keeps the bound strict
even in the smallest odd step case.
-/

namespace TaylorGalois.PrimeSupply
open Nat

variable {n d L : ℕ}

private theorem fact_step {m t : ℕ} (ht : t.Prime) :
    ((m / t) !).factorization t + m / t ≤ (m !).factorization t := by
  rw [← Nat.factorization_factorial_mul ht]
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_factorial (Nat.mul_div_le m t)) (factorial_ne_zero _) (factorial_ne_zero _)

set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

private theorem seven_cost (hn : 2^80 ≤ n) (hl : 997*n ≤ 1000*(2*L)) :
    2^(163*n/100) < 7^L * 7^(L.factorial.factorization 7) := by
  have hp : Nat.Prime 7 := by decide
  have := fact_step (m := L) hp
  have := fact_step (m := L/7) hp
  have := fact_step (m := L/7/7) hp
  have := fact_step (m := L/7/7/7) hp
  have he : 1166*L ≤ (L+L.factorial.factorization 7)*1000 := by omega
  rw [← pow_add]
  apply lt_of_not_ge
  intro h
  have h₁ := Nat.pow_le_pow_left h 1000
  have h₂ := Nat.pow_le_pow_left (show 2^3273 ≤ 7^1166 by decide) L
  rw [← pow_mul, ← pow_mul] at h₁ h₂
  have h₃ := h₂.trans ((Nat.pow_le_pow_right (by decide) he).trans h₁)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₃
  omega


theorem step_two_cost (hn : 2^80 ≤ n) (hd : 7 ≤ d) :
    ∃ z : ℕ, z.Prime ∧ z ∣ d ∧
      ∀ L : ℕ, 997*n ≤ 1000*(2*L) → 2^(163*n/100) < d^L * z^(L.factorial.factorization z) := by
  by_cases h7 : d = 7
  · subst d
    exact ⟨7, by decide, by decide, fun _ => seven_cost hn⟩
  by_cases h10 : 10 ≤ d
  · have hz := minFac_prime (show d ≠ 1 by omega)
    refine ⟨d.minFac,hz,minFac_dvd _,?_⟩
    intro m hm
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (pow_pos hz.pos _))
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left h10 _)
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 10
    have h₂ := Nat.pow_le_pow_left (show 2^33 ≤ 10^10 by decide) m
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m] at h₁
    rw [← pow_mul, ← pow_mul] at h₂
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h₂.trans h₁)
    omega
  obtain ⟨z,hz,hzd,hz3⟩ : ∃ z : ℕ, z.Prime ∧ z ∣ d ∧ z ≤ 3 := by
    rcases (show d = 8 ∨ d = 9 by omega) with rfl|rfl
    · exact ⟨2,by decide⟩
    · exact ⟨3,by decide⟩
  refine ⟨z,hz,hzd,?_⟩
  intro m hm
  have hval := fact_step (m := m) hz
  have hz' := hz.two_le
  have hl : m/3 ≤ m.factorial.factorization z :=
    (Nat.div_le_div_left hz3 hz.pos).trans (by omega)
  have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2^3 ≤ d) m)
    (Nat.pow_le_pow_left hz' (m.factorial.factorization z))
  rw [← pow_mul, ← pow_add] at hu
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) hu


theorem step_three_cost (hn : 2^80 ≤ n) (hd : 21 ≤ d) (hl : 997*n ≤ 1000*(3*L)) :
    2^(163*n/100) < d^L * 3^(L.factorial.factorization 3) := by
  have := fact_step (m := L) Nat.prime_three
  have := fact_step (m := L/3) Nat.prime_three
  have hval : 2*L ≤ L.factorial.factorization 3 * 5 := by omega
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd L))
  by_contra! h
  have h₁ := Nat.pow_le_pow_left h 5
  rw [mul_pow, ← pow_mul 21, ← pow_mul 3, ← pow_mul 2, Nat.mul_comm L 5] at h₁
  have h₂ := Nat.pow_le_pow_left (show 2^25 ≤ 21^5 * 3^2 by decide) L
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul 3] at h₂
  have h₃ := h₂.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hval)).trans h₁)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₃
  omega

end TaylorGalois.PrimeSupply

