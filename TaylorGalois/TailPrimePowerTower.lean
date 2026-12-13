import TaylorGalois.TailMinkowskiSurplus

/-! # Discriminant towers with a prime-power root-discriminant scale -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

theorem subfield_prime_power_scaled_exponent
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (p : ℕ) [Fact p.Prime] {e C : ℕ}
    (hE : ∃ a : ℕ, (NumberField.discr E).natAbs=p^a)
    (hv : padicValNat p (NumberField.discr K).natAbs ≤ e*finrank ℚ K+C) :
    ∃ a : ℕ, (NumberField.discr E).natAbs=p^a ∧ a≤e*finrank ℚ E+C := by
  obtain ⟨a,ha⟩ := hE
  refine ⟨a,ha,?_⟩
  have hd := field_discr_pow_dvd (K := K) E
  rw [ha,←pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have ht := finrank_mul_finrank ℚ E K
  have hs : 0<finrank E K := finrank_pos
  have hb := hle.trans hv
  have hC : C≤C*finrank E K := Nat.le_mul_of_pos_right C hs
  by_contra! hnot
  have heq : e*finrank ℚ K=(e*finrank ℚ E)*finrank E K := by rw [←ht]; ring
  rw [heq] at hb
  nlinarith

theorem subfield_prime_power_absolute_bound
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (p : ℕ) [Fact p.Prime] {e C B : ℕ}
    (hE : ∃ a : ℕ, (NumberField.discr E).natAbs=p^a)
    (hv : padicValNat p (NumberField.discr K).natAbs ≤ e*finrank ℚ K+C)
    (hpB : p≤B) (hpeB : p^e≤B) :
    (NumberField.discr E).natAbs ≤ B^(finrank ℚ E+C) := by
  obtain ⟨a,ha,hb⟩ := subfield_prime_power_scaled_exponent E p hE hv
  rw [ha]
  calc
    p^a ≤ p^(e*finrank ℚ E+C) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hb
    _ = (p^e)^finrank ℚ E*p^C := by rw [pow_add,pow_mul]
    _ ≤ B^finrank ℚ E*B^C := Nat.mul_le_mul
      (Nat.pow_le_pow_left hpeB _) (Nat.pow_le_pow_left hpB _)
    _ = B^(finrank ℚ E+C) := (pow_add ..).symm

end TaylorGalois.Tail
