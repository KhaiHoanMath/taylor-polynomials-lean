import TaylorGalois.TailDiscriminantTower

/-!
# Discriminant bounds with a bounded additive error

The ordinary Minkowski bound suffices at the prime three even when
the field-discriminant exponent exceeds the degree by a bounded amount.
The error is retained explicitly through a subfield tower.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Module

theorem three_pow_surplus_le_five_pow {r C : ℕ} (h : 3*C ≤ r) :
    3^(r+C) ≤ 5^r := by
  let d := r-3*C
  have hr : r=3*C+d := by dsimp [d];omega
  have hb : 3^(4*C) ≤ 5^(3*C) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^4 ≤ 5^3) C
  rw [hr,show 3*C+d+C=4*C+d by omega,pow_add,pow_add]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide : 3 ≤ 5) d)

theorem three_power_additive_degree_bound (K : Type*) [Field K] [NumberField K]
    {e C : ℕ} (hd : (NumberField.discr K).natAbs ∣ 3^e)
    (he : e ≤ finrank ℚ K+C) : finrank ℚ K ≤ 63+3*C := by
  by_contra! hn
  have hl := five_power_discr_lower K (by omega)
  have hu := (Nat.le_of_dvd (by positivity : 0 < 3^e) hd).trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) he)
  exact (three_pow_surplus_le_five_pow (by omega : 3*C ≤ finrank ℚ K)).not_gt
    (hl.trans_le hu)

variable {K : Type*} [Field K] [NumberField K]

theorem subfield_prime_power_additive_exponent
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (p : ℕ) [Fact p.Prime] {C : ℕ}
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = p^e)
    (hv : padicValNat p (NumberField.discr K).natAbs ≤ finrank ℚ K+C) :
    ∃ e : ℕ, (NumberField.discr E).natAbs = p^e ∧ e ≤ finrank ℚ E+C := by
  obtain ⟨e,he⟩ := he
  refine ⟨e,he,?_⟩
  have hd := field_discr_pow_dvd (K := K) E
  rw [he,←pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < finrank E K := Module.finrank_pos
  have hbound := hle.trans hv
  by_contra! hn
  have hC : C ≤ C*finrank E K := Nat.le_mul_of_pos_right C hs
  nlinarith

theorem subfield_degree_bound_of_three_additive_discr
    (E : Type*) [Field E] [NumberField E] [Algebra E K] {C : ℕ}
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 3^e)
    (hv : padicValNat 3 (NumberField.discr K).natAbs ≤ finrank ℚ K+C) :
    finrank ℚ E ≤ 63+3*C := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨e,he,hbound⟩ := subfield_prime_power_additive_exponent (K := K) E 3 he hv
  exact three_power_additive_degree_bound E (by rw [he]) hbound

end TaylorGalois.Tail
