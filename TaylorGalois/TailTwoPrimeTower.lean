import TaylorGalois.TailPrimePowerTower

/-! # Orbit-field discriminants supported at two rational primes -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

theorem subfield_scaled_discr_valuation
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (p : ℕ) [Fact p.Prime] {e C : ℕ}
    (hv : padicValNat p (NumberField.discr K).natAbs≤e*finrank ℚ K+C) :
    padicValNat p (NumberField.discr E).natAbs≤e*finrank ℚ E+C := by
  have hd := field_discr_pow_dvd (K := K) E
  have hpow : p^(padicValNat p (NumberField.discr E).natAbs*finrank E K) ∣
      (NumberField.discr K).natAbs := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd pow_padicValNat_dvd _).trans hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hpow
  have ht := finrank_mul_finrank ℚ E K
  have hs : 0<finrank E K := finrank_pos
  have hb := hle.trans hv
  have hC : C≤C*finrank E K := Nat.le_mul_of_pos_right C hs
  have heq : e*finrank ℚ K=(e*finrank ℚ E)*finrank E K := by rw [←ht]; ring
  rw [heq] at hb
  by_contra! hnot
  nlinarith

theorem nat_eq_two_prime_powers {D p q : ℕ} (hD : D≠0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hs : ∀r,r.Prime → r≠p → r≠q → ¬r∣D) :
    D=p^(padicValNat p D)*q^(padicValNat q D) := by
  apply Nat.eq_of_factorization_eq hD (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero))
  intro r
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow,hq.factorization_pow,Finsupp.add_apply]
  by_cases hrp : r=p
  · subst r
    simp [Nat.factorization_def D hp,hpq]
  by_cases hrq : r=q
  · subst r
    simp [Nat.factorization_def D hq,Ne.symm hpq]
  rw [Finsupp.single_eq_of_ne hrp,Finsupp.single_eq_of_ne hrq,add_zero]
  by_cases hr : r.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd (hs r hr hrp hrq)
  · exact Nat.factorization_eq_zero_of_not_prime D hr

theorem subfield_two_prime_absolute_bound
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    {p q e C : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hE : ∀r,r.Prime → r≠p → r≠q → ¬(r : ℤ)∣NumberField.discr E)
    (hvp : padicValNat p (NumberField.discr K).natAbs≤e*finrank ℚ K+C)
    (hvq : padicValNat q (NumberField.discr K).natAbs≤finrank ℚ K)
    (hpB : p≤21) (hbase : p^e*q≤21) :
    (NumberField.discr E).natAbs≤21^(finrank ℚ E+C) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hep := subfield_scaled_discr_valuation (K := K) E p hvp
  have heq := subfield_scaled_discr_valuation (K := K) E q
    (e := 1) (C := 0) (by simpa using hvq)
  simp only [one_mul,add_zero] at heq
  have he := nat_eq_two_prime_powers
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)) hp hq hpq (by
      intro r hr hrp hrq
      simpa only [←Int.natCast_dvd] using hE r hr hrp hrq)
  rw [he]
  calc
    _ ≤ p^(e*finrank ℚ E+C)*q^finrank ℚ E := Nat.mul_le_mul
      (Nat.pow_le_pow_right hp.pos hep) (Nat.pow_le_pow_right hq.pos heq)
    _ = (p^e*q)^finrank ℚ E*p^C := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ 21^finrank ℚ E*21^C := Nat.mul_le_mul
      (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_left hpB _)
    _ = _ := (pow_add ..).symm

end TaylorGalois.Tail
