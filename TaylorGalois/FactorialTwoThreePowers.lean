import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The elementary consecutive powers of two and three needed by Mittag--Leffler -/

namespace TaylorGalois.Mittag

/-- If a power of three exceeds a power of two by one, the power of two
is at most eight. This special case uses only congruences and factorization. -/
theorem consecutive_two_three_powers {a b : ℕ} (h : 2^a+1=3^b) : 2^a ≤ 8 := by
  by_contra! h8
  have ha : 3 ≤ a := by
    by_contra! ha
    interval_cases a <;> norm_num at h8
  have hdiv : 8 ∣ 2^a := by
    change (2 : ℕ)^3 ∣ 2^a
    exact pow_dvd_pow 2 ha
  have hb : Even b := by
    rcases Nat.even_or_odd b with he | ho
    · exact he
    obtain ⟨t,ht⟩ := ho
    have he : 3^b % 8 = 1 := by omega
    rw [ht,pow_add,pow_mul] at he
    norm_num [Nat.mul_mod,Nat.pow_mod] at he
  obtain ⟨c,hc⟩ := hb
  let A := 3^c
  have hA : A^2=2^a+1 := by
    dsimp [A]
    rw [←pow_mul,show c*2=c+c by omega,←hc,←h]
  have hA3 : 3 ≤ A := by
    have hc0 : 0 < c := by
      by_contra! hc0
      have hc' : c=0 := by omega
      simp [A,hc'] at hA
    simpa [A] using (Nat.pow_le_pow_right (n := 3) (i := 1) (by decide) hc0)
  have hfac : (A-1)*(A+1)=2^a := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ A)
    nlinarith
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show A-1 ∣ 2^a from ⟨A+1,hfac.symm⟩)
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show A+1 ∣ 2^a from ⟨A-1,by nlinarith [hfac]⟩)
  have hv2 : 2 ≤ v := by
    by_contra! hv2
    interval_cases v <;> norm_num at hv <;> omega
  have hdv : 4 ∣ A+1 := by rw [hv]; exact pow_dvd_pow 2 hv2
  have hu2 : u < 2 := by
    by_contra! hu2
    have hdu : 4 ∣ A-1 := by rw [hu]; exact pow_dvd_pow 2 hu2
    omega
  interval_cases u <;> norm_num at hu <;> nlinarith

end TaylorGalois.Mittag
