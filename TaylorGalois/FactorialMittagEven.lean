import TaylorGalois.FactorialMittagExceptional
import TaylorGalois.FactorialTwoThreePowers

/-! # Elimination of all high-degree exceptions for unit multipliers and even step -/

namespace TaylorGalois.Mittag

/-- For even `m` and multiplier bound one, every exceptional total degree
is at most eight. The proof is elementary and does not use Catalan's theorem. -/
theorem even_step_exception_le_eight {m n : ℕ} (hm : Even m)
    (hn : exceptional m 1 n) : m*n ≤ 8 := by
  by_contra! h8
  let D := m*n
  have hD : 0 < D := by dsimp [D]; omega
  have h2D : 2 ∣ D := by
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hm) n
  have hodd : ¬ 2 ∣ D+1 := by omega
  have heodd : oddPart (D+1)=D+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hodd)
  rcases hn.2 with hfirst | hsecond
  · change oddPart (D+1) ≤ 1 at hfirst
    rw [heodd] at hfirst
    omega
  · change sixPart (D*(D+1)) ≤ 1 at hsecond
    have hpart {u v : ℕ} (huv : u ∣ v) : sixPart u ∣ sixPart v :=
      Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd huv 2) 3
    have hs1 : sixPart D=1 := by
      have hl := Nat.le_of_dvd (sixPart_pos (Nat.mul_pos hD (by omega)))
        (hpart (dvd_mul_right D (D+1)))
      have hp := sixPart_pos hD
      omega
    have hs2 : sixPart (D+1)=1 := by
      have hl := Nat.le_of_dvd (sixPart_pos (Nat.mul_pos hD (by omega)))
        (hpart (dvd_mul_left (D+1) D))
      have hp := sixPart_pos (show 0 < D+1 by omega)
      omega
    have hs3 : ordCompl[3] (D+1)=1 := by
      change ordCompl[3] (oddPart (D+1))=1 at hs2
      rwa [heodd] at hs2
    have hpow3 : D+1=3^((D+1).factorization 3) := by
      have he := Nat.ordProj_mul_ordCompl_eq_self (D+1) 3
      simpa only [hs3,mul_one] using he.symm
    have he3 : 0 < (D+1).factorization 3 := by
      by_contra! hh
      have hh0 : (D+1).factorization 3=0 := by omega
      simp [hh0] at hpow3
      omega
    have hd3 : 3 ∣ D+1 := by rw [hpow3]; exact dvd_pow_self _ he3.ne'
    have hn3 : ¬ 3 ∣ D := by omega
    have hn3odd : ¬ 3 ∣ oddPart D := fun h => hn3 (h.trans (Nat.ordCompl_dvd _ 2))
    have hoddD : oddPart D=1 := by
      have he := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (oddPart D) Nat.prime_three).mpr
        (Or.inr hn3odd)
      change ordCompl[3] (oddPart D)=1 at hs1
      rwa [he] at hs1
    have hpow2 : D=2^(D.factorization 2) := by
      have he := Nat.ordProj_mul_ordCompl_eq_self D 2
      change 2^(D.factorization 2)*oddPart D=D at he
      simpa only [hoddD,mul_one] using he.symm
    have hsmall := consecutive_two_three_powers (hpow2 ▸ hpow3)
    rw [←hpow2] at hsmall
    exact hsmall.not_gt h8

/-- At the manuscript's high-degree cutoff no exceptional degree remains
when the step is even and every multiplier has absolute value one. -/
theorem even_step_not_exceptional {m n : ℕ} (hm : Even m) (hn : 8 < m*n) :
    ¬ exceptional m 1 n := fun he => (even_step_exception_le_eight hm he).not_gt hn

end TaylorGalois.Mittag
