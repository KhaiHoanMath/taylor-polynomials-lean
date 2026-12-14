import TaylorGalois.FactorialTriplePart

/-! # Close integers with no prime factors outside two and three -/

namespace TaylorGalois.Mittag
open Nat

private theorem sixPart_eq_self_of_not_dvd {u : ℕ} (h2 : ¬2 ∣ u) (h3 : ¬3 ∣ u) :
    sixPart u=u := by
  unfold sixPart
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr h2)]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr h3)

/-- Consecutive positive integers supported on the primes two and three
are bounded by the familiar pair eight and nine. -/
theorem consecutive_sixParts_one {a : ℕ} (ha : sixPart a=1)
    (hb : sixPart (a+1)=1) : a+1 ≤ 9 := by
  by_cases h2 : 2 ∣ a
  · have hb2 : ¬2 ∣ a+1 := by omega
    by_cases hb3 : 3 ∣ a+1
    · have H := adjacent_parts_one (v := a) (w := a+1) (by omega) hb2 ha hb (Or.inl rfl)
      omega
    · have H := sixPart_eq_self_of_not_dvd hb2 hb3
      omega
  · by_cases ha3 : 3 ∣ a
    · exact (adjacent_parts_one (v := a+1) (w := a) (by omega) h2 hb ha
        (Or.inr rfl)).trans (by decide)
    · have H := sixPart_eq_self_of_not_dvd h2 ha3
      omega

private theorem sixPart_divisor_one {a b : ℕ} (hab : a ∣ b) (hb : sixPart b=1) :
    sixPart a=1 := by
  have H := Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hab 2) 3
  change sixPart a ∣ sixPart b at H
  rw [hb] at H
  exact Nat.dvd_one.mp H

/-- Two distinct integers at distance at most three and supported only
on the primes two and three cannot exceed twenty-seven. -/
theorem close_sixParts_one {a b : ℕ} (ha : sixPart a=1) (hb : sixPart b=1)
    (hab : a < b) (hclose : b ≤ a+3) : b ≤ 27 := by
  by_cases h22 : 2 ∣ a ∧ 2 ∣ b
  · have ha' : sixPart (a/2)=1 := sixPart_divisor_one (Nat.div_dvd_of_dvd h22.1) ha
    have hb' : sixPart (b/2)=1 := sixPart_divisor_one (Nat.div_dvd_of_dvd h22.2) hb
    have he : b/2=a/2+1 := by omega
    rw [he] at hb'
    have H := consecutive_sixParts_one ha' hb'
    omega
  by_cases h33 : 3 ∣ a ∧ 3 ∣ b
  · have ha' : sixPart (a/3)=1 := sixPart_divisor_one (Nat.div_dvd_of_dvd h33.1) ha
    have hb' : sixPart (b/3)=1 := sixPart_divisor_one (Nat.div_dvd_of_dvd h33.2) hb
    have he : b/3=a/3+1 := by omega
    rw [he] at hb'
    have H := consecutive_sixParts_one ha' hb'
    omega
  by_contra! h27
  have ha3 : ¬2 ∣ a → 3 ∣ a := by
    intro h2
    by_contra h3
    have H := sixPart_eq_self_of_not_dvd h2 h3
    omega
  have hb3 : ¬2 ∣ b → 3 ∣ b := by
    intro h2
    by_contra h3
    have H := sixPart_eq_self_of_not_dvd h2 h3
    omega
  by_cases h2a : 2 ∣ a
  · have h2b : ¬2 ∣ b := fun h => h22 ⟨h2a,h⟩
    have h3b := hb3 h2b
    have h3a : ¬3 ∣ a := fun h => h33 ⟨h,h3b⟩
    have he : a+1=b := by omega
    have H := adjacent_parts_one h3a h2b ha hb (Or.inl he)
    omega
  · have h3a := ha3 h2a
    have h3b : ¬3 ∣ b := fun h => h33 ⟨h3a,h⟩
    have h2b : 2 ∣ b := by by_contra h; exact h3b (hb3 h)
    have he : a+1=b := by omega
    have H := adjacent_parts_one h3b h2a hb ha (Or.inr he)
    omega

end TaylorGalois.Mittag
