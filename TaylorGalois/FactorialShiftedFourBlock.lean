import TaylorGalois.FactorialCloseSmooth
import TaylorGalois.FactorialSecondDeletion

/-! # The length-four obstruction for the shifted bounded family -/

namespace TaylorGalois.Mittag
open Nat Finset

set_option maxHeartbeats 1000000

private theorem sixPart_eq_one_of_small_factors {u : ℕ} (hu : 0 < u)
    (h5 : ¬5 ∣ u) (hlarge : ∀ p, p.Prime → p ∣ u → p ≤ 5) : sixPart u=1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hd
  have hpu := hd.trans (sixPart_dvd u)
  have hle := hlarge p hp hpu
  have hp2 := hp.two_le
  have hp4 : p ≠ 4 := by intro h; subst p; exact (by decide : ¬Nat.Prime 4) hp
  have hc : p=2 ∨ p=3 ∨ p=5 := by omega
  rcases hc with rfl | rfl | rfl
  · have H := Nat.dvd_gcd hd (by decide : 2 ∣ 6)
    rw [(sixPart_coprime hu).gcd_eq_one] at H
    norm_num at H
  · have H := Nat.dvd_gcd hd (by decide : 3 ∣ 6)
    rw [(sixPart_coprime hu).gcd_eq_one] at H
    norm_num at H
  · exact h5 hpu

private theorem two_indices_avoiding {i r : ℕ} (hi : i < 4) (hr : r < 5) :
    ∃ j ∈ range 4, ∃ l ∈ range 4,
      j < l ∧ j ≠ i ∧ l ≠ i ∧ j ≠ r ∧ l ≠ r := by
  have H : ∀ i ∈ range 4, ∀ r ∈ range 5,
      ∃ j ∈ range 4, ∃ l ∈ range 4,
        j < l ∧ j ≠ i ∧ l ≠ i ∧ j ≠ r ∧ l ≠ r := by decide
  exact H i (mem_range.mpr hi) r (mem_range.mpr hr)

/-- Above endpoint fifty, prime powers greater than five in a block of
four consecutive integers cannot all divide a multiplier at most one
quarter of the endpoint. -/
theorem shifted_four_block_obstruction {N A : ℕ} (hN : 50 ≤ N)
    (hA : 0 < A) (hAN : 4*A ≤ N)
    (hlarge : ∀ p r, p.Prime → 5 < p → p^r ∣ N.descFactorial 4 → p^r ∣ A) : False := by
  obtain ⟨i,hi,hgood⟩ := Factorial.shifted_block_good_term (N := N) (k := 4)
    (by decide) (by omega)
  have term_dvd {j : ℕ} (hj : j < 4) : N-j ∣ N.descFactorial 4 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun t => N-t) (mem_range.mpr hj)
  have hxi : N-i ∣ 6*A := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p r hp hpr
    by_cases h5 : p ≤ 5
    · have hd : p^r ∣ 6 := by simpa [Nat.factorial] using hgood p r hp h5 hpr
      exact hd.trans (dvd_mul_right _ _)
    · exact (hlarge p r hp (by omega) (hpr.trans (term_dvd hi))).trans (dvd_mul_left _ _)
  have hrest {j p : ℕ} (hj : j < 4) (hji : j ≠ i) (hp : p.Prime)
      (hpd : p ∣ N-j) : p ≤ 5 := by
    by_contra! hp5
    have hpA : p ∣ A := by simpa only [pow_one] using
      (hlarge p 1 hp hp5 (by simpa only [pow_one] using hpd.trans (term_dvd hj)))
    have hcop : p.Coprime (N-i) := hp.coprime_iff_not_dvd.mpr (by
      intro hpi
      rcases lt_or_gt_of_ne hji with hji | hij
      · have hd : p ∣ i-j := by
          convert Nat.dvd_sub hpd hpi using 1; omega
        have H := Nat.le_of_dvd (by omega : 0 < i-j) hd
        omega
      · have hd : p ∣ j-i := by
          convert Nat.dvd_sub hpi hpd using 1; omega
        have H := Nat.le_of_dvd (by omega : 0 < j-i) hd
        omega)
    have hd : (N-i)*p ∣ 6*A := hcop.symm.mul_dvd_of_dvd_of_dvd hxi
      (hpA.trans (dvd_mul_left _ _))
    have H := Nat.le_of_dvd (by positivity : 0 < 6*A) hd
    have H' := Nat.mul_le_mul_left (N-i) (by omega : 6 ≤ p)
    omega
  obtain ⟨j,hj,l,hl,hjl,hji,hli,hjr,hlr⟩ := two_indices_avoiding hi (Nat.mod_lt N (by decide : 0 < 5))
  simp only [mem_range] at hj hl
  have hsj : sixPart (N-j)=1 := sixPart_eq_one_of_small_factors (by omega)
    (by omega) (fun p hp hd => hrest hj hji hp hd)
  have hsl : sixPart (N-l)=1 := sixPart_eq_one_of_small_factors (by omega)
    (by omega) (fun p hp hd => hrest hl hli hp hd)
  have H := close_sixParts_one hsl hsj (by omega) (by omega)
  omega

end TaylorGalois.Mittag
