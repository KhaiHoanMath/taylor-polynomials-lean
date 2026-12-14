import TaylorGalois.PrimeSupplyAP

/-!
# Eventual narrow prime windows for the second Mittag--Leffler family

The fixed proportional interval is obtained from the already proved
prime-number theorem. This supplies an eventual window, and does not
claim the manuscript's numerical Dusart or Nagura threshold.
-/

namespace TaylorGalois.Mittag
open Finset Filter
open scoped Topology

/-- All arithmetic hypotheses of the shifted internal Newton edge hold
eventually for a prime in a fixed proportional interval. -/
theorem eventually_second_prime_window {m B : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ B < p ∧ m < p ∧
      n < 2*p ∧ p+3 ≤ n ∧ m*n+1 < p^2 ∧ (2*m-1)*p < m*n := by
  let u : ℝ := (2*(m : ℝ)+1)/(4*m)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 4*m := by positivity
  have htu : (1/2 : ℝ) < u := by
    dsimp [u]
    apply (lt_div_iff₀ hden).mpr
    nlinarith
  have hu : u ≤ (3/4 : ℝ) := by
    dsimp [u]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hdu : ((2*m-1 : ℕ) : ℝ)*u < m := by
    have he : ((2*m-1 : ℕ) : ℝ)=2*(m : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      rfl
    rw [he]
    dsimp [u]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  obtain ⟨δ,hδ,hS⟩ := PrimeSupply.eventually_primes_product (1 : ZMod 1) isUnit_one
    (t := (1/2 : ℝ)) (u := u) (by norm_num) htu
  filter_upwards [hS,eventually_ge_atTop 12,eventually_ge_atTop (2*B),
    eventually_ge_atTop (4*m+4)] with n hn hn12 hnB hnm
  obtain ⟨S,hmem,hprod⟩ := hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty,prod_empty,Real.log_one] at hprod
    exact (mul_pos hδ hnR).not_gt hprod
  obtain ⟨p,hpS⟩ := hne
  obtain ⟨hp,hl,huN,_⟩ := hmem p hpS
  have hlN : n < 2*p := by exact_mod_cast (show (n : ℝ) < 2*p by linarith)
  have huN' : 4*p ≤ 3*n := by
    have H := huN.trans (mul_le_mul_of_nonneg_right hu hnR.le)
    exact_mod_cast (show 4*(p : ℝ) ≤ 3*n by linarith)
  have hp2 : 2*m+2 ≤ p := by omega
  have hsq : m*n+1 < p^2 := by
    have H := Nat.mul_le_mul_left p hp2
    have H' := Nat.mul_lt_mul_of_pos_left hlN (by omega : 0 < m)
    nlinarith
  have hclose : (2*m-1)*p < m*n := by
    have H : ((2*m-1 : ℕ) : ℝ)*(p : ℝ) < (m : ℝ)*n := calc
      _ ≤ ((2*m-1 : ℕ) : ℝ)*(u*n) :=
        mul_le_mul_of_nonneg_left huN (Nat.cast_nonneg _)
      _ = (((2*m-1 : ℕ) : ℝ)*u)*n := by ring
      _ < (m : ℝ)*n := mul_lt_mul_of_pos_right hdu hnR
    exact_mod_cast H
  exact ⟨p,hp,by omega,by omega,hlN,by omega,hsq,hclose⟩

end TaylorGalois.Mittag
