import TaylorGalois.HalfSharperBounds
import TaylorGalois.HalfPrimorialAffine

/-!
# A larger high-window prime product from one million onward

The lower factorial ratio is compared directly with the primorial at
`2*n`; the affine upper bound removes all primes at or below `3*n/2`.
-/

namespace TaylorGalois.Primes.HalfSharper
open Nat Finset High

private theorem lower_compare {n u : ℕ} (hu : 240*u ≤ n) :
    top u ≤ bot u * primorial n * Bias.small n := by
  have h₁ := Nat.mul_pos (bot_pos u) (primorial_pos n)
  have h₂ := Nat.mul_pos h₁ (Bias.small_pos n)
  apply Nat.le_of_dvd h₂
  rw [← Nat.factorization_le_iff_dvd (top_pos u).ne' h₂.ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul h₁.ne' (Bias.small_pos n).ne',
      factorization_mul (bot_pos u).ne' (primorial_ne_zero n)]
    simp only [Finsupp.add_apply]
    by_cases hs : p ≤ n.sqrt
    · have := Bias.small_val hp hs
      have := val_top p hu
      omega
    have hv := val_large hp (hu.trans_lt (Nat.sqrt_lt'.mp (not_le.mp hs)))
    have hsl := slope_control (240*u/p)
    by_cases hpn : p ≤ n
    · have := hp.factorization_pos_of_dvd (primorial_ne_zero n) (hp.dvd_primorial_iff.mpr hpn)
      omega
    have := hsl.2.1 (Nat.div_eq_of_lt (by omega))
    omega
  simp [factorization_eq_zero_of_not_prime _ hp]

private theorem lower_block : 2^216 ≤ Nat.choose 240 160 := by
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos (240-160))
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos 160)
  rw [mul_right_comm _ (240-160)!, mul_right_comm _ (240-160)!]
  rw [choose_mul_factorial_mul_factorial (by decide : 160 ≤ 240)]
  decide +kernel

set_option maxRecDepth 3000 in
private theorem repeat_block (k : ℕ) :
    2^(216*k) ≤ (240*k).choose (160*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ 240, Nat.mul_succ 160, pow_add, Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih lower_block).trans (single_le_sum
      (f := fun ij : ℕ × ℕ => (240*k).choose ij.1 * (240:ℕ).choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (160*k,160) ∈ antidiagonal (160*k+160)
        from mem_antidiagonal.mpr rfl))

private theorem top_lower_even {k : ℕ} (hk : 0 < k) :
    2^(696*k) ≤ 240*k * top (2*k) := by
  have h₁ := Nat.four_pow_lt_mul_centralBinom (240*k) (by omega)
  rw [centralBinom_eq_two_mul_choose, show 4 = (2:ℕ)^2 by decide, ← pow_mul,
    show 2*(240*k)=480*k by omega] at h₁
  rw [top, ← mul_assoc, show 696*k = 480*k+216*k by omega, pow_add,
    show 240*(2*k) = 480*k by omega, show 120*(2*k) = 240*k by omega,
    show 80*(2*k) = 160*k by omega]
  exact Nat.mul_le_mul h₁.le (repeat_block k)


private theorem lower_error {N : ℕ} (hn : 2000000 ≤ N) :
    N*Bias.small N ≤ 2^(31*N/1000) := by
  apply le_trans _ (HalfInfinite.small_error hn)
  refine (Nat.mul_le_mul_left N (HalfInfinite.small_le (show 0 < N by omega))).trans ?_
  rw [← pow_succ']

private theorem split_high {n : ℕ} (hn : 1000000 ≤ n) :
    primorial (2*n) = primorial (3*n/2)*High.upper n := by
  have he : 3*n/2+(2*n-3*n/2) = 2*n := by omega
  have hh := primorial_add (3*n/2) (2*n-3*n/2)
  rw [he] at hh
  rw [hh,High.upper]
  congr 1
  apply prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_Ico,window,mem_Ioc]
  clear he hh
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have hhigh : 3*n < 2*p := by
      have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp
        (show 3*n/2 < p by omega)
      omega
    exact ⟨⟨⟨by omega,by omega⟩,hp⟩,hhigh⟩
  · rintro ⟨⟨⟨hl,hu⟩,hp⟩,hhigh⟩
    have hlow : 3*n/2 < p :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
    exact ⟨⟨by omega,by omega⟩,hp⟩

/-- A fifteen-percent exponential product in the high half-integral window. -/
theorem high_product {n : ℕ} (hn : 1000000 ≤ n) :
    2^(15*n/100) < High.upper n := by
  let k := 2*n/480
  have hk : 0 < k := by unfold k; omega
  have hu : 480*k ≤ 2*n := by unfold k; omega
  by_contra! h
  have hp : primorial (2*n) ≤ 2^(160*(3*n/2)/100+11000 + 15*n/100) := by
    rw [split_high hn,pow_add]
    exact Nat.mul_le_mul (primorial_affine (3*n/2)) h
  have ha := (top_lower_even hk).trans
    (Nat.mul_le_mul (show 240*k ≤ 2*n by omega)
      (lower_compare (show 240*(2*k) ≤ 2*n by omega)))
  have hb := Nat.mul_le_mul (lower_error (show 2000000 ≤ 2*n by omega))
    (Nat.mul_le_mul (bot_upper (2*k)) hp)
  have hc := ha.trans (le_trans (le_of_eq (by ac_rfl)) hb)
  simp only [← pow_add] at hc
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  unfold k at hh
  omega

end TaylorGalois.Primes.HalfSharper
