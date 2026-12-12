import TaylorGalois.WindowHighVal

/-!
# A lower Chebyshev bound for the primorial

Use the factorial ratio at the greatest multiple of 480 below n. Above
the square root the valuation of the ratio is at most one. The small
prime powers and the factor from the central binomial estimate cost at
most `2^(n/1000)`. Using a block of length 240 in the second binomial
coefficient gives the required lower exponent.
-/

namespace TaylorGalois.Primes
open Nat Finset

namespace High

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

private theorem lower_growth (k : ℕ) (hk : 80 ≤ k) : (7000*(k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

/-- The small-prime cost with room for the central binomial prefactor. -/
theorem lower_error {n : ℕ} (hn : 2^80 ≤ n) :
    n * Bias.small n ≤ 2^(n/1000) := by
  let s := sqrt n
  let k := log 2 n
  have hk : 80 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hl : 7000*(k+1) ≤ s := Nat.le_sqrt'.mpr
    ((lower_growth k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hs : s^2 ≤ n := Nat.sqrt_le' n
  have hb : (k+1) * (6*(s+1)+1) ≤ n/1000 := by
    have hm := Nat.mul_le_mul hl (show 6*(s+1)+1 ≤ 7*s by omega)
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm, hs]
  refine (Nat.mul_le_mul_left n (Bias.small_le (show 0 < n by omega))).trans ?_
  rw [← pow_succ']
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem lower_estimate {n k : ℕ} (hn : 2^80 ≤ n) (hk : 0 < k) (hu : 480*k ≤ n)
    (h : primorial n ≤ 2^(131*n/100)) :
    696*k ≤ n/1000 + (32*(2*k) + 131*n/100) := by
  have ha := (top_lower_even hk).trans
    (Nat.mul_le_mul (show 240*k ≤ n by omega)
      (lower_compare (show 240*(2*k) ≤ n by omega)))
  have hb := Nat.mul_le_mul (lower_error hn) (Nat.mul_le_mul (bot_upper (2*k)) h)
  have hc := ha.trans (le_trans (le_of_eq (by ac_rfl)) hb)
  simp only [← pow_add] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

end High

/-- Explicit lower bound with logarithm to base two. -/
theorem prime_lower {n : ℕ} (h : 2^80 ≤ n) : 2^(131*n/100) < primorial n := by
  by_contra! he
  have := High.lower_estimate (k := n/480) h (by omega) (by omega) he
  omega

end TaylorGalois.Primes
