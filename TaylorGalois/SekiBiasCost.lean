import TaylorGalois.SekiPrimorial

/-!
# Exponential estimates for the modulus-five prime interval

The loss from the four primorials is less than 566 bits per block
of 480. The loss from small prime powers, the incomplete products and
the polynomial factor in the binomial estimate is at most ten more.
-/

namespace TaylorGalois.Primes.Five
open Nat High Bias

def charge (N : ℕ) :=
  primorial (N/10)^2 * primorial (N/14) * primorial (N/23)^7 * primorial (N/150)^24

theorem charge_pos (N : ℕ) : 0 < charge N :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (primorial_pos _) _) (primorial_pos _))
    (pow_pos (primorial_pos _) _)) (pow_pos (primorial_pos _) _)

theorem val_charge (N p : ℕ) :
    (charge N).factorization p = 2 * (primorial (N/10)).factorization p +
      (primorial (N/14)).factorization p + 7 * (primorial (N/23)).factorization p +
      24 * (primorial (N/150)).factorization p := by
  unfold charge
  have h1 := pow_pos (primorial_pos (N/10)) 2
  have h2 := primorial_pos (N/14)
  have h3 := pow_pos (primorial_pos (N/23)) 7
  have h4 := pow_pos (primorial_pos (N/150)) 24
  rw [factorization_mul (Nat.mul_pos (Nat.mul_pos h1 h2) h3).ne' h4.ne',
    factorization_mul (Nat.mul_pos h1 h2).ne' h3.ne', factorization_mul h1.ne' h2.ne']
  simp only [factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

variable {N u n : ℕ}

theorem charge_le (hn : 2^80 ≤ N) (he : N = 480*u) : charge N ≤ 2^(566*u) := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (primorial_refined (N := N/10) (by omega)) 2)
    (primorial_refined (N := N/14) (by omega)))
    (Nat.pow_le_pow_left (primorial_refined (N := N/23) (by omega)) 7))
    (Nat.pow_le_pow_left (primorial_refined (N := N/150) (by omega)) 24)
  simp only [← pow_mul, ← pow_add] at hh
  exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem grow (k : ℕ) (hk : 80 ≤ k) : (4000 * (k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

private theorem small_exp (hn : 2^80 ≤ N) (he : N = 480*u) :
    N ^ (72 * (N.sqrt+1) + 126) ≤ 2^(10*u) := by
  let s := sqrt N
  let k := log 2 N
  have hk : 80 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hl : 4000 * (k+1) ≤ s := Nat.le_sqrt'.mpr
    ((grow k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hs : s^2 ≤ N := Nat.sqrt_le' N
  have hb : (k+1) * (72*(s+1)+126) ≤ 10*u := by
    have hm := Nat.mul_le_mul hl (show 72*(s+1)+126 ≤ 80*s by omega)
    nlinarith only [hm,hs,he,Nat.zero_le u]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem small_charge (hn : 2^80 ≤ N) (he : N = 480*u) :
    (120*(2*u))^2 * (N+1)^62 * (small N)^12 ≤ 2^(10*u) := by
  apply le_trans _ (small_exp hn he)
  have h1 := Nat.pow_le_pow_left (show 120*(2*u) ≤ N by omega) 2
  have h2 := Nat.pow_le_pow_left (show N+1 ≤ N^2 by nlinarith) 62
  have h3 := Nat.pow_le_pow_left (small_le (show 0 < N by omega)) 12
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Converting the valuation comparison into a lower bound on the
product of primes in the chosen residue class. -/
theorem grow_product (hn : 2^80 ≤ n) (hu : u = n/200) (he : N = 480*u)
    {X : ℕ} (h : top (2*u)^2 * bot u^2 ≤
      bot (2*u)^2 * top u^2 * (N+1)^62 * small N^12 * charge N * X^8) :
    2^(n/100) < X := by
  by_contra! hx
  have hn' : 2^80 ≤ N := by omega
  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left
    (top_lower (u := 2*u) (by omega)) 2) (Nat.pow_le_pow_left (bot_lower u) 2)
  rw [mul_pow,Nat.mul_assoc] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ h)
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (bot_upper (2*u)) 2) (Nat.pow_le_pow_left (top_upper u) 2))
    (small_charge hn' he)) (charge_le hn' he)) (Nat.pow_le_pow_left hx 8)
  have swap (a b c d e f : ℕ) :
      a * (b * c * d * e * f) = b * (a * c * d) * e * f := by ac_rfl
  rw [swap] at h2
  have h4 := h2.trans h3
  simp only [← pow_mul, ← pow_add] at h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

end TaylorGalois.Primes.Five

