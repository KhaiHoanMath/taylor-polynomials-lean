import TaylorGalois.WindowThreeKernel
import TaylorGalois.WindowError
import TaylorGalois.SekiPrimorial

/-!
# The cost of the five-step error bound for the mod-three character
-/

namespace TaylorGalois.Primes.Three
open Nat Finset Bias

def cost (n : ℕ) :=
  small n ^ 3 * primorial (n/29) * primorial (n/38) * primorial (n/59) *
    primorial (n/380) * primorial (n/2000)^3

theorem cost_pos (n : ℕ) : 0 < cost n := by
  unfold cost
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (pow_pos (small_pos n) 3) (primorial_pos _)) (primorial_pos _)) (primorial_pos _))
      (primorial_pos _)) (pow_pos (primorial_pos _) _)

private theorem prim_val {p n : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    (if j ≤ n/p then (1:ℤ) else 0) ≤ ((primorial (n/j)).factorization p : ℤ) := by
  split
  · rename_i h
    have hle : p ≤ n/j := by
      rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp h
    norm_cast
    apply (hp.dvd_iff_one_le_factorization (primorial_ne_zero _)).mp
    exact dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  · exact Int.natCast_nonneg _

theorem cost_val {p : ℕ} (hp : p.Prime) (n : ℕ) :
    3*((small n).factorization p : ℤ) + envelope (n/p) ≤ ((cost n).factorization p : ℤ) := by
  have := prim_val (n := n) hp (by decide : 0 < 29)
  have := prim_val (n := n) hp (by decide : 0 < 38)
  have := prim_val (n := n) hp (by decide : 0 < 59)
  have := prim_val (n := n) hp (by decide : 0 < 380)
  have hl := prim_val (n := n) hp (by decide : 0 < 2000)
  have h₁ := (pow_pos (small_pos n) 3).ne'
  have h₂ := mul_ne_zero h₁ (primorial_ne_zero (n/29))
  have h₃ := mul_ne_zero h₂ (primorial_ne_zero (n/38))
  have h₄ := mul_ne_zero h₃ (primorial_ne_zero (n/59))
  have h₅ := mul_ne_zero h₄ (primorial_ne_zero (n/380))
  rw [cost, factorization_mul h₅ (pow_pos (primorial_pos _) _).ne',
    factorization_mul h₄ (primorial_ne_zero _), factorization_mul h₃ (primorial_ne_zero _),
    factorization_mul h₂ (primorial_ne_zero _), factorization_mul h₁ (primorial_ne_zero _)]
  simp only [factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, envelope]
  by_cases h : 2000 ≤ n/p <;> simp only [h, if_true, if_false] at hl ⊢ <;> omega

private theorem growth (k : ℕ) (hk : 80 ≤ k) : (20000 * (k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem power_small {n : ℕ} (h : 2^80 ≤ n) :
    n ^ (18*(sqrt n+1) + 26) ≤ 2^(n/1000) := by
  let s := sqrt n
  let k := log 2 n
  have hk : 80 ≤ k := Nat.le_log_of_pow_le (by decide) h
  have hl : 20000 * (k+1) ≤ s := Nat.le_sqrt'.mpr
    ((growth k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hs : s^2 ≤ n := Nat.sqrt_le' n
  have hb : (k+1) * (18*(s+1) + 26) ≤ n/1000 := by
    have hm := Nat.mul_le_mul hl (show 18*(s+1) + 26 ≤ 20*s by omega)
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm, hs]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem cost_le {n : ℕ} (h : 2^80 ≤ n) :
    cost n * (n+1)^13 ≤ 2^(133*n/1000) := by
  have h₀ : small n ^ 3 * (n+1)^13 ≤ 2^(n/1000) := by
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (small_le (by omega : 0 < n)) 3)
      (Nat.pow_le_pow_left (show n+1 ≤ n^2 by nlinarith [show 2 ≤ n by omega]) 13)) ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, show 6 * (sqrt n+1) * 3 = 18*(sqrt n+1) by ring]
    exact power_small h
  have h₁ := primorial_refined (show 2^60 ≤ n/29 by omega)
  have h₂ := primorial_refined (show 2^60 ≤ n/38 by omega)
  have h₃ := primorial_refined (show 2^60 ≤ n/59 by omega)
  have h₄ := primorial_refined (show 2^60 ≤ n/380 by omega)
  have h₅ := primorial_refined (show 2^60 ≤ n/2000 by omega)
  have hb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul h₀ h₁) h₂) h₃) h₄) (Nat.pow_le_pow_left h₅ 3)
  unfold cost
  simp only [mul_right_comm _ _ ((n+1)^13)]
  refine hb.trans ?_
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TaylorGalois.Primes.Three
