import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical margins for the explicit progression sieve

The exact manuscript onset has `log n ≥ 60` and `Q ≤ 5 log n`.
These elementary inequalities put every small-block progression in the
uniform range of the sharp interval sieve. No prime-distribution estimate
is assumed in this module.
-/

namespace TaylorGalois.Primes.NumericalLoss

theorem exp_half_ge_log_multiple {t : ℝ} (ht : 60 ≤ t) :
    600000 * t ≤ Real.exp (t / 2) := by
  have ht0 : 0 ≤ t := by linarith
  have hp : (60 : ℝ) ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ (by norm_num) ht 8
  have hp' := mul_le_mul_of_nonneg_right hp ht0
  rw [← pow_succ] at hp'
  have he := Real.pow_div_factorial_le_exp (t / 2) (by linarith : 0 ≤ t / 2) 9
  norm_num [div_pow] at hp' he
  nlinarith

theorem sqrt_ge_log_multiple {n : ℝ} (hn : Real.exp 60 ≤ n) :
    600000 * Real.log n ≤ Real.sqrt n := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hlog : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  simpa only [Real.exp_half, Real.exp_log hn0] using exp_half_ge_log_multiple hlog

/-- The interval-to-modulus ratio is at least 15000 uniformly over all
small block prime divisors. The real statement also handles integer
parameters without any floor-rounding loss. -/
theorem block_interval_ratio {n Q ell kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : 0 < ell)
    (hQlog : Q ≤ 5 * Real.log n) (hellsqrt : ell ≤ Real.sqrt n)
    (hkappa : 1 / 8 ≤ kappa) :
    15000 ≤ (kappa * n) / (Q * ell) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hlog0 : 0 ≤ Real.log n := by linarith [hQ, hQlog]
  have hQell : Q * ell ≤ 5 * Real.log n * Real.sqrt n :=
    mul_le_mul hQlog hellsqrt hell.le (by positivity)
  have hs := sqrt_ge_log_multiple hn
  have hss : (600000 * Real.log n) * Real.sqrt n ≤ n := by
    simpa only [← pow_two, Real.sq_sqrt hn0.le] using
      mul_le_mul_of_nonneg_right hs hs0
  have hk : n / 8 ≤ kappa * n := by nlinarith
  apply (le_div_iff₀ (mul_pos hQ hell)).2
  nlinarith

end TaylorGalois.Primes.NumericalLoss
