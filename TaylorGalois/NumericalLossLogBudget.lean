import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The logarithmic denominator margin for the progression sieve

At the exact manuscript onset, `log n ≥ 60` and `Q ≤ 5 log n`.
For every real `5 ≤ ell ≤ sqrt n` and `kappa ≥ 1/8`, the logarithmic
factor in the interval Brun--Titchmarsh bound has enough room to give
the precise `2/3` smaller-block loss. All inequalities are proved here
from the elementary exponential series, without prime-distribution inputs.
-/

namespace TaylorGalois.Primes.NumericalLoss

theorem exp_quarter_ge_log_multiple {t : ℝ} (ht : 60 ≤ t) :
    400*t ≤ Real.exp (t/4) := by
  have ht0 : 0 ≤ t := by linarith
  have hp : (60 : ℝ)^7 ≤ t^7 := pow_le_pow_left₀ (by norm_num) ht 7
  have hp' := mul_le_mul_of_nonneg_right hp ht0
  rw [← pow_succ] at hp'
  have he := Real.pow_div_factorial_le_exp (t/4) (by linarith : 0 ≤ t/4) 8
  norm_num [div_pow] at hp' he
  nlinarith

theorem exp_sixth_ge_log_multiple {t : ℝ} (ht : 60 ≤ t) :
    40*t ≤ Real.exp (t/6) := by
  have ht0 : 0 ≤ t := by linarith
  have hp : (60 : ℝ)^7 ≤ t^7 := pow_le_pow_left₀ (by norm_num) ht 7
  have hp' := mul_le_mul_of_nonneg_right hp ht0
  rw [← pow_succ] at hp'
  have he := Real.pow_div_factorial_le_exp (t/6) (by linarith : 0 ≤ t/6) 8
  norm_num [div_pow] at hp' he
  nlinarith

/-- Small prime divisors leave at least three quarters of the main logarithm. -/
theorem block_log_ratio_small {n Q ell kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : 0 < ell)
    (hQlog : Q ≤ 5*Real.log n) (hell10 : ell ≤ 10)
    (hkappa : 1/8 ≤ kappa) :
    3*Real.log n/4 ≤ Real.log ((kappa*n)/(Q*ell)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 ≤ Real.log n := by linarith
  have hD : 0 < Q*ell := mul_pos hQ hell
  have hk0 : 0 < kappa := by linarith
  have hratio : 0 < (kappa*n)/(Q*ell) := div_pos (mul_pos hk0 hn0) hD
  have hQell : Q*ell ≤ 50*Real.log n := by
    have h := mul_le_mul hQlog hell10 hell.le (by positivity)
    nlinarith
  have he := exp_quarter_ge_log_multiple ht
  have hprod : Real.exp (3*Real.log n/4)*(400*Real.log n) ≤ n := calc
    _ ≤ Real.exp (3*Real.log n/4)*Real.exp (Real.log n/4) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = n := by
      rw [← Real.exp_add, show 3*Real.log n/4+Real.log n/4=Real.log n by ring,
        Real.exp_log hn0]
  have hscaled := mul_le_mul_of_nonneg_left hQell
    (Real.exp_pos (3*Real.log n/4)).le
  have hk : n/8 ≤ kappa*n := by
    have h := mul_le_mul_of_nonneg_right hkappa hn0.le
    nlinarith
  apply (Real.le_log_iff_exp_le hratio).mpr
  apply (le_div_iff₀ hD).mpr
  nlinarith

/-- The square-root divisor range leaves at least one third of the main logarithm. -/
theorem block_log_ratio_sqrt {n Q ell kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : 0 < ell)
    (hQlog : Q ≤ 5*Real.log n) (hellsqrt : ell ≤ Real.sqrt n)
    (hkappa : 1/8 ≤ kappa) :
    Real.log n/3 ≤ Real.log ((kappa*n)/(Q*ell)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 ≤ Real.log n := by linarith
  have hD : 0 < Q*ell := mul_pos hQ hell
  have hk0 : 0 < kappa := by linarith
  have hratio : 0 < (kappa*n)/(Q*ell) := div_pos (mul_pos hk0 hn0) hD
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hQell : Q*ell ≤ 5*Real.log n*Real.sqrt n :=
    mul_le_mul hQlog hellsqrt hell.le (by positivity)
  have he := exp_sixth_ge_log_multiple ht
  have hfirst : Real.exp (Real.log n/3)*(40*Real.log n) ≤ Real.sqrt n := calc
    _ ≤ Real.exp (Real.log n/3)*Real.exp (Real.log n/6) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.sqrt n := by
      rw [← Real.exp_add, show Real.log n/3+Real.log n/6=Real.log n/2 by ring,
        Real.exp_half, Real.exp_log hn0]
  have hprod : (Real.exp (Real.log n/3)*(40*Real.log n))*Real.sqrt n ≤ n := by
    simpa only [← pow_two, Real.sq_sqrt hn0.le] using
      mul_le_mul_of_nonneg_right hfirst hs0
  have hscaled := mul_le_mul_of_nonneg_left hQell
    (Real.exp_pos (Real.log n/3)).le
  have hk : n/8 ≤ kappa*n := by
    have h := mul_le_mul_of_nonneg_right hkappa hn0.le
    nlinarith
  apply (Real.le_log_iff_exp_le hratio).mpr
  apply (le_div_iff₀ hD).mpr
  nlinarith

/-- The exact denominator budget needed for the smaller-block loss.
Real parameters include all integer prime divisors without rounding loss. -/
theorem block_log_budget {n Q ell kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : 5 ≤ ell)
    (hQlog : Q ≤ 5*Real.log n) (hellsqrt : ell ≤ Real.sqrt n)
    (hkappa : 1/8 ≤ kappa) :
    3*Real.log n ≤ (ell-1)*Real.log ((kappa*n)/(Q*ell)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  rcases le_total ell 10 with hsmall | hlarge
  · have h := block_log_ratio_small hn hQ (by linarith) hQlog hsmall hkappa
    calc
      3*Real.log n = 4*(3*Real.log n/4) := by ring
      _ ≤ (ell-1)*(3*Real.log n/4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (ell-1)*Real.log ((kappa*n)/(Q*ell)) :=
        mul_le_mul_of_nonneg_left h (by linarith)
  · have h := block_log_ratio_sqrt hn hQ (by linarith) hQlog hellsqrt hkappa
    calc
      3*Real.log n = 9*(Real.log n/3) := by ring
      _ ≤ (ell-1)*(Real.log n/3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (ell-1)*Real.log ((kappa*n)/(Q*ell)) :=
        mul_le_mul_of_nonneg_left h (by linarith)

/-- The sharp coefficient-two interval sieve is at most two thirds of
`kappa*n/(phi*log n)` throughout the manuscript's small-divisor range. -/
theorem block_brun_titchmarsh_budget {n Q ell kappa phi : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (hell : 5 ≤ ell)
    (hQlog : Q ≤ 5*Real.log n) (hellsqrt : ell ≤ Real.sqrt n)
    (hkappa : 1/8 ≤ kappa) (hphi : 0 < phi) :
    2*(kappa*n)/(phi*(ell-1)*Real.log ((kappa*n)/(Q*ell))) ≤
      (2/3)*(kappa*n/(phi*Real.log n)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have htpos : 0 < Real.log n := by linarith
  have hkpos : 0 < kappa := by linarith
  have hbudget := block_log_budget hn hQ hell hQlog hellsqrt hkappa
  have hscaled := mul_le_mul_of_nonneg_left hbudget hphi.le
  calc
    _ ≤ 2*(kappa*n)/(phi*(3*Real.log n)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    _ = (2/3)*(kappa*n/(phi*Real.log n)) := by ring

end TaylorGalois.Primes.NumericalLoss
