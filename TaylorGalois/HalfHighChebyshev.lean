import TaylorGalois.FactorialNagura
import TaylorGalois.WindowWeights
import TaylorGalois.WindowHighVal

/-!
# Sharper bounds for the Chebyshev factorial ratio

The ratio `N! (N/30)! / ((N/2)! (N/3)! (N/5)!)` has logarithmic
growth `(7 log 2 / 15 + 3 log 3 / 10 + log 5 / 6) N`.  Stirling's
inequalities and exact logarithm bounds place this between 1.328 and
1.331 bits per endpoint, with a polynomial error that also covers every
rounding of the endpoint.  The statements below are inequalities of
natural numbers; the real logarithms are used only in their proofs.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias
open TaylorGalois.Factorial.Nagura

/-- Chebyshev's factorial ratio at an arbitrary natural endpoint. -/
def cheb (N : ℕ) : Ratio :=
  ⟨N.factorial * (N / 30)!, (N / 2)! * (N / 3)! * (N / 5)!, by positivity, by positivity⟩

private noncomputable def rate : ℝ :=
  7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

private theorem rate_lower : 1328 / 1000 * Real.log 2 ≤ rate := by
  unfold rate
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private theorem rate_upper : rate ≤ 1331 / 1000 * Real.log 2 := by
  unfold rate
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log_ratio (N : ℕ) :
    Real.log ((cheb N).a : ℝ) - Real.log ((cheb N).b : ℝ) =
      Real.log (N.factorial : ℝ) + Real.log ((N / 30)! : ℝ) -
        Real.log ((N / 2)! : ℝ) - Real.log ((N / 3)! : ℝ) -
          Real.log ((N / 5)! : ℝ) := by
  simp only [cheb, Nat.cast_mul]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  ring

private theorem log_bounds {N : ℕ} (hN : 30 ≤ N) :
    rate * N - 5 / 2 * Real.log N - 3 ≤
        Real.log ((cheb N).a : ℝ) - Real.log ((cheb N).b : ℝ) ∧
      Real.log ((cheb N).a : ℝ) - Real.log ((cheb N).b : ℝ) ≤
        rate * N + 4 * Real.log N + 2 := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h1l := log_fact_ge N
  have h1u := log_fact_le N
  have h30l := fl_lower N 30 (by norm_num) hN
  have h30u := fl_upper N 30 (by norm_num) hN
  have h2l := fl_lower N 2 (by norm_num) (by omega)
  have h2u := fl_upper N 2 (by norm_num) (by omega)
  have h3l := fl_lower N 3 (by norm_num) (by omega)
  have h3u := fl_upper N 3 (by norm_num) (by omega)
  have h5l := fl_lower N 5 (by norm_num) (by omega)
  have h5u := fl_upper N 5 (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat] at h30l h30u h2l h2u h3l h3u h5l h5u
  rw [Real.log_div hpos.ne' (by norm_num), h30] at h30l h30u
  rw [Real.log_div hpos.ne' (by norm_num)] at h2l h2u h3l h3u h5l h5u
  rw [log_ratio]
  unfold rate
  constructor <;> nlinarith

private theorem log_error {N : ℕ} (hN : 30 ≤ N) :
    Real.log N ≤ Real.log ((N : ℝ) + 1) ∧
      1 / 2 ≤ Real.log ((N : ℝ) + 1) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  constructor
  · exact Real.log_le_log hpos (by linarith)
  · have hn : (2 : ℝ) ≤ N + 1 := by exact_mod_cast (show 2 ≤ N + 1 by omega)
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn
    linarith [Real.log_two_gt_d9]

private theorem lower_large {N : ℕ} (hN : 30 ≤ N) :
    2 ^ (1328 * N / 1000) * (cheb N).b ≤ (N + 1) ^ 10 * (cheb N).a := by
  have hl := (log_bounds hN).1
  obtain ⟨hlog, hhalf⟩ := log_error hN
  have hr := mul_le_mul_of_nonneg_right rate_lower (Nat.cast_nonneg N)
  have hk : ((1328 * N / 1000 : ℕ) : ℝ) ≤ (1328 : ℝ) * N / 1000 := by
    exact_mod_cast (Nat.cast_div_le (m := 1328 * N) (n := 1000) (α := ℝ))
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he := mul_le_mul_of_nonneg_right hk htwo
  have ha : (0 : ℝ) < (cheb N).a := by exact_mod_cast (cheb N).ha
  have hb : (0 : ℝ) < (cheb N).b := by exact_mod_cast (cheb N).hb
  have h : (2 : ℝ) ^ (1328 * N / 1000) * (cheb N).b ≤
      ((N : ℝ) + 1) ^ 10 * (cheb N).a := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hb.ne', Real.log_mul (by positivity) ha.ne',
      Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith
  exact_mod_cast h

private theorem upper_large {N : ℕ} (hN : 30 ≤ N) :
    (cheb N).a ≤ 2 ^ (1331 * N / 1000) * (N + 1) ^ 10 * (cheb N).b := by
  have hu := (log_bounds hN).2
  obtain ⟨hlog, hhalf⟩ := log_error hN
  have hr := mul_le_mul_of_nonneg_right rate_upper (Nat.cast_nonneg N)
  have hkn : 1331 * N < 1000 * (1331 * N / 1000 + 1) :=
    Nat.lt_mul_div_succ _ (by decide)
  have hk : (1331 : ℝ) * N / 1000 ≤ ((1331 * N / 1000 : ℕ) : ℝ) + 1 := by
    have hkn' : (1331 : ℝ) * N < 1000 * (((1331 * N / 1000 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hkn
    linarith
  have he := mul_le_mul_of_nonneg_right hk
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have ha : (0 : ℝ) < (cheb N).a := by exact_mod_cast (cheb N).ha
  have hb : (0 : ℝ) < (cheb N).b := by exact_mod_cast (cheb N).hb
  have h : ((cheb N).a : ℝ) ≤ (2 : ℝ) ^ (1331 * N / 1000) *
      ((N : ℝ) + 1) ^ 10 * (cheb N).b := by
    apply (Real.log_le_log_iff ha (by positivity)).mp
    rw [Real.log_mul (by positivity) hb.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_two_lt_d9]
  exact_mod_cast h

set_option maxRecDepth 4000 in
private theorem small_bounds : ∀ N : Fin 30,
    2 ^ (1328 * N.val / 1000) * (cheb N.val).b ≤ (N.val + 1) ^ 10 * (cheb N.val).a ∧
      (cheb N.val).a ≤ 2 ^ (1331 * N.val / 1000) * (N.val + 1) ^ 10 * (cheb N.val).b := by
  decide +kernel

/-- A lower crossed bound with only a tenth-power rounding loss. -/
theorem cheb_lower_tight (N : ℕ) :
    2 ^ (1328 * N / 1000) * (cheb N).b ≤ (N + 1) ^ 10 * (cheb N).a := by
  by_cases hN : 30 ≤ N
  · exact lower_large hN
  · exact (small_bounds ⟨N, by omega⟩).1

/-- An upper crossed bound with only a tenth-power rounding loss. -/
theorem cheb_upper_tight (N : ℕ) :
    (cheb N).a ≤ 2 ^ (1331 * N / 1000) * (N + 1) ^ 10 * (cheb N).b := by
  by_cases hN : 30 ≤ N
  · exact upper_large hN
  · exact (small_bounds ⟨N, by omega⟩).2

private theorem factorial_val {p N : ℕ} (hp : p.Prime) (hN : N < p ^ 2) :
    N.factorial.factorization p = N / p := by
  by_cases hzero : N = 0
  · simp [hzero]
  rw [factorization_factorial hp (log_lt_of_lt_pow hzero hN)]
  simp

/-- Above the square root, the valuation is exactly the 30-periodic slope. -/
theorem cheb_v_large {p N : ℕ} (hp : p.Prime) (hN : N < p ^ 2) :
    Ratio.v p (cheb N) = High.slope (N / p) := by
  simp only [Ratio.v, cheb, factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
    factorization_mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _))
      (factorial_ne_zero _), Finsupp.add_apply, Nat.cast_add]
  rw [factorial_val hp hN,
    factorial_val hp ((Nat.div_le_self N 30).trans_lt hN),
    factorial_val hp ((Nat.div_le_self N 2).trans_lt hN),
    factorial_val hp ((Nat.div_le_self N 3).trans_lt hN),
    factorial_val hp ((Nat.div_le_self N 5).trans_lt hN)]
  simp only [High.slope, Nat.div_div_eq_div_mul]
  rw [mul_comm 30 p, mul_comm 2 p, mul_comm 3 p, mul_comm 5 p]
  omega

end TaylorGalois.Primes.HalfHigh
