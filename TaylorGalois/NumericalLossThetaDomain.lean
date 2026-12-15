import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact domain of the remaining progression theta estimate

The piecewise cutoff below is the one used by the BMOR input in the
manuscript. Its comparison with the manuscript's exponential threshold is
proved here. Consequently both ends of the wider prime window lie in the
specified domain. This module asserts no prime-distribution estimate.
-/

open scoped BigOperators

namespace TaylorGalois.Primes.NumericalLoss

/-- The explicit starting point of the remaining BMOR theta estimate. -/
noncomputable def bmorCutoff (Q : ℕ) : ℝ :=
  if Q ≤ 100000 then 8000000000
  else Real.exp ((3/100)*Real.sqrt Q*(Real.log Q)^3)

/-- The degree-nine exponential Taylor polynomial already gives the
cubic margin needed for the large-modulus cutoff, uniformly from 11. -/
theorem exp_half_ge_bmor_cubic {t : ℝ} (ht : 11 ≤ t) :
    (3/20 : ℝ)*t^3 ≤ Real.exp (t/2) := by
  have hpoly (u : ℝ) (hu : 0 ≤ u) :
      (3/20 : ℝ)*(u+11)^3 ≤
        ∑ i ∈ Finset.range 10, ((u+11)/2)^i/(i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hp := hpoly (t-11) (sub_nonneg.mpr ht)
  simp only [sub_add_cancel] at hp
  exact hp.trans (Real.sum_le_exp_of_nonneg (by linarith only [ht]) 10)

private theorem log_hundred_thousand_gt_eleven :
    (11 : ℝ) < Real.log 100000 := by
  rw [show (100000 : ℝ) = 2^5*5^5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

/-- The BMOR large-modulus exponent fits below `Q/5` at its exact
branch boundary. -/
theorem bmor_exponent_le_fifth {Q : ℝ} (hQ : 100000 < Q) :
    (3/100 : ℝ)*Real.sqrt Q*(Real.log Q)^3 ≤ Q/5 := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have ht : 11 ≤ Real.log Q :=
    log_hundred_thousand_gt_eleven.le.trans (Real.log_le_log (by norm_num) hQ.le)
  have hroot : (3/20 : ℝ)*(Real.log Q)^3 ≤ Real.sqrt Q := by
    simpa only [Real.exp_half, Real.exp_log hQ0] using exp_half_ge_bmor_cubic ht
  have hscaled := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg Q)
  calc
    (3/100 : ℝ)*Real.sqrt Q*(Real.log Q)^3 =
        (Real.sqrt Q*((3/20)*(Real.log Q)^3))/5 := by ring
    _ ≤ (Real.sqrt Q*Real.sqrt Q)/5 :=
      div_le_div_of_nonneg_right hscaled (by norm_num)
    _ = Q/5 := by rw [← pow_two, Real.sq_sqrt hQ0.le]

private theorem bmor_small_cutoff_le_exp_sixty :
    (8000000000 : ℝ) ≤ Real.exp 60 := by
  have h := Real.pow_div_factorial_le_exp (60 : ℝ) (by norm_num) 9
  norm_num at h
  linarith only [h]

/-- The original exponential onset dominates both branches of the exact
BMOR cutoff, without a change to its numerical constants. -/
theorem bmor_cutoff_le_exp_threshold (Q : ℕ) :
    bmorCutoff Q ≤ Real.exp (max 60 ((Q : ℝ)/5)) := by
  unfold bmorCutoff
  split_ifs with hQ
  · exact bmor_small_cutoff_le_exp_sixty.trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
  · have hQR : (100000 : ℝ) < Q := by exact_mod_cast Nat.lt_of_not_ge hQ
    exact Real.exp_le_exp.mpr ((bmor_exponent_le_fifth hQR).trans (le_max_right _ _))

/-- Both endpoints of the wider window lie in the BMOR domain at the
manuscript onset and the arithmetic profile's `kappa ≥ 3/16` margin. -/
theorem bmor_wide_window_domain (Q : ℕ) {n kappa : ℝ}
    (hn : Real.exp (max 60 ((Q : ℝ)/5)) ≤ n) (hkappa : 3/16 ≤ kappa) :
    bmorCutoff Q ≤ 6*kappa*n ∧ bmorCutoff Q ≤ 7*kappa*n := by
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  have hcut : bmorCutoff Q ≤ n := (bmor_cutoff_le_exp_threshold Q).trans hn
  constructor
  · exact hcut.trans (le_mul_of_one_le_left hn0.le (by linarith only [hkappa]))
  · exact hcut.trans (le_mul_of_one_le_left hn0.le (by linarith only [hkappa]))

/-- The same domain check in terms of the logarithmic margins already
extracted from `PrimeSupply.threshold`. -/
theorem bmor_wide_window_domain_of_log_bounds (Q : ℕ) {n kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQlog : (Q : ℝ) ≤ 5*Real.log n)
    (hkappa : 3/16 ≤ kappa) :
    bmorCutoff Q ≤ 6*kappa*n ∧ bmorCutoff Q ≤ 7*kappa*n := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hlog : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have hmax : max 60 ((Q : ℝ)/5) ≤ Real.log n :=
    max_le hlog (by linarith only [hQlog])
  have honset : Real.exp (max 60 ((Q : ℝ)/5)) ≤ n := by
    simpa only [Real.exp_log hn0] using Real.exp_le_exp.mpr hmax
  exact bmor_wide_window_domain Q honset hkappa

end TaylorGalois.Primes.NumericalLoss
