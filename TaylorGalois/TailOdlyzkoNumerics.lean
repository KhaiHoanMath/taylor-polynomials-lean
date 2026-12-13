import TaylorGalois.Odlyzko.Numerics.Integrability
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Exact numerical estimates for a root-discriminant margin above twenty-one -/

noncomputable section
namespace TaylorGalois.Tail
open MeasureTheory Set NumberField.Odlyzko

theorem eleven_twentieths_lt_eulerMascheroni :
    (11/20:ℝ) < Real.eulerMascheroniConstant := by
  have hlog : Real.log (2:ℝ) < 139/200 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤139/200) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hh : (161/40:ℝ) < (harmonic 31 : ℝ) := by norm_num
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  unfold Real.eulerMascheroniSeq at h
  norm_num only [Nat.cast_ofNat] at h
  have hl : Real.log (32:ℝ) = 5*Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  rw [hl] at h
  linarith

theorem odlyzko_log_margin :
    Real.log (43/2) + 1/100 <
      Real.eulerMascheroniConstant + Real.log (4*Real.pi) := by
  have hlog : Real.log (1075/628:ℝ) < 27/50 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤27/50) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hp : Real.log (314/25:ℝ) < Real.log (4*Real.pi) :=
    Real.strictMonoOn_log (by norm_num)
      (by change 0 < 4*Real.pi; positivity) (by nlinarith [Real.pi_gt_d2])
  have he : Real.log (43/2:ℝ)-Real.log (314/25) = Real.log (1075/628) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith [eleven_twentieths_lt_eulerMascheroni]

end TaylorGalois.Tail
