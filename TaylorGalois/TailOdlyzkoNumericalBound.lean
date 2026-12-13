import TaylorGalois.TailOdlyzkoIntegral
import TaylorGalois.TailOdlyzkoNumerics
import TaylorGalois.Odlyzko.ExplicitFormula.RegularizedPoitouEstimateLimit

/-!
# Numerical consequences of the Poitou explicit formula

The Poitou inequality at scale `1/100` implies a root-discriminant margin
above twenty-one. `TailOdlyzko` supplies its analytic input unconditionally.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField NumberField.InfinitePlace NumberField.Odlyzko Module

theorem totallyComplex_discr_margin_numeric
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hn : 100000 ≤ finrank ℚ K)
    (hbound : RegularizedRightVerticalLowerBound K (1/100) 2) :
    (43/2:ℝ)^finrank ℚ K < ((discr K).natAbs : ℝ) := by
  have hn' : (100000:ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
  have hnpos : (0:ℝ) < finrank ℚ K := by linarith
  have hp := poitouEstimate_of_regularizedRightVerticalLowerBound
    K (y := 1/100) (σ := 2) (by norm_num) (by norm_num)
    hbound
  have hi := archimedeanIntegral_le_two_sq (1/100)
  have hc : 12*Real.pi/(5*(finrank ℚ K:ℝ)*(1/100)) ≤ 48/5000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_le_four]
  have hl : Real.log (43/2) < Real.log |(discr K:ℝ)|/(finrank ℚ K:ℝ) := by
    linarith [odlyzko_log_margin]
  have hm := (lt_div_iff₀ hnpos).mp hl
  have hd : (0:ℝ) < ((discr K).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  apply (Real.log_lt_log_iff (by positivity) hd).mp
  rw [Real.log_pow]
  have he : ((discr K).natAbs:ℝ) = |(discr K:ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [he]
  nlinarith

theorem twentyone_pow_surplus_le_margin {r C : ℕ} (h : 200*C ≤ r) :
    (21:ℝ)^(r+C) ≤ (43/2:ℝ)^r := by
  let d := r-200*C
  have hr : r = 200*C+d := by dsimp [d]; omega
  have hb : (21:ℝ)^(201*C) ≤ (43/2:ℝ)^(200*C) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by norm_num : (21:ℝ)^201 ≤ (43/2:ℝ)^200) C
  rw [hr, show 200*C+d+C=201*C+d by omega, pow_add, pow_add]
  exact mul_le_mul hb
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (21:ℝ)≤43/2) d)
    (by positivity) (by positivity)

theorem totallyComplex_degree_bound_of_discr_le_numeric
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hbound : RegularizedRightVerticalLowerBound K (1/100) 2)
    {C : ℕ} (hd : ((discr K).natAbs:ℝ) ≤ (21:ℝ)^(finrank ℚ K+C)) :
    finrank ℚ K ≤ 99999+200*C := by
  by_contra! hn
  have hl := totallyComplex_discr_margin_numeric K (by omega) hbound
  exact (twentyone_pow_surplus_le_margin (by omega : 200*C≤finrank ℚ K)).not_gt
    (hl.trans_le hd)

end TaylorGalois.Tail
