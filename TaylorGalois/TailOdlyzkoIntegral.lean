import TaylorGalois.Odlyzko.Numerics.Integrability
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # A global quadratic bound for the Poitou archimedean integral -/

noncomputable section
namespace TaylorGalois.Tail
open MeasureTheory Set NumberField.Odlyzko

theorem archimedeanIntegral_le_two_sq (y : ℝ) :
    archimedeanIntegral y ≤ 2*y^2 := by
  have hpint : IntegrableOn (fun x : ℝ => x^2*Real.exp (-x)) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 3) (by norm_num)
    simpa only [show (3:ℝ)-1=2 by norm_num, Real.rpow_two, mul_comm] using h
  have hgamma : Real.Gamma (3:ℝ) = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  have hpval : (∫ x : ℝ in Ioi 0, x^2*Real.exp (-x)) = 2 := by
    have h := Real.Gamma_eq_integral (s := 3) (by norm_num)
    simpa only [show (3:ℝ)-1=2 by norm_num, Real.rpow_two, mul_comm, hgamma]
      using h.symm
  have hnear : (∫ x : ℝ in Ioc 0 1, archimedeanIntegrand y x) ≤ y^2/10 := by
    calc
      _ ≤ ∫ x : ℝ in Ioc 0 1, y^2/5*x := by
        apply integral_mono_ae (integrableOn_archimedeanIntegrand_Ioc_zero_one y)
          ((by fun_prop : Continuous (fun x : ℝ => y^2/5*x)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact archimedeanIntegrand_le_linear hx.1
      _ = y^2/10 := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
        norm_num [integral_id]
        ring
  have hpoint {x : ℝ} (hx : 1 < x) :
      archimedeanIntegrand y x ≤ (8/15*y^2)*(x^2*Real.exp (-x)) := by
    have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
    unfold archimedeanIntegrand
    calc
      _ ≤ ((y*x)^2/5)/Real.sinh x :=
        div_le_div_of_nonneg_right (one_sub_tartarTestFunction_le_sq_div_five (y*x)) hs.le
      _ = (y^2/5*x^2)*(1/Real.sinh x) := by ring
      _ ≤ (y^2/5*x^2)*((8/3)*Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (one_div_sinh_le_exp_tail hx.le) (by positivity)
      _ = _ := by ring
  have htail : (∫ x : ℝ in Ioi 1, archimedeanIntegrand y x) ≤ 16/15*y^2 := by
    calc
      _ ≤ ∫ x : ℝ in Ioi 1, (8/15*y^2)*(x^2*Real.exp (-x)) := by
        apply integral_mono_ae (integrableOn_archimedeanIntegrand_Ioi_one y)
          ((hpint.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hpoint hx
      _ = (8/15*y^2)*(∫ x : ℝ in Ioi 1, x^2*Real.exp (-x)) := integral_const_mul _ _
      _ ≤ (8/15*y^2)*(∫ x : ℝ in Ioi 0, x^2*Real.exp (-x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_mono_set hpint (Filter.Eventually.of_forall (fun x => by positivity))
          (Filter.Eventually.of_forall (fun x hx => lt_trans zero_lt_one hx))
      _ = 16/15*y^2 := by rw [hpval]; ring
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by simp
  rw [archimedeanIntegral, ← hu, setIntegral_union (by simp) measurableSet_Ioi
    (integrableOn_archimedeanIntegrand_Ioc_zero_one y)
    (integrableOn_archimedeanIntegrand_Ioi_one y)]
  nlinarith [sq_nonneg y]

end TaylorGalois.Tail
