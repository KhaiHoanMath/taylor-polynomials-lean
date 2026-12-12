import TaylorGalois.PrimeSupplyQuantitative
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Mellin transform of the ideal-counting error

Cut the error function off on `(-∞, 1]`. A power saving then makes
its Mellin transform holomorphic on an open half-plane containing
the line required by the prime ideal argument.
-/

namespace TaylorGalois.PrimeZeta
open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField Set MeasureTheory

noncomputable section
variable (K : Type*) [Field K] [NumberField K] {c δ : ℝ}

def countError (c : ℝ) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator fun x => ((idealCount K x - c * x : ℝ) : ℂ)

private theorem countError_local (c : ℝ) :
    LocallyIntegrableOn (countError K c) (Ioi 0) := by
  have h : LocallyIntegrable (fun x : ℝ => idealCount K x - c * x) :=
    (idealCount_mono K).locallyIntegrable.sub (continuous_const.mul continuous_id).locallyIntegrable
  apply LocallyIntegrable.locallyIntegrableOn
  apply LocallyIntegrable.indicator _ measurableSet_Ioi
  exact h.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun x => (Complex.norm_real _).le)

private theorem countError_top
    (hg : (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ))) :
    countError K c =O[atTop] (fun x : ℝ => x ^ (-(δ - 1))) := by
  apply IsBigO.of_norm_left
  refine hg.norm_left.congr' ?_ (by simp [neg_sub])
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [countError, indicator_of_mem (mem_Ioi.mpr hx), Complex.norm_real]

private theorem countError_zero (c b : ℝ) :
    countError K c =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine (isBigO_zero _ _ (E' := ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
  exact (indicator_of_notMem (notMem_Ioi.mpr (le_of_lt (mem_Iio.mp hx))) _).symm

theorem errorMellin_convergent
    (hg : (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ)))
    {s : ℂ} (hs : 1 - δ < s.re) :
    MellinConvergent (countError K c) (-s) := by
  exact mellinConvergent_of_isBigO_rpow (countError_local K c)
    (countError_top K hg) (by rw [Complex.neg_re]; linarith)
    (countError_zero K c ((-s).re - 1)) (by linarith)

theorem errorMellin_analytic
    (hg : (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ)))
    {s : ℂ} (hs : 1 - δ < s.re) :
    AnalyticAt ℂ (fun z : ℂ => mellin (countError K c) (-z)) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  have hz' : 1 - δ < z.re := hz
  have hd : DifferentiableAt ℂ (mellin (countError K c)) (-z) :=
    mellin_differentiableAt_of_isBigO_rpow (countError_local K c)
      (countError_top K hg) (by rw [Complex.neg_re]; linarith)
      (countError_zero K c ((-z).re - 1)) (by linarith)
  exact hd.comp z (differentiableAt_id.neg)

end
end TaylorGalois.PrimeZeta
