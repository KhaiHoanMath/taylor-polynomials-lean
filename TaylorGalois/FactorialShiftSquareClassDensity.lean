import TaylorGalois.FactorialShiftSquareClassFibers
import TaylorGalois.Frequency
import Mathlib.Analysis.Real.Sqrt

/-!
# Fixed consecutive-product square classes have density zero

The finite divisor/square parameterization proves this without the
Erdős–Selfridge theorem. In a density argument it suffices to discard
the principal square class as a density-zero set. No uniform statement
about varying characters or their prime sums is inferred here.
-/

noncomputable section
namespace TaylorGalois.Mittag.SquareClassFibers
open Finset Filter Topology Frequency
open scoped Classical

/-- Every fixed positive square-class representative has density zero. -/
theorem fixed_square_class_frequency_zero (s h D : ℕ)
    (hh : 0 < h) (hD : 0 < D) :
    Tendsto (freq {n | IsSquare (D*(n+s+1).ascFactorial h)}) atTop (𝓝 0) := by
  let C : ℝ := (D*h.factorial).divisors.card*Real.sqrt 2
  have hlim : Tendsto (fun n : ℕ => C/Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by rw [freq_eq_card]; positivity) ?_
  filter_upwards [eventually_ge_atTop (s+1)] with n hn
  rw [freq_eq_card]
  simp only [Set.mem_ofPred_eq]
  have hcount : (((Icc 3 n).filter
      (fun j => IsSquare (D*(j+s+1).ascFactorial h))).card : ℝ) ≤
      (D*h.factorial).divisors.card*Real.sqrt (2*(n : ℝ)) := by
    have hsub : ((Icc 3 n).filter
        (fun j => IsSquare (D*(j+s+1).ascFactorial h))).card ≤
        ((Icc 0 n).filter (fun j => IsSquare (D*(j+s+1).ascFactorial h))).card :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by decide : 0 ≤ 3)))
    have hc := hsub.trans (consecutive_square_class_count s h D n hh hD)
    have hc' : (((Icc 3 n).filter
        (fun j => IsSquare (D*(j+s+1).ascFactorial h))).card : ℝ) ≤
        (D*h.factorial).divisors.card*((n+s+1).sqrt : ℝ) := by exact_mod_cast hc
    refine hc'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    have hn' : (s : ℝ)+1 ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  refine (div_le_div_of_nonneg_right hcount (by positivity : (0 : ℝ) ≤ n)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change ((D*h.factorial).divisors.card : ℝ)*
    (Real.sqrt 2*Real.sqrt (n : ℝ))/(n : ℝ)=_
  rw [←mul_assoc,mul_div_assoc,Real.sqrt_div_self']
  dsimp [C]
  ring

/-- The principal square class can be removed in a density proof
without importing a theorem excluding every individual perfect power. -/
theorem square_consecutive_product_frequency_zero (s h : ℕ) (hh : 0 < h) :
    Tendsto (freq {n | IsSquare ((n+s+1).ascFactorial h)}) atTop (𝓝 0) := by
  simpa only [one_mul] using fixed_square_class_frequency_zero s h 1 hh (by decide)

end TaylorGalois.Mittag.SquareClassFibers
