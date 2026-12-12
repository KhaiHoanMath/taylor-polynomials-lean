import Mathlib.NumberTheory.NumberField.DedekindZeta
import TaylorGalois.PrimeSupplyZetaFiber

/-!
# Dedekind zeta as a sum over nonzero integral ideals

The norm-counting asymptotic gives convergence in the half-plane
of absolute convergence. This file records the real-axis identity
needed for the Euler product.
-/

namespace TaylorGalois.PrimeZeta
open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField

variable (K : Type*) [Field K] [NumberField K]

theorem normCount_growth :
    (fun n ↦ ∑ k ∈ Finset.Icc 1 n, normCount K k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
  apply isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K)
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp [Function.comp_apply, sum_normCount, Nat.cast_le]

/-- For real `s > 1` the nonnegative sum over nonzero integral ideals
is the real part of the Dedekind zeta function. -/
theorem ideal_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.val : ℝ) ^ (-s))
      (dedekindZeta K s).re := by
  simpa only [dedekindZeta, normCount, Complex.ofReal_natCast] using
    ideal_hasSum_of_growth K hs (normCount_growth K)

end TaylorGalois.PrimeZeta
