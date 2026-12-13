import TaylorGalois.TailMinkowski

/-!
# The sharp degree cutoff at root discriminant three

The coarse signature-free Minkowski bound excludes degree at least six.
In degree five there are at most two complex places, so its exact signature
factor is bounded by (4 / pi)^4, rather than (4 / pi)^5. Even the rational
estimate pi > 31/10 then gives |Disc(K)| > 3^5. Thus a discriminant dividing
3^e with e at most the degree forces degree at most four.
-/

namespace TaylorGalois.Tail
open Module NumberField NumberField.InfinitePlace
open scoped Real
noncomputable section
set_option Elab.async false

variable (K : Type*) [Field K] [NumberField K]

/-- The degree-five signature improves the ordinary Minkowski bound past 3^5. -/
theorem three_power_discr_lower_degree_five (hr : finrank ℚ K = 5) :
    3^5 < (discr K).natAbs := by
  have hc : 2 * nrComplexPlaces K ≤ 4 := by
    have hs := card_add_two_mul_card_eq_rank K
    omega
  have hbase : (1 : ℝ) ≤ 4 / π := (one_le_div Real.pi_pos).mpr Real.pi_le_four
  have hlo : (3 : ℝ)^5 <
      (finrank ℚ K : ℝ)^(2 * finrank ℚ K) /
        ((4 / π)^(2 * nrComplexPlaces K) * (finrank ℚ K).factorial^2) := by
    rw [hr]
    change (3 : ℝ)^5 < (5 : ℝ)^10 /
      ((4 / π)^(2 * nrComplexPlaces K) * (120 : ℝ)^2)
    calc
      _ < (5 : ℝ)^10 / ((4 / (31/10 : ℝ))^4 * (120 : ℝ)^2) := by norm_num
      _ ≤ (5 : ℝ)^10 / ((4 / π)^4 * (120 : ℝ)^2) := by
        gcongr
        linarith [Real.pi_gt_d2]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hc) (by positivity)
  have hreal : (3 : ℝ)^5 < ((discr K).natAbs : ℝ) := by
    simpa only [Nat.cast_natAbs] using hlo.trans_le (NumberField.abs_discr_ge' K)
  exact_mod_cast hreal

/-- Ordinary Minkowski theory excludes root discriminant at most three from degree five on. -/
theorem three_power_discr_lower_of_five_le (hr : 5 ≤ finrank ℚ K) :
    3 ^ finrank ℚ K < (discr K).natAbs := by
  rcases eq_or_lt_of_le hr with h | h
  · simpa only [← h] using three_power_discr_lower_degree_five K h.symm
  · exact three_power_discr_lower K (by omega)

/-- A discriminant dividing 3^e with e no larger than the degree forces degree at most four. -/
theorem three_power_le_four {e : ℕ} (hd : (discr K).natAbs ∣ 3^e)
    (he : e ≤ finrank ℚ K) : finrank ℚ K ≤ 4 := by
  by_contra! hh
  have hlo := three_power_discr_lower_of_five_le K (by omega)
  have hup := (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) he)
  omega

end
end TaylorGalois.Tail
