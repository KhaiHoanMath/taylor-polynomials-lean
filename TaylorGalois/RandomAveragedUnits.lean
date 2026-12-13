import TaylorGalois.RandomAveragedDiscrepancy
import TaylorGalois.RandomReducedFractionsUnits

/-!
# Averaged discrepancies with nonzero constant coefficients

This is the divisor family used in the random-polynomial sieve. Gcd
regrouping preserves the nonzero constant of every reduced denominator.
The upper bound discards only a restriction on the common multiplier.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 80000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- Actual averaged maximum discrepancy, restricted to moduli coprime to X. -/
def jointUnitDegreeDiscrepancy (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) : ℝ :=
  ∑ H ∈ (univ : Finset (∀ i, MonicDegree (ZMod (q i)) (d i))).filter
      (fun H => ∀ i, (H i).val.coeff 0 ≠ 0), jointModulusDiscrepancy q p n d H

/-- Reduced Farey average with all denominator constant coefficients nonzero. -/
def jointUnitFareyAverage (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) : ℝ :=
  (degreeNorm q d)⁻¹ *
    ∑ u ∈ (univ : Finset (∀ i, FareyPair (ZMod (q i)) (d i))).filter
        (fun u => ∀ i, (u i).val.2.coeff 0 ≠ 0),
      seriesFourierWeight q p n
        (fun i => reciprocalSeries (d i) (u i).val.1 (u i).val.2)

theorem jointUnitFareyAverage_nonneg (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) :
    0 ≤ jointUnitFareyAverage q p n d :=
  mul_nonneg (inv_nonneg.mpr (degreeNorm_pos q d).le)
    (sum_nonneg fun _ _ => seriesFourierWeight_nonneg q p n _)

theorem jointUnitFareyAverage_le_farey (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) :
    jointUnitFareyAverage q p n d ≤ jointFareyAverage q p n d := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (degreeNorm_pos q d).le)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    seriesFourierWeight_nonneg q p n _)

/-- The fixed-degree averaged discrepancy is bounded by nontrivial reduced degrees. -/
theorem jointUnitDegreeDiscrepancy_le_farey {p : Fin L → ℝ} (hs : ∑ a, p a = 1)
    (n : ℕ) (d : I → ℕ) :
    jointUnitDegreeDiscrepancy q p n d ≤
      ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
        jointUnitFareyAverage q p n (fun i => (ℓ i).val) := by
  calc
    _ ≤ (degreeNorm q d)⁻¹ *
        ∑ H ∈ (univ : Finset (∀ i, MonicDegree (ZMod (q i)) (d i))).filter
            (fun H => ∀ i, (H i).val.coeff 0 ≠ 0),
          ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) (d i))).erase 0,
            seriesFourierWeight q p n
              (fun i => reciprocalSeries (d i) (G i).val (H i).val) := by
      rw [mul_sum]
      exact sum_le_sum fun H _ => jointModulusDiscrepancy_le_numerator q hs n d H
    _ ≤ (degreeNorm q d)⁻¹ *
        ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
          (∏ i, (q i : ℝ)^(d i-(ℓ i).val)) *
            ∑ u ∈ (univ : Finset (∀ i, FareyPair (ZMod (q i)) (ℓ i).val)).filter
                (fun u => ∀ i, (u i).val.2.coeff 0 ≠ 0),
              seriesFourierWeight q p n
                (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (degreeNorm_pos q d).le)
      convert sum_joint_nonzero_unit_reciprocalSeries_le (K := fun i => ZMod (q i)) d
        (seriesFourierWeight q p n) (seriesFourierWeight_nonneg q p n) using 1
      · rfl
      · apply sum_congr (by ext; simp)
        intro H _
        exact sum_congr (by ext; simp) (fun _ _ => rfl)
      · apply sum_congr (by ext; simp)
        intro ℓ _
        congr 1
        · apply prod_congr rfl
          intro i _
          rw [ZMod.card]
        · exact sum_congr (by ext; simp) (fun _ _ => rfl)

    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ℓ _
      unfold jointUnitFareyAverage
      have he : degreeNorm q d =
          (∏ i, (q i : ℝ)^(d i-(ℓ i).val)) * degreeNorm q (fun i => (ℓ i).val) := by
        unfold degreeNorm
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (ℓ i).isLt)]
      have hg : (∏ i, (q i : ℝ)^(d i-(ℓ i).val)) ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro i _
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : (q i).Prime).ne_zero)
      rw [he,mul_inv_rev,← mul_assoc,inv_mul_cancel_right₀ hg]

end TaylorGalois.RandomPolynomial
