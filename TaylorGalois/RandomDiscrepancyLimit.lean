import TaylorGalois.RandomBoundedMixing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Vanishing actual discrepancy for every fixed denominator-degree cutoff

Uniform weak mixing controls the maximum over all remainder classes and
all allowed monic denominators at once. Thus every fixed finite-degree
family of simultaneous polynomial congruences becomes equidistributed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped BigOperators Topology Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem jointModulusDiscrepancy_nonneg (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ)
    (H : ∀ i, MonicDegree (ZMod (q i)) (d i)) :
    0 ≤ jointModulusDiscrepancy q p n d H := by
  unfold jointModulusDiscrepancy
  exact Finset.le_sup'_of_le _ (mem_univ 0) (abs_nonneg _)

theorem jointUnitDegreeDiscrepancy_nonneg (p : Fin L → ℝ) (n : ℕ) (d : I → ℕ) :
    0 ≤ jointUnitDegreeDiscrepancy q p n d :=
  sum_nonneg fun H _ => jointModulusDiscrepancy_nonneg q p n d H

theorem jointBoundedDiscrepancy_nonneg (p : Fin L → ℝ) (n m : ℕ) :
    0 ≤ jointBoundedDiscrepancy q p n m :=
  sum_nonneg fun _ _ => jointUnitDegreeDiscrepancy_nonneg q p n _

theorem jointBoundedDiscrepancy_zero {p : Fin L → ℝ} (hs : ∑ a, p a = 1) (n : ℕ) :
    jointBoundedDiscrepancy q p n 0 = 0 := by
  have hh := jointBoundedDiscrepancy_le_farey q hs n 0
  have he : (univ : Finset (I → Fin 1)).erase 0 = ∅ := by
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  rw [he,sum_empty,mul_zero] at hh
  exact le_antisymm hh (jointBoundedDiscrepancy_nonneg q p n 0)

/-- For a positive coefficient law, the complete averaged discrepancy tends to zero
for every fixed cutoff m, including m=0. -/
theorem positive_law_jointBoundedDiscrepancy_tendsto
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hL : 2 ≤ L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) (m : ℕ) :
    Tendsto (fun n : ℕ => jointBoundedDiscrepancy q p n m) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    simpa only [jointBoundedDiscrepancy_zero q hs] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨β,hβ,hβ1,hbound⟩ := positive_law_joint_bounded_discrepancy_mixing q hc hL hp hs
  have ht : Tendsto (fun n : ℕ =>
      ((m+1 : ℝ)^Fintype.card I * ((∏ i, q i : ℕ) : ℝ)^m) * β^(n/m)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ1).comp
        (Nat.tendsto_div_const_atTop hm)).const_mul
          ((m+1 : ℝ)^Fintype.card I * ((∏ i, q i : ℕ) : ℝ)^m)
  exact squeeze_zero (fun n => jointBoundedDiscrepancy_nonneg q p n m)
    (fun n => hbound n m) ht

end TaylorGalois.RandomPolynomial
