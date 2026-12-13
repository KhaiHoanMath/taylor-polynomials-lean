import TaylorGalois.RandomReducedFractionsNonzero

/-!
# Nonzero constant coefficients under gcd regrouping

When an original denominator has nonzero constant coefficient, so does
its reduced denominator. Dropping the corresponding restriction on the
common multiplier gives an upper bound with the same explicit power of
the field cardinality. Nontrivial numerator tuples are retained exactly.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {I : Type*} {K : I → Type*} [∀ i, Field (K i)]

theorem jointInflateFractionEquiv_numerator_eq_zero_iff (d : I → ℕ)
    (x : JointReducedFractionData K d) :
    (jointInflateFractionEquiv d x).2 = 0 ↔ x.1 = 0 := by
  rw [← joint_reciprocalSeries_eq_zero_iff d (jointInflateFractionEquiv d x).1,
    jointInflateFractionEquiv_series]
  exact joint_fareySeries_eq_zero_iff x.1 x.2.1

theorem jointInflateFractionEquiv_constant_nonzero_iff (d : I → ℕ)
    (x : JointReducedFractionData K d) :
    (∀ i, ((jointInflateFractionEquiv d x).1 i).val.coeff 0 ≠ 0) ↔
      (∀ i, (x.2.2 i).val.coeff 0 ≠ 0) ∧ (∀ i, (x.2.1 i).val.2.coeff 0 ≠ 0) := by
  change (∀ i, ((x.2.2 i).val * (x.2.1 i).val.2).coeff 0 ≠ 0) ↔ _
  simp only [mul_coeff_zero, mul_ne_zero_iff, forall_and]

variable [Fintype I] [∀ i, Fintype (K i)]

/-- Change variables in any joint weight on proper polynomial numerator-denominator pairs. -/
theorem sum_joint_fractionWeight (d : I → ℕ) {M : Type*} [AddCommMonoid M]
    (F : (∀ i, MonicDegree (K i) (d i)) → (∀ i, degreeLT (K i) (d i)) → M) :
    (∑ H, ∑ G, F H G) =
      ∑ ℓ : ∀ i, Fin (d i+1), ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
        ∑ D : ∀ i, MonicDegree (K i) (d i-(ℓ i).val),
          F (jointInflateFractionEquiv d ⟨ℓ,u,D⟩).1
            (jointInflateFractionEquiv d ⟨ℓ,u,D⟩).2 := by
  have hh := Fintype.sum_bijective (jointInflateFractionEquiv (K := K) d)
    (jointInflateFractionEquiv d).bijective
    (fun x => F (jointInflateFractionEquiv d x).1 (jointInflateFractionEquiv d x).2)
    (fun x => F x.1 x.2) (fun _ => rfl)
  simpa only [JointReducedFractionData, Fintype.sum_sigma, Fintype.sum_prod_type] using hh.symm

/-- Restricting denominators to nonzero constants also restricts all reduced denominators.
The remaining multiplier count is bounded above by the total monic count. -/
theorem sum_joint_nonzero_unit_reciprocalSeries_le (d : I → ℕ)
    (W : (∀ i, (K i)⟦X⟧) → ℝ) (hW : ∀ s, 0 ≤ W s) :
    (∑ H ∈ (univ : Finset (∀ i, MonicDegree (K i) (d i))).filter
        (fun H => ∀ i, (H i).val.coeff 0 ≠ 0),
      ∑ G ∈ (univ : Finset (∀ i, degreeLT (K i) (d i))).erase 0,
        W (fun i => reciprocalSeries (d i) (G i).val (H i).val)) ≤
      ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
        (∏ i, (Fintype.card (K i) : ℝ) ^ (d i-(ℓ i).val)) *
          ∑ u ∈ (univ : Finset (∀ i, FareyPair (K i) (ℓ i).val)).filter
              (fun u => ∀ i, (u i).val.2.coeff 0 ≠ 0),
            W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
  let F := fun (H : ∀ i, MonicDegree (K i) (d i)) (G : ∀ i, degreeLT (K i) (d i)) =>
    if ∀ i, (H i).val.coeff 0 ≠ 0 then
      if G ≠ 0 then W (fun i => reciprocalSeries (d i) (G i).val (H i).val) else 0
    else 0
  calc
    _ = ∑ H, ∑ G, F H G := by
      rw [sum_filter]
      apply sum_congr rfl
      intro H _
      by_cases hh : ∀ i, (H i).val.coeff 0 ≠ 0
      · simp only [F, if_pos hh]
        rw [← filter_ne', sum_filter]
      · simp [F, hh]
    _ = ∑ ℓ : ∀ i, Fin (d i+1), ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
        ∑ D : ∀ i, MonicDegree (K i) (d i-(ℓ i).val),
          F (jointInflateFractionEquiv d ⟨ℓ,u,D⟩).1
            (jointInflateFractionEquiv d ⟨ℓ,u,D⟩).2 := sum_joint_fractionWeight d F
    _ ≤ ∑ ℓ : ∀ i, Fin (d i+1), ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
        ∑ _D : ∀ i, MonicDegree (K i) (d i-(ℓ i).val),
          if ℓ = 0 then 0 else
            if ∀ i, (u i).val.2.coeff 0 ≠ 0 then
              W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2)
            else 0 := by
      apply sum_le_sum
      intro ℓ _
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro D _
      have hz := jointInflateFractionEquiv_numerator_eq_zero_iff d
        (⟨ℓ,u,D⟩ : JointReducedFractionData K d)
      have hc := jointInflateFractionEquiv_constant_nonzero_iff d
        (⟨ℓ,u,D⟩ : JointReducedFractionData K d)
      dsimp only at hz hc
      by_cases hG : (jointInflateFractionEquiv d ⟨ℓ,u,D⟩).2 = 0
      · have hℓ : ℓ = 0 := hz.mp hG
        simp [F, hG, hℓ]
      · have hℓ : ℓ ≠ 0 := fun h => hG (hz.mpr h)
        by_cases hh : ∀ i, ((jointInflateFractionEquiv d ⟨ℓ,u,D⟩).1 i).val.coeff 0 ≠ 0
        · have hu : ∀ i, (u i).val.2.coeff 0 ≠ 0 := (hc.mp hh).2
          simp only [F, if_pos hh, if_pos hG, if_neg hℓ, if_pos hu]
          exact (congrArg W (jointInflateFractionEquiv_series d ⟨ℓ,u,D⟩)).le
        · simp only [F, if_neg hh, if_neg hℓ]
          split_ifs
          · exact hW _
          · exact le_rfl
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_pi, card_monicDegree, nsmul_eq_mul,
        Nat.cast_prod, Nat.cast_pow]
      rw [← filter_ne', sum_filter]
      apply sum_congr rfl
      intro ℓ _
      by_cases hℓ : ℓ = 0
      · simp [hℓ]
      · simp only [if_neg hℓ, if_pos hℓ]
        rw [← mul_sum, sum_filter]

end TaylorGalois.RandomPolynomial
