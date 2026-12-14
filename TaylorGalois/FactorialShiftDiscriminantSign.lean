import TaylorGalois.FactorialShiftGaloisConjugation
import TaylorGalois.DiscriminantTransport
import Mathlib.Analysis.Real.Sqrt

/-! # Negative discriminants in the two real-sign residue classes -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Equiv Equiv.Perm
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem real_complex_rootSet (f : ℚ[X]) :
    (f.map (algebraMap ℚ ℝ)).rootSet ℂ = f.rootSet ℂ := by
  simp only [rootSet_def, aroots_def, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ]

theorem shifted_discr_neg_of_two_three_mod_four (s : ℕ) {n : ℕ}
    (hn : n % 4 = 2 ∨ n % 4 = 3)
    (hsep : (shiftedExpSection s n).Separable) :
    (shiftedExpSection s n).discr < 0 := by
  let f := shiftedExpSection s n
  let g := f.map (algebraMap ℚ ℝ)
  let : Fact ((g.map (algebraMap ℝ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let e : g.rootSet ℂ ≃ f.rootSet ℂ := Equiv.setCongr (real_complex_rootSet f)
  let τ := Gal.galActionHom g ℂ (Gal.restrict g ℂ Complex.conjAe)
  have he : e.permCongr τ = shiftedConjugation s n := by
    ext x
    change (e (τ (e.symm x))).val = (shiftedConjugation s n x).val
    simp only [e, Equiv.setCongr_apply, τ,
      shiftedConjugation, Gal.galActionHom_restrict]
    rfl
  have hsτ : sign τ = (-1 : ℤˣ)^(n/2) := by
    rw [← sign_permCongr e τ, he, shiftedConjugation_sign s n hsep]
  have hdeg : 0 < f.natDegree := by
    rw [show f.natDegree = n from sectionPoly_degree_of_top (by norm_num)]
    omega
  have hns : ¬ IsSquare g.discr := by
    intro hsq
    have ha := (Sign.square_discr_iff_gal_le_alternating_of_splits
      (E := ℂ) g hsep.map (by simpa [g] using hdeg)).mp hsq
    have h1 := mem_alternatingGroup.mp (ha (show τ ∈
      (Gal.galActionHom g ℂ).range from ⟨_,rfl⟩))
    rw [hsτ] at h1
    have ho : Odd (n/2) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow] at h1
    exact (by decide : (-1 : ℤˣ) ≠ 1) h1
  have hr : g.discr < 0 := lt_of_not_ge (fun h => hns (Real.isSquare_iff.mpr h))
  rw [show g.discr = algebraMap ℚ ℝ f.discr from
    DiscriminantTransport.map_discr (algebraMap ℚ ℝ) hdeg] at hr
  change (f.discr : ℝ) < 0 at hr
  change f.discr < 0
  exact_mod_cast hr

end TaylorGalois.Mittag
