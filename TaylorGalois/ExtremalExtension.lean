import TaylorGalois.ExtremalField

/-!
# Realization of the field F⁺

Adjoin the square root in the exceptional row of the table if all
three conditions hold. In every other case the original field suffices.
-/

namespace TaylorGalois.Extremal
open Polynomial IntermediateField

variable (F : Type*) [Field F] [NumberField F] {a d : ℤ} {b : ℕ}

/-- The three conditions in the definition of F⁺. -/
def NeedsRoot (a : ℤ) (b : ℕ) (d : ℤ) : Prop :=
  second b d ∧ 2 * (representative a b % modulus a b) < modulus a b ∧
  ∃ K : IntermediateField ℚ F, Module.finrank ℚ K = 2

theorem comparison_of_no_root (h : ¬ ∃ d, NeedsRoot F a b d) : ComparisonField F F a b := by
  refine ⟨fun _ hδ => (Sieve.mem_twists.mp hδ).2, ?_⟩
  intro δ hδ hne d hd hh
  exact (h ⟨d,hd,hh,quadratic_of_twist F hδ hne⟩).elim

/-- The indicated extension exists in the algebraic closure. -/
theorem comparison_of_root (hd : NeedsRoot F a b d) :
    ∃ x : AlgebraicClosure F, x^2 = d ∧ NumberField F⟮x⟯ ∧
      Module.finrank F F⟮x⟯ ≤ 2 ∧ ComparisonField F F⟮x⟯ a b := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (d:AlgebraicClosure F) (by decide : 0 < 2)
  have hi := Algebra.IsIntegral.isIntegral (R := F) x
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hi
  refine ⟨x,hx,NumberField.of_module_finite F _,?_,?_⟩
  · have hdiv : minpoly F x ∣ X^2 - C (d:F) :=
      minpoly.dvd F x (by simp [hx])
    rw [adjoin.finrank hi]
    simpa only [natDegree_X_pow_sub_C] using natDegree_le_of_dvd hdiv
      (monic_X_pow_sub_C (d:F) (by decide : 2 ≠ 0)).ne_zero
  · apply comparison_of_extension
    intro e he _
    have heq : e = d := by
      have h := hd.1
      unfold second at he h
      omega
    rw [heq]
    refine ⟨⟨x,mem_adjoin_simple_self F x⟩,?_⟩
    apply Subtype.ext
    change ((d:F⟮x⟯) : AlgebraicClosure F) = x*x
    rw [← sq, hx]
    simp

end TaylorGalois.Extremal
