import TaylorGalois.AbsoluteAction
import TaylorGalois.NormalPlaces
import TaylorGalois.CentralRange
import TaylorGalois.UnramifiedSmall

/-!
# Base change and the number-field classification for central sections

The irreducibility theorem applies to the normal closure too. Thus there
is no need for a degree bound or an additional finite-field certificate
at any degree in the rational classification.
-/

namespace TaylorGalois
open Polynomial IntermediateField Central Binomial Reciprocal

variable (F : Type*) [Field F] [NumberField F]

/-- Proposition on alternating containment under base change, both directions. -/
theorem alternating_base_change_iff (f : ℚ[X]) (hs : f.Separable)
    (hn : 5 ≤ f.natDegree) (hd : Module.finrank ℚ F < f.natDegree) :
    alt (f.map (algebraMap ℚ F)) ≤ image (f.map (algebraMap ℚ F)) ↔ alt f ≤ image f :=
  ⟨Transfer.descend f F hs hn, alternating_base_change F f hs hn hd⟩

namespace Central

variable {n : ℕ}

/-- Alternating containment is equivalent over the two fields in every
degree at least five, with no upper bound on the field degree. -/
theorem unramified_iff (hn : 5 ≤ n) (hF : UnramifiedAbove F n) :
    alt (central F n) ≤ image (central F n) ↔ alt (central ℚ n) ≤ image (central ℚ n) := by
  let E := AlgebraicClosure F
  have : IsAlgClosure ℚ E := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F E⟩
  have : Nonempty (F →ₐ[ℚ] E) := ⟨IsScalarTower.toAlgHom ℚ F E⟩
  let M := ↥(normalClosure ℚ F E)
  have : IsNormalClosure ℚ F M := isNormalClosure_normalClosure ℚ F E
  have : Normal ℚ M := IsNormalClosure.normal (K := F)
  have : NumberField M := NumberField.of_module_finite ℚ M
  have hu : UnramifiedAbove M n := Places.unramified_above hF
  have hi : Irreducible ((central ℚ n).map (algebraMap ℚ M)) := by
    have he : (central ℚ n).map (algebraMap ℚ M) = central M n := by
      simp [central, Polynomial.map_sum]
    rw [he]
    exact central_irreducible_field M (by omega) hu
  have h := Transfer.iff_of_normal_extension (central ℚ n) F M
    (separable_central ℚ n) (by rwa [natDegree_central]) hi
  have he : (central ℚ n).map (algebraMap ℚ F) = central F n := by
    simp [central, Polynomial.map_sum]
  rwa [he] at h


theorem field_of_rational (hn : 5 ≤ n) (hF : UnramifiedAbove F n)
    (h : ExactGroup n) : FieldGroup F n := by
  apply field_of_lower F (by omega) (fun _ => hF)
  apply (unramified_iff F hn hF).mpr
  by_cases he : Exceptional n
  · exact (h.1 he).ge
  · rw [h.2 he]
    exact le_top

/-- The number-field classification on the full certified interval,
including all nine degrees left out of the direct prime-pair argument. -/
theorem certified_unramified (hl : 1 ≤ n) (hu : n ≤ 10000000)
    (hF : UnramifiedAbove F n) : FieldGroup F n := by
  by_cases hn : 5 ≤ n
  · exact field_of_rational F hn hF (certified hl hu)
  exact unramified_classification F (.inl ⟨hl, by omega⟩) hF

end Central
end TaylorGalois

