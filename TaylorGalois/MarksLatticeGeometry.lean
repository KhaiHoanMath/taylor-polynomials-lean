import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# A boundary estimate for scaled regions

If two nearby points have different membership in a set, then a ball
containing both points has to meet its frontier. The argument applies
to open, closed and half-open regions alike.
-/

noncomputable section
namespace TaylorGalois.Marks
open Metric Bornology
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {x y : E} {R t : ℝ}

theorem crossing (he : ¬ (x ∈ S ↔ y ∈ S)) (hd : dist x y < R) :
    x ∈ thickening R (frontier S) := by
  by_contra hout
  have hx : x ∈ ball x R := mem_ball_self (dist_nonneg.trans_lt hd)
  have hy : y ∈ ball x R := mem_ball.mpr (by rwa [dist_comm])
  have hsub : ball x R ⊆ interior S ∪ interior Sᶜ := by
    intro z hz
    by_cases h : z ∈ closure S
    · left
      by_contra h'
      exact hout (mem_thickening_iff.mpr ⟨z,⟨h,h'⟩,by rw [dist_comm];exact mem_ball.mp hz⟩)
    · right
      rw [interior_compl]
      exact h
  have hempty : ball x R ∩ (interior S ∩ interior Sᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact (interior_subset hz.2.2) (interior_subset hz.2.1)
  rcases isPreconnected_iff_subset_of_disjoint.mp (convex_ball x R).isPreconnected _ _
    isOpen_interior isOpen_interior hsub hempty with h|h
  · exact he (iff_of_true (interior_subset (h hx)) (interior_subset (h hy)))
  · exact he (iff_of_false (interior_subset (h hx)) (interior_subset (h hy)))

theorem scaled_crossing (ht : 0 < t) (he : ¬ (x ∈ t • S ↔ y ∈ t • S))
    (hd : dist x y < R) :
    x ∈ t • thickening (R/t) (frontier S) := by
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne'] at he ⊢
  apply crossing he
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div]
  exact div_lt_div_of_pos_right hd ht

end TaylorGalois.Marks
