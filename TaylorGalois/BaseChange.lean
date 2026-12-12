import TaylorGalois.CardExtension
import TaylorGalois.IndexBound
import TaylorGalois.CentralSmall

/-!
# Alternating containment after changing the base field

The splitting field degree bounds the loss of order. In the alternating
case the discriminant stays square, allowing the index to be computed
inside the alternating group itself.
-/

open Polynomial
namespace TaylorGalois
open Central

theorem discr_map_field {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (f : K[X]) (hp : 0 < f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  have h := natDegree_map_eq_of_injective φ.injective f
  have hm : 0 < (f.map φ).natDegree := h.symm ▸ hp
  have e := resultant_deriv (natDegree_pos_iff_degree_pos.mp hm)
  rw [h, derivative_map, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hp),
    leadingCoeff_map_of_injective φ.injective, map_mul, map_mul, map_pow, map_neg, map_one] at e
  have hu : φ f.leadingCoeff ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  exact mul_left_cancel₀ (mul_ne_zero (by simp) hu) e.symm

private theorem card_labels {K : Type*} [Field K] (f : K[X]) (hs : f.Separable) :
    Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
  rw [Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree hs (SplittingField.splits f)

private theorem card_alt {K : Type*} [Field K] (f : K[X])
    (hs : f.Separable) (hn : 5 ≤ f.natDegree) :
    Nat.card (alt f) = f.natDegree.factorial / 2 := by
  classical
  have : Nontrivial (f.rootSet f.SplittingField) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, card_labels f hs]
    omega
  rw [alt, nat_card_alternatingGroup, card_labels f hs]

theorem alternating_base_change (F : Type*) [Field F] [NumberField F]
    (f : ℚ[X]) (hs : f.Separable) (hn : 5 ≤ f.natDegree)
    (hd : Module.finrank ℚ F < f.natDegree) (ha : alt f ≤ image f) :
    alt (f.map (algebraMap ℚ F)) ≤ image (f.map (algebraMap ℚ F)) := by
  classical
  let φ := algebraMap ℚ F
  let g := f.map φ
  have hg : g.Separable := hs.map
  have he : g.natDegree = f.natDegree := natDegree_map_eq_of_injective φ.injective _
  have hx := card_labels f hs
  have hy := (card_labels g hg).trans he
  have h := gal_card_base_change F f hs
  rw [← card_image, ← card_image] at h
  refine alternating_of_card_bound (H := image g) (d := Module.finrank ℚ F)
    (by rw [hy]; exact hn) (by rw [hy]; exact hd) ?_
  have hcl : (IsSquare f.discr → image f = alt f) ∧ (¬IsSquare f.discr → image f = ⊤) := by
    let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
    exact Sign.galois_image_of_alternating_containment (E := f.SplittingField)
      f hs (by omega) ha
  by_cases hD : IsSquare f.discr
  · right
    have heq : image f = alt f := hcl.1 hD
    refine ⟨(image_le_alt_iff g hg (by omega)).mpr ?_, ?_⟩
    · unfold g
      rw [discr_map_field φ f (by omega)]
      obtain ⟨a,ha'⟩ := hD
      exact ⟨φ a, by rw [ha', map_mul]⟩
    · rw [heq, card_alt f hs hn] at h
      change Nat.card (alt g) ≤ _
      rw [card_alt g hg (by omega), he]
      exact h
  · left
    have heq : image f = ⊤ := hcl.2 hD
    rw [heq, Subgroup.card_top, Nat.card_perm, hx] at h
    rw [Nat.card_perm, hy]
    exact h

end TaylorGalois
