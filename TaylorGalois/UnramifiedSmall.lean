import TaylorGalois.UnramifiedGroups
import TaylorGalois.CentralFive
import TaylorGalois.Seven

/-! # The number field result in the first nine degrees except six -/

open Polynomial MulAction
namespace TaylorGalois.Central
open Binomial Reciprocal

variable (F : Type*) [Field F] [NumberField F]

theorem field_first_three {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 3)
    (hF : UnramifiedAbove F n) : FieldGroup F n := by
  have ht : image (central F n) = ⊤ := by
    apply image_eq_top_small (central_irreducible_field F hn hF) (separable_central F n)
    · rwa [natDegree_central]
    · intro he ha
      rw [natDegree_central] at he
      subst n
      exact odd_nonsquare_field F (by decide) (by decide) hF
        ((image_le_alt_iff _ (separable_central F 3) (by rw [natDegree_central]; decide)).mp ha)
  by_cases h : n = 1
  · subst n
    exact ⟨fun ⟨⟨k,hk⟩,_⟩ => by omega, fun _ => ht⟩
  apply field_of_lower F (by omega) (fun _ => hF)
  rw [ht]
  exact le_top

theorem field_four (hF : UnramifiedAbove F 4) : FieldGroup F 4 := by
  have hi := central_irreducible_field F (by decide : 1 ≤ 4) hF
  have hs := separable_central F 4
  have ha : image (central F 4) ≤ alt (central F 4) := by
    rw [image_le_alt_iff _ hs (by rw [natDegree_central]; decide),
      isSquare_discr_central_iff F (by decide) (by exact ⟨2,rfl⟩)]
    exact ⟨3,by norm_num⟩
  have h3 := relative_divides F (j := 3) (by decide : 2 ≤ 4) (by norm_num)
    (by decide) (by decide) hF
  exact field_of_lower F (by decide) (fun _ => hF)
    (image_eq_alt_four hi hs (natDegree_central F 4) ha h3).ge

theorem field_five (hF : UnramifiedAbove F 5) : FieldGroup F 5 := by
  classical
  let f := central F 5
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have : IsPretransitive (Gal.galActionHom f f.SplittingField).range (f.rootSet f.SplittingField) :=
    gal_range_pretransitive (E := f.SplittingField) f (central_irreducible_field F (by decide) hF)
  have he : Nat.card (f.rootSet f.SplittingField) = 5 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := f.SplittingField) (separable_central F 5)
      (SplittingField.splits f)).trans (natDegree_central F 5)
  have hd : 3 ∣ Nat.card (image f) := by
    rw [card_image]
    exact relative_divides F (n := 5) (j := 3) (by decide) (by norm_num) (by decide) (by decide) hF
  exact field_of_lower F (by decide) (fun _ => hF)
    (alternating_of_five (G := (Gal.galActionHom f f.SplittingField).range) he hd)

theorem field_seven (hF : UnramifiedAbove F 7) : FieldGroup F 7 := by
  classical
  let f := central F 7
  have he : Nat.card (f.rootSet f.SplittingField) = 7 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := f.SplittingField) (separable_central F 7)
      (SplittingField.splits f)).trans (natDegree_central F 7)
  have h5 : 5 ∣ Nat.card (image f) := by
    rw [card_image]
    exact relative_divides F (n := 7) (j := 5) (by decide) (by norm_num) (by decide) (by decide) hF
  have h7 : 7 ∣ Nat.card (image f) := by
    have h := natDegree_dvd_card_image (central_irreducible_field F (by decide) hF)
      (separable_central F 7)
    rwa [natDegree_central] at h
  exact field_of_lower F (by decide) (fun _ => hF) (alternating_of_seven he h5 h7)

/-- The field-degree restriction is absent throughout these intervals. -/
theorem unramified_classification {n : ℕ}
    (hn : (1 ≤ n ∧ n ≤ 5) ∨ (7 ≤ n ∧ n ≤ 9) ∨ (14 ≤ n ∧ n ≤ 21) ∨
      (26 ≤ n ∧ n ≤ 10000000))
    (hF : UnramifiedAbove F n) : FieldGroup F n := by
  rcases hn with h | h | h | h
  · rcases (show n ≤ 3 ∨ n = 4 ∨ n = 5 by omega) with h'|rfl|rfl
    · exact field_first_three F h.1 h' hF
    · exact field_four F hF
    · exact field_five F hF
  · by_cases he : n = 7
    · subst n
      exact field_seven F hF
    exact unramified_small F (.inl ⟨by omega,h.2⟩) hF
  · exact unramified_small F (.inr h) hF
  · exact unramified_range F h.1 h.2 hF

end TaylorGalois.Central
