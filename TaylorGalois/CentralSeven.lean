import TaylorGalois.Seven
import TaylorGalois.CentralOrder
import TaylorGalois.CentralSmall

/-! # The central-binomial section in degree seven -/

open Polynomial
namespace TaylorGalois.Central
open Binomial

theorem septic : image (central ℚ 7) = ⊤ := by
  classical
  let f := central ℚ 7
  have he : Nat.card (f.rootSet f.SplittingField) = 7 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := f.SplittingField) (separable_central ℚ 7)
      (SplittingField.splits f)).trans (natDegree_central ℚ 7)
  have h5 : 5 ∣ Nat.card (image f) := by
    rw [card_image]
    exact divides (n := 7) (j := 5) (by decide) (by norm_num) (by decide) (by decide)
  have h7 : 7 ∣ Nat.card (image f) := by
    have h := natDegree_dvd_card_image (central_irreducible (n := 7) (by decide))
      (separable_central ℚ 7)
    rwa [natDegree_central] at h
  exact (classification (n := 7) (by decide) (alternating_of_seven he h5 h7)).2
    (fun h => (by decide : ¬4 ∣ 7) h.four_dvd)

end TaylorGalois.Central
