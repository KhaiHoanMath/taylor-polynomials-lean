import TaylorGalois.ExponentialDiscriminant
import TaylorGalois.SchurExponential.Main
import TaylorGalois.CentralSmall

/-! # Schur's exact rational root-action classification -/

noncomputable section
namespace TaylorGalois.Exponential
open Polynomial Central Equiv
open scoped Classical

/-- Schur's classification as equality of the actual permutation image,
not only an abstract group isomorphism. -/
theorem rational_group {n : ℕ} (hn : 2 ≤ n) :
    if n%4=0 then image (sectionQ n) = alt (sectionQ n)
    else image (sectionQ n) = ⊤ := by
  have hs := sectionQ_separable (by omega : 1 ≤ n)
  have hr : Nat.card ((sectionQ n).rootSet (sectionQ n).SplittingField) = n := by
    exact Nat.card_eq_fintype_card.trans
      ((card_rootSet_eq_natDegree hs (SplittingField.splits (sectionQ n))).trans
        (sectionQ_natDegree n))
  have hc : Nat.card (Perm ((sectionQ n).rootSet (sectionQ n).SplittingField)) = n.factorial := by
    rw [Nat.card_perm,hr]
  have : Nontrivial (Fin n) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_fin]
    omega
  have h := SchurTruncatedExponential.sch_schur n hn
  split_ifs at h ⊢ with h4
  · obtain ⟨e⟩ := h
    have he : 2 * Nat.card (image (sectionQ n)) = n.factorial := by
      rw [card_image]
      change 2 * Nat.card (SchurTruncatedExponential.truncatedExp n).Gal = n.factorial
      rw [Nat.card_congr e.toEquiv, two_mul_nat_card_alternatingGroup,
        Nat.card_perm, Nat.card_fin]
    have hi : (image (sectionQ n)).index * Nat.card (image (sectionQ n)) = n.factorial :=
      (image (sectionQ n)).index_mul_card.trans hc
    have hindex : (image (sectionQ n)).index = 2 :=
      Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := image (sectionQ n))) (hi.trans he.symm)
    exact Perm.eq_alternatingGroup_of_index_eq_two hindex
  · obtain ⟨e⟩ := h
    apply Subgroup.eq_top_of_le_card
    apply le_of_eq
    calc
      Nat.card (Perm ((sectionQ n).rootSet (sectionQ n).SplittingField)) = n.factorial := hc
      _ = Nat.card (image (sectionQ n)) := by
        rw [card_image]
        change n.factorial = Nat.card (SchurTruncatedExponential.truncatedExp n).Gal
        rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]

/-- The exact theorem in every positive degree, including the linear section. -/
theorem manuscript_schur {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (sectionQ n) ∧
      (if n%4=0 then image (sectionQ n) = alt (sectionQ n)
       else image (sectionQ n) = ⊤) := by
  refine ⟨sectionQ_irreducible hn, ?_⟩
  by_cases h2 : 2 ≤ n
  · exact rational_group h2
  · have he : n = 1 := by omega
    subst n
    simp only [show 1%4 ≠ 0 by decide, if_false]
    exact image_eq_top_small (sectionQ_irreducible (by decide))
      (sectionQ_separable (by decide)) (by simp) (by simp)

end TaylorGalois.Exponential
