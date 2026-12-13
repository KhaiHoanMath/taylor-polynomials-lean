import TaylorGalois.RandomMultiplicityNorm

/-! # Fixed-multiplicity norm bound for an arbitrary injective family -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem sum_fixedMultiplicity_family_weight_le {K A : Type*} [Field K] [Fintype A]
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic) (D : A → K[X])
    (hD : ∀ a, (D a).Monic) (hs : ∀ a, factorPart (fun P => P ∈ S) (D a) = D a)
    (t : ℕ) (ht : ∀ a, primeMultiplicity (D a)=t) (hi : Function.Injective D)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ a, r^(D a).natDegree) ≤ (∑ P ∈ S,r^P.natDegree)^t := by
  let v : A → Fin t → S := fun a => (exists_prime_sequence S (hD a) (hs a) (ht a)).choose
  have hv (a : A) : (∏ j,(v a j).val)=D a :=
    (exists_prime_sequence S (hD a) (hs a) (ht a)).choose_spec
  have hvi : Function.Injective v := by
    intro a b hab
    apply hi
    rw [← hv a,← hv b,hab]
  let W : (Fin t → S) → ℝ := fun w => ∏ j,r^(w j).val.natDegree
  have hW (w : Fin t → S) : 0 ≤ W w := prod_nonneg (fun j _ => pow_nonneg hr _)
  have hweight (a : A) : r^(D a).natDegree = W (v a) := by
    have hd := congrArg natDegree (hv a)
    rw [natDegree_prod_of_monic _ _ (fun j _ => hS _ (v a j).property)] at hd
    dsimp only [W]
    rw [← hd,prod_pow_eq_pow_sum]
  calc
    _ = ∑ a,W (v a) := sum_congr rfl (fun a _ => hweight a)
    _ = ∑ w ∈ univ.image v,W w := by rw [sum_image (fun a _ b _ h => hvi h)]
    _ ≤ ∑ w : Fin t → S,W w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => hW w)
    _ = ∏ _j : Fin t,∑ P : S,r^P.val.natDegree := by
      exact (Fintype.prod_sum (fun (_j : Fin t) (P : S) => r^P.val.natDegree)).symm
    _ = (∑ P : S,r^P.val.natDegree)^t := by simp only [prod_const,card_univ,Fintype.card_fin]
    _ = _ := congrArg (fun x : ℝ => x^t) (sum_coe_sort S (fun P : K[X] => r^P.natDegree))

end TaylorGalois.RandomPolynomial
