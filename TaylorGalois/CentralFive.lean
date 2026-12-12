import TaylorGalois.CentralOrder
import TaylorGalois.CentralSmall
import TaylorGalois.PermutationGalois

/-! # A direct three-cycle argument for the central quintic -/

open Equiv Equiv.Perm MulAction Subgroup Polynomial

namespace TaylorGalois.Central
open Binomial

theorem alternating_of_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} [IsPretransitive G α]
    (hn : Nat.card α = 5) (hd : 3 ∣ Nat.card G) : alternatingGroup α ≤ G := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  obtain ⟨⟨σ,hσ⟩,ho⟩ := exists_prime_orderOf_dvd_card' 3 hd
  rw [Subgroup.orderOf_mk] at ho
  have hc : σ.IsCycle := isCycle_of_prime_order' (ho.symm ▸ hp)
    (by rw [ho, ← Nat.card_eq_fintype_card]; omega)
  have he : σ.support.card = 3 := hc.orderOf.symm.trans ho
  have hs : {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = 3 := by
    rw [← he, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
    rfl
  have hG := primitive_of_long_prime_cycle (g := (⟨σ,hσ⟩ : G)) (α := α)
    hc (hs.symm ▸ hp) (by rw [hs]; omega)
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
    (by rw [IsThreeCycle, hc.cycleType, he] : σ.IsThreeCycle) hσ

theorem quintic : image (central ℚ 5) = ⊤ := by
  classical
  let f := central ℚ 5
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have htr : IsPretransitive (Gal.galActionHom f f.SplittingField).range (f.rootSet f.SplittingField) :=
    gal_range_pretransitive (E := f.SplittingField) f (central_irreducible (by decide))
  have he : Nat.card (f.rootSet f.SplittingField) = 5 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := f.SplittingField) (separable_central ℚ 5)
      (SplittingField.splits f)).trans (natDegree_central ℚ 5)
  have hd : 3 ∣ Nat.card (image f) := by
    rw [card_image]
    exact divides (n := 5) (j := 3) (by decide) (by norm_num) (by decide) (by decide)
  exact (classification (n := 5) (by decide) (alternating_of_five (G := (Gal.galActionHom f f.SplittingField).range) he hd)).2
    (fun h => (by decide : ¬4 ∣ 5) h.four_dvd)

end TaylorGalois.Central
