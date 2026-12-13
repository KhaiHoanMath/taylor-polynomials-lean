import TaylorGalois.TailPositiveSymmetric

/-!
# The irreducible quadratic case

A transitive subgroup acting on two roots has the same cardinality
as the full permutation group. This handles the small degree omitted
by the large-ramification obstruction.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial MulAction
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible quadratic has the full symmetric root action. -/
theorem symmetric_of_irreducible_quadratic {q : ℚ[X]} (hq : Irreducible q)
    (hd : q.natDegree = 2) : Means.symmetric q := by
  let L := q.SplittingField
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  let G := (Gal.galActionHom q L).range
  have hc : Nat.card (q.rootSet L) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := L) hq.separable (SplittingField.splits q)).trans hd
  have : IsPretransitive G (q.rootSet L) := gal_range_pretransitive q hq
  obtain ⟨x⟩ : Nonempty (q.rootSet L) := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card,hc]
    decide)
  have hle : Nat.card (q.rootSet L) ≤ Nat.card G :=
    Nat.card_le_card_of_surjective (fun g : G => g • x) (fun y => exists_smul_eq G x y)
  refine ⟨hq.separable,?_⟩
  change G = ⊤
  apply Subgroup.eq_top_of_card_eq
  refine le_antisymm (Subgroup.card_le_card_group G) ?_
  simpa only [Nat.card_perm,hc,Nat.factorial_two] using hle

end TaylorGalois.Tail
