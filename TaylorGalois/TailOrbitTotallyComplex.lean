import TaylorGalois.TailTotallyComplex
import TaylorGalois.TailInvariantBlocks
import TaylorGalois.TailRamificationOrbit

/-!
# Total complexity of the small normal-orbit field

A proper normal block is small when inertia has a long orbit and a
coprime invariant fiber. For a sufficiently long odd orbit its block
size is odd. This is the relative root-field degree, so total
complexity descends from the root field to the orbit field.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField IntermediateField Polynomial MulAction Module
open scoped Classical

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem orbitField_totallyComplex_of_small_block {q : ℚ[X]}
    (H I : Subgroup Gal(L/ℚ)) [H.Normal] (β : q.rootSet L)
    [IsTotallyComplex ℚ⟮(β : L)⟯] {c : ℕ}
    (hsmall : (orbit H β).ncard ≤ c)
    (hcomp : (orbit I β)ᶜ.ncard = c)
    (hlong : (c-1)*c < (orbit I β).ncard)
    (ho : Odd (orbit I β).ncard) : IsTotallyComplex (orbitField H (β : L)) := by
  let E := orbitField H (β : L)
  let K := ℚ⟮(β : L)⟯
  let : Algebra E K := (IntermediateField.inclusion (orbitField_le_root H β)).toAlgebra
  have hodd : Odd (orbit H β).ncard := by
    apply block_odd_of_long_odd_orbit (G := I)
      (IsBlock.orbit_of_normal β).subgroup (mem_orbit_self β)
    · rw [hcomp]
      exact (Nat.mul_le_mul_right c (Nat.sub_le_sub_right hsmall 1)).trans_lt hlong
    · exact ho
  have hrelative : finrank E K = (orbit H β).ncard := by
    apply Nat.eq_of_mul_eq_mul_left (finrank_pos : 0 < finrank ℚ E)
    calc
      finrank ℚ E*finrank E K = finrank ℚ K := finrank_mul_finrank ℚ E K
      _ = finrank ℚ E*(orbit H β).ncard := by
        rw [root_orbit_card_eq]
        exact (orbitField_degree H (β : L)).symm
  apply totallyComplex_of_odd_relative_degree E K
  rwa [hrelative]

theorem orbitField_totallyComplex_of_coprime_fiber {q : ℚ[X]}
    [IsPretransitive Gal(L/ℚ) (q.rootSet L)]
    (H I : Subgroup Gal(L/ℚ)) [H.Normal] (β : q.rootSet L)
    [IsTotallyComplex ℚ⟮(β : L)⟯] {S : Set (q.rootSet L)}
    (hS : IsFixedBlock I S) (hc : (orbit I β).ncard.Coprime S.ncard)
    (hproper : orbit H β ≠ Set.univ)
    (hlong : ((orbit I β)ᶜ.ncard-1)*(orbit I β)ᶜ.ncard < (orbit I β).ncard)
    (ho : Odd (orbit I β).ncard) : IsTotallyComplex (orbitField H (β : L)) := by
  exact orbitField_totallyComplex_of_small_block H I β
    (proper_block_le_complement_of_coprime_fixed (IsBlock.orbit_of_normal β)
      I (mem_orbit_self β) hS hc hproper) rfl hlong ho

end TaylorGalois.Tail
