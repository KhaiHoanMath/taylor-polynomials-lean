import TaylorGalois.PermutationBase

/-!
# Alternating containment from a bound on the order

For each of the two possible ambient groups, the order comparison
bounds the relative index of the subgroup by the same integer.
-/

namespace TaylorGalois

theorem alternating_of_card_bound {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} {d : ℕ} (hn : 5 ≤ Nat.card α) (hd : d < Nat.card α)
    (hw : (Nat.card (Equiv.Perm α) ≤ d * Nat.card H) ∨
      (H ≤ alternatingGroup α ∧ Nat.card (alternatingGroup α) ≤ d * Nat.card H)) :
    alternatingGroup α ≤ H := by
  have aux (K : Subgroup (Equiv.Perm α)) (hHK : H ≤ K) (hA : alternatingGroup α ≤ K)
      (hcard : Nat.card K ≤ d * Nat.card H) : alternatingGroup α ≤ H := by
    have he : H.relIndex K * Nat.card H = Nat.card K := by
      apply Nat.mul_left_cancel (show 0 < K.index from
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      rw [← mul_assoc, mul_comm K.index, Subgroup.relIndex_mul_index hHK, H.index_mul_card,
        K.index_mul_card]
    have hle : H.relIndex K ≤ d :=
      Nat.le_of_mul_le_mul_right (he.le.trans hcard) Nat.card_pos
    exact (alternating_restriction_iff hn hHK (hle.trans_lt hd)).mpr hA
  rcases hw with h | ⟨h,h'⟩
  · apply aux ⊤ le_top le_top
    rwa [Subgroup.card_top]
  · exact aux (alternatingGroup α) h le_rfl h'

end TaylorGalois
