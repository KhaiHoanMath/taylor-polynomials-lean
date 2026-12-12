import TaylorGalois.Permutation
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Permutation groups under restriction to a subgroup

The finite group part of the base-change argument and the normal subgroup
argument behind odd inertia.
-/

open Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise

namespace TaylorGalois

variable {α : Type*} [Fintype α] [DecidableEq α] {G H : Subgroup (Perm α)}

/-- A proper subgroup of the alternating group has index at least the degree
in degree at least five. The action on cosets factors through the normal core. -/
theorem alternating_subgroup_small_index (hn : 5 ≤ Nat.card α)
    {K : Subgroup (alternatingGroup α)} (hk : K.index < Nat.card α) :
    K = ⊤ := by
  have : Nontrivial α := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    omega
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hn (N := K.normalCore) with h | h
  · have hd : K.normalCore.index ∣ K.index.factorial := by
      rw [normalCore_eq_ker, Subgroup.index_ker, index_eq_card, ← Nat.card_perm]
      exact card_subgroup_dvd_card (toPermHom (alternatingGroup α) ((alternatingGroup α) ⧸ K)).range
    rw [h, index_bot] at hd
    have hle := Nat.le_of_dvd (Nat.factorial_pos _) hd
    have hle' := hle.trans (Nat.factorial_le (show K.index ≤ Nat.card α - 1 from by omega))
    have he := two_mul_nat_card_alternatingGroup (α := α)
    rw [Nat.card_perm, ← Nat.mul_factorial_pred (show Nat.card α ≠ 0 from by omega)] at he
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2 < Nat.card α from by omega)
      (Nat.factorial_pos (Nat.card α - 1))
    rw [← he] at hlt
    omega
  · exact top_unique (h ▸ K.normalCore_le)

/-- The group-theoretic content of the base-change proposition. In the
splitting-field application the relative index is bounded by the degree
of the new coefficient field. -/
theorem alternating_restriction_iff (hn : 5 ≤ Nat.card α)
    (hHG : H ≤ G) (hindex : H.relIndex G < Nat.card α) :
    alternatingGroup α ≤ H ↔ alternatingGroup α ≤ G := by
  refine ⟨fun h ↦ h.trans hHG, fun ha ↦ ?_⟩
  have hsmall : H.relIndex (alternatingGroup α) < Nat.card α :=
    lt_of_le_of_lt (relIndex_le_of_le_right ha (show H.relIndex G ≠ 0 from
      Subgroup.index_ne_zero_of_finite)) hindex
  rw [← Subgroup.relIndex_eq_one, Subgroup.relIndex, Subgroup.index_eq_one]
  exact alternating_subgroup_small_index hn hsmall

/-- In degree at least five, a nontrivial subgroup normalized by all even
permutations contains the alternating group. This is enough for the
nontrivial-inertia argument even if the original group is alternating. -/
theorem alternating_of_normalized (hn : 5 ≤ Nat.card α)
    (hnorm : ∀ τ ∈ alternatingGroup α, ∀ σ ∈ H, τ * σ * τ⁻¹ ∈ H)
    {σ : Perm α} (hσ : σ ∈ H) (hne : σ ≠ 1) : alternatingGroup α ≤ H := by
  have : (H.subgroupOf (alternatingGroup α)).Normal :=
    ⟨fun v hv u ↦ hnorm _ u.prop _ hv⟩
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hn
      (N := H.subgroupOf (alternatingGroup α)) with h | h
  · obtain ⟨a,ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! h
      exact hne (Perm.ext h)
    let T := ({a, σ a} : Set α)
    have hcard : T.ncard = 2 := Set.ncard_pair ha.symm
    have hsum := Set.ncard_add_ncard_compl T
    obtain ⟨b,hb,c,hc,hbc⟩ := (Set.one_lt_ncard).mp (show 1 < Tᶜ.ncard from by omega)
    simp only [T, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb hc
    change b ≠ a ∧ b ≠ σ a at hb
    change c ≠ a ∧ c ≠ σ a at hc
    let τ := swap a b * swap a c
    have hτ : τ ∈ alternatingGroup α :=
      (isThreeCycle_swap_mul_swap_same hb.1.symm hc.1.symm hbc).mem_alternatingGroup
    let w := σ * (τ * σ⁻¹ * τ⁻¹)
    have hw : w ∈ H := H.mul_mem hσ (hnorm _ hτ _ (H.inv_mem hσ))
    have hw' : w ∈ alternatingGroup α := by
      rw [mem_alternatingGroup]
      simp [w, sign_mul, mem_alternatingGroup.mp hτ]
    have he : w = 1 := by
      have ht : (⟨w,hw'⟩ : alternatingGroup α) ∈ H.subgroupOf (alternatingGroup α) := hw
      rw [h, Subgroup.mem_bot] at ht
      exact congrArg Subtype.val ht
    have hcomm : σ * τ = τ * σ := by
      calc
        _ = w * (τ * σ) := by dsimp [w]; group
        _ = _ := by rw [he, one_mul]
    have hx : τ a = c := by
      simp only [τ, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hc.1 hbc.symm]
    have hy : τ (σ a) = σ a := by
      simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne ha hc.2.symm,
        swap_apply_of_ne_of_ne ha hb.2.symm]
    have heq : σ (τ a) = τ (σ a) := DFunLike.congr_fun hcomm a
    rw [hx,hy] at heq
    exact (hc.1 (σ.injective heq)).elim
  · intro σ hσ
    change (⟨σ,hσ⟩ : alternatingGroup α) ∈ H.subgroupOf (alternatingGroup α)
    rw [h]
    exact Subgroup.mem_top _

private theorem alternating_of_normal_three_cycle [H.Normal]
    {σ : Perm α} (hσ : σ ∈ H) (hc : σ.IsThreeCycle) :
    alternatingGroup α ≤ H := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro τ hτ
  change τ.IsThreeCycle at hτ
  obtain ⟨v,hv⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hc.cycleType.trans hτ.cycleType.symm))
  rw [← hv]
  exact Subgroup.Normal.conj_mem inferInstance _ hσ v

/-- Every normal subgroup of a symmetric group containing an odd element is
the full symmetric group, including in degrees two through four. -/
theorem symmetric_of_normal_odd [H.Normal] {σ : Perm α} (hσ : σ ∈ H) (hs : sign σ = -1) :
    H = ⊤ := by
  have hne : σ ≠ 1 := by
    intro he
    rw [he, sign_one] at hs
    norm_num at hs
  by_cases hn : 5 ≤ Nat.card α
  · have ha : alternatingGroup α ≤ H := alternating_of_normalized hn
      (fun v _ w hw ↦ Subgroup.Normal.conj_mem inferInstance w hw v) hσ hne
    exact symmetric_of_alternating_of_odd ha hσ hs
  by_cases h2 : σ ^ 2 = 1
  · have hmin := two_le_card_support_of_ne_one hne
    have hmax := σ.support.card_le_univ
    rw [← Nat.card_eq_fintype_card] at hmax
    have hd := two_dvd_card_support h2
    have hswap : σ.IsSwap := by
      rw [← card_support_eq_two]
      by_contra hu
      have h4 : σ.support.card = 4 := by omega
      rw [sign_of_pow_two_eq_one h2, card_fixedPoints, sum_cycleType,
        Nat.sub_sub_self σ.support.card_le_univ, h4] at hs
      norm_num at hs
    rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
    intro τ hτ
    change τ.IsSwap at hτ
    have he := (isSwap_iff_cycleType.mp hswap).trans (isSwap_iff_cycleType.mp hτ).symm
    obtain ⟨v,hv⟩ := isConj_iff.mp (isConj_of_cycleType_eq he)
    rw [← hv]
    exact Subgroup.Normal.conj_mem inferInstance σ hσ v
  obtain ⟨a,ha⟩ : ∃ a, σ (σ a) ≠ a := by
    by_contra! h
    apply h2
    rw [pow_two]
    exact Perm.ext h
  have ha' : σ a ≠ a := fun he ↦ ha (by rw [he,he])
  let t := swap a (σ a)
  have hc : σ * (t * σ⁻¹ * t⁻¹) ∈ H := H.mul_mem hσ
    (Subgroup.Normal.conj_mem inferInstance σ⁻¹ (H.inv_mem hσ) t)
  have he : σ * (t * σ⁻¹ * t⁻¹) = swap (σ a) (σ (σ a)) * swap (σ a) a := by
    dsimp only [t]
    rw [← mul_assoc, ← mul_assoc, mul_swap_eq_swap_mul σ a (σ a), mul_inv_cancel_right,
      swap_inv, swap_comm a (σ a)]
  rw [he] at hc
  have ha'' := alternating_of_normal_three_cycle hc
    (isThreeCycle_swap_mul_swap_same (σ.injective.ne ha'.symm) ha' ha)
  exact symmetric_of_alternating_of_odd ha'' hσ hs

end TaylorGalois
