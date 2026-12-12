import TaylorGalois.InertiaHalfRows

/-!
# A strict small-support bound in degree ten and higher

A double transposition has a conjugate whose support meets its own in
one letter. For the equality case in degree ten, the identity gives a
strict contribution to the average over a point stabilizer.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical
namespace TaylorGalois.Inertia.Short

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {σ : Perm α}

theorem double_single [IsPretransitive G α]
    (hσ : σ ∈ G) (hc : σ.IsCycle) (hn : σ.support.card + 1 = Nat.card α) :
    IsMultiplyPretransitive G α 2 := by
  have hp := primitive_of_one_fixed_cycle hσ hc hn
  apply marggraff hp (g := ⟨σ,hσ⟩) hc
  let F : Set α := {x | σ x = x}
  have he : Fᶜ = (σ.support : Set α) := by ext; simp [F]
  have hs := Set.ncard_add_ncard_compl F
  rw [he,Set.ncard_coe_finset] at hs
  change F.ncard = 1
  omega

theorem double_type [IsPretransitive G α] {n : ℕ}
    (hn : Nat.card α = n+1) (hσ : σ ∈ G) (hc : σ.cycleType = {n}) :
    IsMultiplyPretransitive G α 2 := by
  apply double_single hσ
  · exact card_cycleType_eq_one.mp (by rw [hc]; simp)
  rw [← sum_cycleType,hc,Multiset.sum_singleton,hn]

private theorem small_three (h₂ : IsMultiplyPretransitive G α 2) (hn : 10 ≤ Nat.card α)
    (hσ : σ ∈ G) (hne : σ ≠ 1) (hm : σ.support.card ≤ 3) : alternatingGroup α ≤ G := by
  have hl := two_le_card_support_of_ne_one hne
  apply alternating_of_short_cycle (isPreprimitive_of_is_two_pretransitive h₂) hσ _ (by omega)
  rcases (show σ.support.card = 2 ∨ σ.support.card = 3 by omega) with h|h
  · exact (card_support_eq_two.mp h).isCycle
  · exact (card_support_eq_three_iff.mp h).isCycle

open Commutator in
private theorem small_four (h₂ : IsMultiplyPretransitive G α 2) (hn : 10 ≤ Nat.card α)
    (hσ : σ ∈ G) (hm : σ.support.card = 4) : alternatingGroup α ≤ G := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < σ.support.card by omega)
  let H := stabilizer G x
  have fix (g : H) : g • x = x := g.property
  have trans (y : α) (hy : y ≠ x) (z : α) (hz : z ≠ x) : ∃ g : H, g • y = z := by
    obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp h₂ hy.symm hz.symm
    exact ⟨⟨g,hg⟩,hg'⟩
  obtain ⟨g,hg⟩ : ∃ g : H, (σ.support.filter (fun i => g • i ∈ σ.support)).card < 2 := by
    by_contra! h
    have hu := intersection_sum fix trans hx
    have hl : (∑ _ : H, 2) < ∑ g : H, (σ.support.filter (fun i => g • i ∈ σ.support)).card := by
      apply sum_lt_sum (fun g _ => h g)
      exact ⟨1,mem_univ _,by simp only [one_smul,filter_mem_eq_inter,inter_self,hm]; decide⟩
    rw [sum_const,card_univ,smul_eq_mul] at hl
    have he := Nat.mul_lt_mul_of_pos_right hl (show 0 < Nat.card α - 1 by omega)
    rw [hu,hm,mul_assoc] at he
    have := Nat.lt_of_mul_lt_mul_left he
    omega
  let τ := g.val.val * σ * g.val.val⁻¹
  have hτ : τ ∈ G := G.mul_mem (G.mul_mem g.val.prop hσ) (G.inv_mem g.val.prop)
  have hs : (common σ τ).card < 2 := by unfold τ; rw [card_common_conj]; exact hg
  have hxτ : x ∈ τ.support := by
    unfold τ
    rw [support_conj]
    exact mem_map.mpr ⟨x,hx,fix g⟩
  have hout : τ x ∉ σ.support := by
    intro h
    have hn' := mem_support.mp hxτ
    have hsub : ({x,τ x} : Finset α) ⊆ common σ τ := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨hx,hxτ⟩,mem_inter.mpr ⟨h,mem_support.mpr (τ.injective.ne hn')⟩⟩
    have ht := card_le_card hsub
    rw [card_pair hn'.symm] at ht
    omega
  exact small_three h₂ hn (defect_mem hσ hτ) (nontrivial hx hout)
    ((support_le σ τ).trans (by omega))

private theorem small_five (h₂ : IsMultiplyPretransitive G α 2) (hn : 10 ≤ Nat.card α)
    (hσ : σ ∈ G) (hne : σ ≠ 1) (hm : σ.support.card = 5) : alternatingGroup α ≤ G := by
  have hp := isPreprimitive_of_is_two_pretransitive h₂
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero (mt cycleType_eq_zero.mp hne)
  obtain ⟨τ,v,rfl,hd,hc,_⟩ := mem_cycleType_iff.mp hj
  by_cases hv : v = 1
  · subst v
    rw [mul_one] at hσ hm
    exact alternating_of_short_cycle hp hσ hc (by omega)
  rw [hd.card_support_mul] at hm
  have := two_le_card_support_of_ne_one hv
  have := hc.two_le_card_support
  have he : (τ*v).cycleType = {2} + {3} := by
    rw [hd.cycleType_mul,hc.cycleType]
    rcases (show τ.support.card = 2 ∧ v.support.card = 3 ∨
      τ.support.card = 3 ∧ v.support.card = 2 by omega) with ⟨e,d⟩|⟨e,d⟩
    · rw [(card_support_eq_three_iff.mp d).cycleType,e]
    · rw [(card_support_eq_two.mp d).isCycle.cycleType,e,d,add_comm]
  obtain ⟨u,hu,hs⟩ := exists_swap_of_one_quadratic hσ he (by simp; exact ⟨1,rfl⟩)
  rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hp u hs hu]
  exact le_top

theorem of_support (h₂ : IsMultiplyPretransitive G α 2) (hn : 10 ≤ Nat.card α)
    (hσ : σ ∈ G) (hne : σ ≠ 1) (hm : σ.support.card ≤ 5) : alternatingGroup α ≤ G := by
  rcases (show σ.support.card ≤ 3 ∨ σ.support.card = 4 ∨ σ.support.card = 5 by omega) with h|h|h
  · exact small_three h₂ hn hσ hne h
  · exact small_four h₂ hn hσ h
  exact small_five h₂ hn hσ hne h

theorem ten [IsPretransitive G α] (hn : Nat.card α = 10)
    (h₉ : ∃ σ ∈ G, σ.cycleType = {9})
    (h₆ : ∃ σ ∈ G, σ.cycleType = {6} + {4}) : alternatingGroup α ≤ G := by
  obtain ⟨σ,hσ,hc⟩ := h₉
  have h₂ := double_type (n:=9) hn hσ hc
  obtain ⟨τ,hτ,hne,hm⟩ := small_support (n:=10) (j:=6) (G:=G)
    (by decide) (by decide) (by decide) h₆
  exact of_support h₂ hn.ge hτ hne (by omega)

end TaylorGalois.Inertia.Short
