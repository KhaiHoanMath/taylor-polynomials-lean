import TaylorGalois.Permutation

/-!
# Supports of permutation commutators

The support of a commutator is covered by three copies of the common
support. Equality forces these copies to be disjoint. In the extremal
case the commutator therefore has a point at which its forward and
backward images differ. This detail allows a sharp one-quarter bound.
-/

open Equiv Equiv.Perm Finset
namespace TaylorGalois.Commutator

variable {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Perm α} {x : α}

omit [Fintype α] [DecidableEq α] in
private theorem inv_apply_self (s : Perm α) (a : α) : s⁻¹ (s a) = a := s.symm_apply_apply a

omit [Fintype α] [DecidableEq α] in
private theorem apply_inv_self (s : Perm α) (a : α) : s (s⁻¹ a) = a := s.apply_symm_apply a

def defect (σ τ : Perm α) := (τ * σ)⁻¹ * (σ * τ)

def common (σ τ : Perm α) := σ.support ∩ τ.support

theorem moved : x ∈ (defect σ τ).support ↔ σ (τ x) ≠ τ (σ x) := by
  rw [mem_support,← (τ*σ).injective.ne_iff]
  simp [defect]

omit [Fintype α] [DecidableEq α] in
theorem defect_mem {G : Subgroup (Perm α)} (hσ : σ ∈ G) (hτ : τ ∈ G) :
    defect σ τ ∈ G := G.mul_mem (G.inv_mem (G.mul_mem hτ hσ)) (G.mul_mem hσ hτ)

theorem nontrivial (hx : x ∈ σ.support) (hy : τ x ∉ σ.support) :
    defect σ τ ≠ 1 := by
  have h : x ∈ (defect σ τ).support := by
    rw [moved, notMem_support.mp hy]
    exact τ.injective.ne (mem_support.mp hx).symm
  exact fun he => (mem_support.mp h) (by rw [he];rfl)

private theorem cover (σ τ : Perm α) :
    (defect σ τ).support ⊆
      common σ τ ∪ (common σ τ).image (fun y => σ⁻¹ y) ∪ (common σ τ).image (fun y => τ⁻¹ y) := by
  intro x hx
  rw [moved] at hx
  by_cases hs : σ x = x
  · have ht : τ x ≠ x := by intro ht; simp [hs,ht] at hx
    rw [hs] at hx
    exact mem_union_right _ (mem_image.mpr ⟨τ x,
      mem_inter.mpr ⟨mem_support.mpr hx,mem_support.mpr (τ.injective.ne ht)⟩,inv_apply_self τ x⟩)
  by_cases ht : τ x = x
  · rw [ht] at hx
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨σ x,
      mem_inter.mpr ⟨mem_support.mpr (σ.injective.ne hs),mem_support.mpr hx.symm⟩,
      inv_apply_self σ x⟩))
  exact mem_union_left _ (mem_union_left _
    (mem_inter.mpr ⟨mem_support.mpr hs,mem_support.mpr ht⟩))

theorem support_le (σ τ : Perm α) :
    (defect σ τ).support.card ≤ 3*(common σ τ).card := by
  let I := common σ τ
  have hl := card_le_card (cover σ τ)
  have h1 := card_union_le (I ∪ I.image (fun y => σ⁻¹ y)) (I.image (fun y => τ⁻¹ y))
  have h2 := card_union_le I (I.image (fun y => σ⁻¹ y))
  have h3 : (I.image (fun y => σ⁻¹ y)).card ≤ I.card := card_image_le
  have h4 : (I.image (fun y => τ⁻¹ y)).card ≤ I.card := card_image_le
  unfold I at *
  omega

private theorem separated (he : 3*(common σ τ).card ≤ (defect σ τ).support.card)
    (hx : x ∈ common σ τ) : σ x ∉ common σ τ := by
  intro h
  let I := common σ τ
  have hp : 0 < (I ∩ I.image (fun y => σ⁻¹ y)).card := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨hx,mem_image.mpr ⟨σ x,h,inv_apply_self σ x⟩⟩⟩
  have hl := card_le_card (cover σ τ)
  have h1 := card_union_le (I ∪ I.image (fun y => σ⁻¹ y)) (I.image (fun y => τ⁻¹ y))
  have h2 := card_union_add_card_inter I (I.image (fun y => σ⁻¹ y))
  have h3 : (I.image (fun y => σ⁻¹ y)).card ≤ I.card := card_image_le
  have h4 : (I.image (fun y => τ⁻¹ y)).card ≤ I.card := card_image_le
  unfold I at *
  omega

theorem equality_case (he : 3*(common σ τ).card ≤ (defect σ τ).support.card)
    (hx : x ∈ common σ τ) (hy : τ x ∉ σ.support) :
    defect σ τ x ≠ (defect σ τ)⁻¹ x := by
  obtain ⟨hs,ht⟩ := mem_inter.mp hx
  have hσ := mem_support.mp hs
  have hτ := mem_support.mp ht
  have hu : σ x ∉ τ.support := fun h =>
    separated he hx (mem_inter.mpr ⟨mem_support.mpr (σ.injective.ne hσ),h⟩)
  have h1 : defect σ τ x = σ⁻¹ x := by
    simp only [defect,mul_inv_rev,Perm.mul_apply,notMem_support.mp hy,inv_apply_self]
  have h2 : (defect σ τ)⁻¹ x = τ⁻¹ x := by
    simp only [defect,mul_inv_rev,inv_inv,Perm.mul_apply,notMem_support.mp hu,inv_apply_self]
  rw [h1,h2]
  intro e
  have hm : σ⁻¹ x ∈ common σ τ := by
    rw [common,mem_inter,← support_inv σ,← support_inv τ]
    exact ⟨mem_support.mpr (σ⁻¹.injective.ne
      (mem_support.mp (by rw [support_inv];exact hs))), by
      rw [e]
      exact mem_support.mpr (τ⁻¹.injective.ne (mem_support.mp (by rw [support_inv];exact ht)))⟩
  exact separated he hm (by rwa [apply_inv_self])

theorem commuting_three (h : defect σ τ = 1) (hx : x ∈ common σ τ)
    (hs : σ x ≠ σ⁻¹ x) : 3 ≤ (common σ τ).card := by
  have hc (y : α) : σ (τ y) = τ (σ y) := by
    by_contra hn
    have hy := (moved (x := y)).mpr hn
    exact (mem_support.mp hy) (by rw [h];rfl)
  obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
  have h1 := mem_support.mp hx1
  have h2 := mem_support.mp hx2
  have h3 : x ≠ σ⁻¹ x := by
    intro e
    exact h1 (by conv_lhs => rw [e,apply_inv_self])
  have hs1 : σ x ∈ common σ τ := mem_inter.mpr
    ⟨mem_support.mpr (σ.injective.ne h1),mem_support.mpr
      (by rw [← hc];exact σ.injective.ne h2)⟩
  have hs2 : σ⁻¹ x ∈ common σ τ := by
    rw [common,mem_inter,mem_support,mem_support,apply_inv_self]
    refine ⟨h3,?_⟩
    rw [← σ.injective.ne_iff,hc,apply_inv_self]
    exact h2
  have ht : ({x,σ x,σ⁻¹ x} : Finset α) ⊆ common σ τ := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hs1,hs2⟩
  have ht' := card_le_card ht
  rwa [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,not_or];exact ⟨h1.symm,h3⟩),card_pair hs] at ht'

end TaylorGalois.Commutator
