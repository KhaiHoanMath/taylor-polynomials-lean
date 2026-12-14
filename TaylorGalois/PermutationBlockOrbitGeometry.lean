import TaylorGalois.PermutationBlockObstruction

/-!
# Geometry of cyclic unions in a block system

The unions of blocks visited by two permutation cycles are equal or
disjoint.  When the cycles have large lengths with small gcd, they are
disjoint.  This module keeps the actual cycle blocks, including fixed
points, so multiplicities in the complete permutation partition are
retained.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv MulAction Subgroup Set
open scoped Pointwise Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycleBlock_subset_fixed (σ : Perm α) (i : CycleIndex σ)
    {S : Set α} (hS : IsFixedBlock (zpowers σ) S)
    {a : α} (ha : a ∈ cycleBlock σ i) (haS : a ∈ S) :
    (cycleBlock σ i : Set α) ⊆ S := by
  intro x hx
  obtain ⟨k,_,hk⟩ := (isCycleOn_cycleBlock σ i).exists_pow_eq ha hx
  have hm := smul_mem_smul_set
    (a := (⟨σ^k,pow_mem (mem_zpowers σ) k⟩ : zpowers σ)) haS
  rw [hS] at hm
  change (σ^k) a ∈ S at hm
  simpa only [hk] using hm

theorem cycleBlock_card_mem_partition (σ : Perm α) (i : CycleIndex σ) :
    (cycleBlock σ i).card ∈ σ.partition.parts := by
  rw [partition_eq_cycleBlocks_map]
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem cycleBlock_card_mem_partition_erase (σ : Perm α)
    {i j : CycleIndex σ} (hij : j ≠ i) :
    (cycleBlock σ j).card ∈ σ.partition.parts.erase (cycleBlock σ i).card := by
  rw [partition_eq_cycleBlocks_map,
    ←Multiset.map_erase_of_mem (fun k => (cycleBlock σ k).card)
      Finset.univ.val (show i ∈ Finset.univ.val by simp)]
  exact Multiset.mem_map.mpr ⟨j,(Multiset.mem_erase_of_ne hij).mpr (by simp),rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem blockUnion_eq_or_disjoint_of_translates {G : Subgroup (Perm α)}
    {σ : Perm α} (hσ : σ ∈ G) {B C D : Set α}
    (hB : IsBlock G B) (hC : C ∈ orbit G B) (hD : D ∈ orbit G B) :
    blockUnion (zpowers σ) C = blockUnion (zpowers σ) D ∨
      Disjoint (blockUnion (zpowers σ) C) (blockUnion (zpowers σ) D) := by
  rcases orbit.eq_or_disjoint (G := zpowers σ) C D with he | hd
  · exact Or.inl (by unfold blockUnion; rw [he])
  right
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨T,hT,hxT⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨U,hU,hxU⟩ := Set.mem_iUnion₂.mp hy
  have hle : zpowers σ ≤ G := zpowers_le.mpr hσ
  have hTG : T ∈ orbit G B := by
    obtain ⟨g,rfl⟩ := hC
    obtain ⟨h,rfl⟩ := hT
    exact ⟨(⟨h.val,hle h.prop⟩ : G)*g,by simp only [mul_smul]; rfl⟩
  have hUG : U ∈ orbit G B := by
    obtain ⟨g,rfl⟩ := hD
    obtain ⟨h,rfl⟩ := hU
    exact ⟨(⟨h.val,hle h.prop⟩ : G)*g,by simp only [mul_smul]; rfl⟩
  have he : T = U := by
    by_contra hne
    exact Set.disjoint_left.mp
      (isBlock_iff_pairwiseDisjoint_range_smul.mp hB hTG hUG hne) hxT hxU
  exact Set.disjoint_left.mp hd hT (he.symm ▸ hU)

omit [Fintype α] [DecidableEq α] in
theorem translated_block_cyclic {G : Subgroup (Perm α)}
    {σ : Perm α} (hσ : σ ∈ G) {B C : Set α}
    (hB : IsBlock G B) (hC : C ∈ orbit G B) :
    IsBlock (zpowers σ) C := by
  obtain ⟨g,rfl⟩ := hC
  have hT := hB.translate g
  intro g₁ g₂ hne
  have hle : zpowers σ ≤ G := zpowers_le.mpr hσ
  exact @hT ⟨g₁.val,hle g₁.prop⟩ ⟨g₂.val,hle g₂.prop⟩ hne

theorem exists_translated_block_meeting_cycle {G : Subgroup (Perm α)}
    [IsPretransitive G α] {B : Set α} (hne : B.Nonempty)
    (σ : Perm α) (i : CycleIndex σ) :
    ∃ C ∈ orbit G B, ∃ a ∈ cycleBlock σ i, a ∈ C := by
  obtain ⟨b,hb⟩ := hne
  obtain ⟨a,ha⟩ := cycleBlock_nonempty σ i
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G b a
  exact ⟨g • B,⟨g,rfl⟩,a,ha,hg ▸ smul_mem_smul_set hb⟩

theorem cycleBlock_subset_blockUnion {σ : Perm α} {C : Set α}
    {i : CycleIndex σ} {a : α} (ha : a ∈ cycleBlock σ i) (haC : a ∈ C) :
    (cycleBlock σ i : Set α) ⊆ blockUnion (zpowers σ) C := by
  apply cycleBlock_subset_fixed σ i (blockUnion_fixed C) ha
  exact mem_blockUnion.mpr ⟨1,by simpa using haC⟩

/-- A sufficiently long cycle forces its cyclic union to visit more
blocks than the permitted gcd. -/
theorem blocks_visited_gt_of_cycle_long {σ : Perm α} {C : Set α}
    (hC : IsBlock (zpowers σ) C) {i : CycleIndex σ} {a : α}
    (ha : a ∈ cycleBlock σ i) (haC : a ∈ C) {g : ℕ}
    (hl : g*C.ncard < (cycleBlock σ i).card) :
    g < (orbit (zpowers σ) C).ncard := by
  have hsub := cycleBlock_subset_blockUnion ha haC
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,blockUnion_card hC] at hc
  by_contra h
  have hle : (orbit (zpowers σ) C).ncard ≤ g := by omega
  have hm := Nat.mul_le_mul_left C.ncard hle
  rw [Nat.mul_comm C.ncard g] at hm
  omega

/-- Large cycles with small pairwise gcd visit disjoint cyclic unions
of blocks of the same block system. -/
theorem blockUnions_disjoint_of_gcd {G : Subgroup (Perm α)}
    {σ : Perm α} (hσ : σ ∈ G) {B C D : Set α}
    (hB : IsBlock G B) (hC : C ∈ orbit G B) (hD : D ∈ orbit G B)
    {i j : CycleIndex σ} {a b : α}
    (hai : a ∈ cycleBlock σ i) (haC : a ∈ C)
    (hbj : b ∈ cycleBlock σ j) (hbD : b ∈ D) {g : ℕ}
    (hl : g*C.ncard < (cycleBlock σ i).card)
    (hgcd : Nat.gcd (cycleBlock σ i).card (cycleBlock σ j).card ≤ g) :
    Disjoint (blockUnion (zpowers σ) C) (blockUnion (zpowers σ) D) := by
  rcases blockUnion_eq_or_disjoint_of_translates hσ hB hC hD with he | hd
  · have hcyc := translated_block_cyclic hσ hB hC
    have haU := cycleBlock_subset_blockUnion hai haC hai
    have hbU : b ∈ blockUnion (zpowers σ) C := he.symm ▸
      cycleBlock_subset_blockUnion hbj hbD hbj
    have hi := cyclic_blockUnion_period_dvd σ hcyc haU
    have hj := cyclic_blockUnion_period_dvd σ hcyc hbU
    rw [cycleBlock_minimalPeriod σ i hai] at hi
    rw [cycleBlock_minimalPeriod σ j hbj] at hj
    have hgpos : 0 < Nat.gcd (cycleBlock σ i).card (cycleBlock σ j).card :=
      Nat.gcd_pos_of_pos_left _ (Finset.card_pos.mpr (cycleBlock_nonempty σ i))
    have hle := (Nat.le_of_dvd hgpos (Nat.dvd_gcd hi hj)).trans hgcd
    have hgt := blocks_visited_gt_of_cycle_long hcyc hai haC hl
    omega
  · exact hd

end TaylorGalois.PermutationMerging
