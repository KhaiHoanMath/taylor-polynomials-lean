import TaylorGalois.FactorPartitionMergingArithmetic

/-! # Invariant subsets give subsums of the complete cycle partition -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem partition_eq_cycleBlocks_map (σ : Perm α) :
    σ.partition.parts = univ.val.map (fun i : CycleIndex σ => (cycleBlock σ i).card) := by
  rw [partition_eq_cycleBlocks,sum_eq_multiset_sum]
  simpa only [Multiset.map_map,Function.comp_apply] using
    (Multiset.sum_map_singleton (s := univ.val.map
      (fun i : CycleIndex σ => (cycleBlock σ i).card)))

/-- Every forward-invariant finite set is a union of full cycle blocks. -/
theorem invariant_subset_partition (σ : Perm α) (S : Finset α)
    (hS : ∀ x ∈ S, σ x ∈ S) :
    ∃ u : Multiset ℕ, u ≤ σ.partition.parts ∧ u.sum = S.card := by
  let I : Finset (CycleIndex σ) := univ.filter fun i => ∃ a ∈ cycleBlock σ i, a ∈ S
  have hcontain (i : CycleIndex σ) (hi : i ∈ I) : cycleBlock σ i ⊆ S := by
    obtain ⟨a,ha,haS⟩ := (mem_filter.mp hi).2
    intro x hx
    obtain ⟨n,_,hn⟩ := (isCycleOn_cycleBlock σ i).exists_pow_eq ha hx
    rw [←hn,Perm.coe_pow]
    exact (show Set.MapsTo σ (S : Set α) S from hS).iterate n haS
  have hcover : I.biUnion (cycleBlock σ) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact hcontain i hi hx
    · intro hx
      have hxu : x ∈ univ.biUnion (cycleBlock σ) := by rw [cycleBlock_cover]; exact mem_univ _
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxu
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,x,hi,hx⟩,hi⟩
  refine ⟨I.val.map (fun i => (cycleBlock σ i).card),?_,?_⟩
  · rw [partition_eq_cycleBlocks_map]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (subset_univ I))
  · rw [←sum_eq_multiset_sum,←hcover]
    symm
    apply card_biUnion
    intro i hi j hj hij
    exact cycleBlock_disjoint σ (Set.mem_univ i) (Set.mem_univ j) hij

/-- In a bounded merging, invariant subset sizes are sums of original
parts, with the original multiplicities respected. -/
theorem invariant_subset_factor_subsum (σ : Perm α) (S : Finset α)
    (hS : ∀ x ∈ S, σ x ∈ S) {M : ℕ} {source : Multiset ℕ}
    (h : IsMerging M source σ.partition.parts) :
    ∃ u : Multiset ℕ, u ≤ source ∧ u.sum = S.card := by
  obtain ⟨v,hv,hsum⟩ := invariant_subset_partition σ S hS
  obtain ⟨u,hu,huv⟩ := h.subsum_lifts hv
  exact ⟨u,hu,huv.trans hsum⟩

end TaylorGalois.PermutationMerging
