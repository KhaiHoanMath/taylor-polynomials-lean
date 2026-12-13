import TaylorGalois.PermutationMerging
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# All cycle blocks of a permutation

Mathlib's cycle factors omit fixed points. The finite index below adds the
singleton blocks explicitly, so its block sizes recover `Perm.partition`.
This is useful for factorization partitions, where linear factors matter.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Nontrivial cycles together with the singleton fixed-point cycles. -/
abbrev CycleIndex (σ : Perm α) := σ.cycleFactorsFinset ⊕ Function.fixedPoints σ

/-- The underlying finite set of a cycle, including singleton cycles. -/
def cycleBlock (σ : Perm α) : CycleIndex σ → Finset α
  | Sum.inl c => c.val.support
  | Sum.inr a => {a.val}

theorem cycleBlock_nonempty (σ : Perm α) (i : CycleIndex σ) :
    (cycleBlock σ i).Nonempty := by
  rcases i with c | a
  · exact (Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
  · exact singleton_nonempty _

theorem isCycleOn_cycleBlock (σ : Perm α) (i : CycleIndex σ) :
    σ.IsCycleOn (cycleBlock σ i) := by
  rcases i with c | a
  · exact Perm.isCycleOn_support_of_mem_cycleFactorsFinset c.prop
  · simpa only [cycleBlock,coe_singleton] using Perm.isCycleOn_singleton.mpr a.prop

theorem cycleBlock_cover (σ : Perm α) :
    univ.biUnion (cycleBlock σ) = univ := by
  ext a
  simp only [mem_biUnion,mem_univ,true_and,iff_true]
  by_cases h : σ a = a
  · exact ⟨Sum.inr ⟨a,h⟩,mem_singleton_self _⟩
  · refine ⟨Sum.inl ⟨σ.cycleOf a,Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Perm.mem_support.mpr h)⟩,?_⟩
    exact Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.rfl,Perm.mem_support.mpr h⟩

theorem cycleBlock_disjoint (σ : Perm α) :
    (Set.univ : Set (CycleIndex σ)).PairwiseDisjoint (cycleBlock σ) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a hai haj
  rcases i with c | c <;> rcases j with d | d
  · apply hij
    congr 1
    apply Subtype.ext
    exact (Perm.cycle_is_cycleOf hai c.prop).trans (Perm.cycle_is_cycleOf haj d.prop).symm
  · have had : a = d.val := mem_singleton.mp haj
    have ham := Perm.mem_cycleFactorsFinset_support_le c.prop hai
    exact (Perm.mem_support.mp ham) (had ▸ d.prop)
  · have hac : a = c.val := mem_singleton.mp hai
    have ham := Perm.mem_cycleFactorsFinset_support_le d.prop haj
    exact (Perm.mem_support.mp ham) (hac ▸ c.prop)
  · apply hij
    congr 1
    exact Subtype.ext ((mem_singleton.mp hai).symm.trans (mem_singleton.mp haj))

omit [Fintype α] [DecidableEq α] in
theorem isCycleOn_minimalPeriod {σ : Perm α} {s : Finset α}
    (h : σ.IsCycleOn s) {a : α} (ha : a ∈ s) :
    Function.minimalPeriod σ a = s.card := by
  apply Nat.dvd_antisymm
  · apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    change σ^[s.card] a = a
    simpa only [Perm.coe_pow] using h.pow_card_apply ha
  · apply (h.pow_apply_eq ha).mp
    simpa only [Perm.coe_pow] using (Function.iterate_minimalPeriod (f := (σ : α → α)) (x := a))

theorem cycleBlock_minimalPeriod (σ : Perm α) (i : CycleIndex σ)
    {a : α} (ha : a ∈ cycleBlock σ i) :
    Function.minimalPeriod σ a = (cycleBlock σ i).card :=
  isCycleOn_minimalPeriod (isCycleOn_cycleBlock σ i) ha

theorem sum_cycleBlock (σ : Perm α) {M : Type*} [AddCommMonoid M] (w : α → M) :
    ∑ a, w a = ∑ i : CycleIndex σ, ∑ a ∈ cycleBlock σ i, w a := by
  calc
    ∑ a, w a = ∑ a ∈ univ.biUnion (cycleBlock σ), w a := by rw [cycleBlock_cover]
    _ = _ := sum_biUnion (by simpa only [coe_univ] using cycleBlock_disjoint σ)

theorem partition_eq_cycleBlocks (σ : Perm α) :
    σ.partition.parts = ∑ i : CycleIndex σ, ({(cycleBlock σ i).card} : Multiset ℕ) := by
  rw [Fintype.sum_sum_type,Perm.parts_partition]
  change σ.cycleType + Multiset.replicate (Fintype.card α-σ.support.card) 1 =
    (∑ c : σ.cycleFactorsFinset, ({c.val.support.card} : Multiset ℕ)) +
    ∑ a : Function.fixedPoints σ, ({({a.val} : Finset α).card} : Multiset ℕ)
  congr 1
  · symm
    calc
      (∑ c : σ.cycleFactorsFinset, ({c.val.support.card} : Multiset ℕ)) =
          ∑ c ∈ σ.cycleFactorsFinset, ({c.support.card} : Multiset ℕ) :=
        by simpa only [Finset.univ_eq_attach] using
          (Finset.sum_attach σ.cycleFactorsFinset (fun c => ({c.support.card} : Multiset ℕ)))
      _ = σ.cycleType := by
        rw [sum_eq_multiset_sum,Perm.cycleType_def]
        simpa only [Multiset.map_map,Function.comp_apply] using
          (Multiset.sum_map_singleton (s := σ.cycleFactorsFinset.val.map
            (fun c => c.support.card)))
  · simp only [card_singleton,sum_const,card_univ,Perm.card_fixedPoints,Perm.sum_cycleType]
    exact (Multiset.nsmul_singleton _ _).symm

end TaylorGalois.PermutationMerging
