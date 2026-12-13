import TaylorGalois.PermutationCyclePartition
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Bounded merging of partitions

A block consists of equal positive parts. Merging at most `M` of them
replaces `m` copies of `d` by the single part `d*m`. The definition keeps
parts equal to one and is therefore suited to complete factorization
partitions, rather than only nontrivial cycle types.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv Function Finset
open scoped Classical

/-- Replace a part `d` by `d` copies of itself, one for each root. -/
def expandParts (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun d => Multiset.replicate d d

theorem count_expandParts (s : Multiset ℕ) (a : ℕ) :
    (expandParts s).count a = a * s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp [expandParts]
  | @cons d s ih =>
    change (s.bind fun d => Multiset.replicate d d).count a = a*s.count a at ih
    by_cases h : d = a
    · subst d
      simp [expandParts,Multiset.cons_bind,ih,Nat.mul_add,Nat.add_comm]
    · simp [expandParts,Multiset.cons_bind,Multiset.count_replicate,h,Ne.symm h,ih]

theorem expandParts_injective {s t : Multiset ℕ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (he : expandParts s = expandParts t) : s = t := by
  apply Multiset.ext.mpr
  intro a
  by_cases ha : a = 0
  · subst a
    simp [Multiset.count_eq_zero.mpr hs,Multiset.count_eq_zero.mpr ht]
  · have hc := congrArg (Multiset.count a) he
    rw [count_expandParts,count_expandParts] at hc
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hc

theorem expandParts_add (s t : Multiset ℕ) :
    expandParts (s+t) = expandParts s + expandParts t := by
  simp [expandParts]

theorem expandParts_replicate (m d : ℕ) :
    expandParts (Multiset.replicate m d) = Multiset.replicate (d*m) d := by
  apply Multiset.ext.mpr
  intro a
  rw [count_expandParts]
  by_cases h : d = a
  · subst a
    simp
  · simp [Multiset.count_replicate,h]

theorem expandParts_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    expandParts (∑ i ∈ s, f i) = ∑ i ∈ s, expandParts (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [expandParts]
  | @insert a s ha ih => simp [ha,expandParts_add,ih]

/-- An `M`-merging groups equal parts, with each group of size at most `M`. -/
def IsMerging (M : ℕ) (source target : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (ℕ × ℕ),
    (∀ b ∈ blocks, 0 < b.1 ∧ 0 < b.2 ∧ b.2 ≤ M) ∧
    source = blocks.bind (fun b => Multiset.replicate b.2 b.1) ∧
    target = blocks.map (fun b => b.1*b.2)

theorem IsMerging.sum_eq {M : ℕ} {s t : Multiset ℕ} (h : IsMerging M s t) :
    s.sum = t.sum := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  simp only [Multiset.sum_bind,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  congr 1
  exact Multiset.map_congr rfl (fun x _ => Nat.mul_comm _ _)

theorem isMerging_of_finite {ι : Type*} [Fintype ι] {M : ℕ}
    (d m : ι → ℕ) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i ∧ m i ≤ M) :
    IsMerging M (∑ i, Multiset.replicate (m i) (d i))
      (∑ i, ({d i*m i} : Multiset ℕ)) := by
  refine ⟨univ.val.map (fun i => (d i,m i)),?_,?_,?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨hd i,hm i⟩
  · rw [Multiset.bind_map]
    rfl
  · rw [Multiset.map_map,sum_eq_multiset_sum]
    simpa only [Multiset.map_map,Function.comp_apply] using
      (Multiset.sum_map_singleton (s := univ.val.map (fun i => d i*m i)))

/-- The full cycle partition is a bounded merging of any positive
partition whose expansion records the periods of the residue labels. -/
theorem partition_isMerging {α β : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (g : β → β) (r : α → β) (h : Semiconj r σ g)
    {M : ℕ} (hM : ∀ y : β, Nat.card {x : α // r x = y} ≤ M)
    {source : Multiset ℕ} (hsrc : 0 ∉ source)
    (hparts : expandParts source =
      ∑ a : α, ({minimalPeriod g (r a)} : Multiset ℕ)) :
    IsMerging M source σ.partition.parts := by
  let a : CycleIndex σ → α := fun i => (cycleBlock_nonempty σ i).choose
  have ha (i : CycleIndex σ) : a i ∈ cycleBlock σ i :=
    (cycleBlock_nonempty σ i).choose_spec
  let d : CycleIndex σ → ℕ := fun i => minimalPeriod g (r (a i))
  have hd (i : CycleIndex σ) : 0 < d i :=
    minimalPeriod_pos_of_mem_periodicPts
      (h.mapsTo_periodicPts (σ.injective.mem_periodicPts (a i)))
  choose m hmpos hmM hme using fun i =>
    period_multiplier_of_fiber_bound σ g r h hM (a i)
  have hcard (i : CycleIndex σ) : (cycleBlock σ i).card = d i*m i :=
    (cycleBlock_minimalPeriod σ i (ha i)).symm.trans (hme i)
  have hconst (i : CycleIndex σ) (x : α) (hx : x ∈ cycleBlock σ i) :
      minimalPeriod g (r x) = d i := by
    obtain ⟨n,_,hn⟩ := (isCycleOn_cycleBlock σ i).exists_pow_eq (ha i) hx
    rw [←hn,Perm.coe_pow,h.iterate_right]
    exact minimalPeriod_apply_iterate
      (h.mapsTo_periodicPts (σ.injective.mem_periodicPts (a i))) n
  have he : expandParts source =
      expandParts (∑ i : CycleIndex σ, Multiset.replicate (m i) (d i)) := by
    rw [hparts,sum_cycleBlock σ,expandParts_sum]
    apply sum_congr rfl
    intro i _
    rw [expandParts_replicate]
    calc
      _ = ∑ _x ∈ cycleBlock σ i, ({d i} : Multiset ℕ) := by
        apply sum_congr rfl
        intro x hx
        rw [hconst i x hx]
      _ = _ := by rw [sum_const,hcard,Multiset.nsmul_singleton]
  have hz : 0 ∉ ∑ i : CycleIndex σ, Multiset.replicate (m i) (d i) := by
    simp only [Multiset.mem_sum,Multiset.mem_replicate]
    rintro ⟨i,_,_,hi⟩
    exact (hd i).ne' hi.symm
  have hs := expandParts_injective hsrc hz he
  rw [hs,partition_eq_cycleBlocks]
  have ht : (∑ i : CycleIndex σ, ({(cycleBlock σ i).card} : Multiset ℕ)) =
      ∑ i : CycleIndex σ, ({d i*m i} : Multiset ℕ) := by simp only [hcard]
  rw [ht]
  exact isMerging_of_finite d m hd (fun i => ⟨hmpos i,hmM i⟩)

end TaylorGalois.PermutationMerging
