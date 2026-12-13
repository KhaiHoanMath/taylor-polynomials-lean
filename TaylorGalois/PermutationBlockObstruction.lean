import TaylorGalois.PermutationBlockUnion
import TaylorGalois.PermutationInvariantPartition

/-!
# Excluding block numbers using factor-partition subsums

A cyclic union of blocks has cardinality `s*k`, where `s` is the block
size. If no proper such cardinality is a factor-degree subsum, this
union is the whole set. Hence the total number of blocks divides every
cycle length. A unique original part avoiding that divisor rules out
the block system. This is the small-block-number step of BSK Lemma 12.9.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv MulAction Subgroup Set
open scoped Pointwise Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem blockUnion_factor_subsum (σ : Perm α) {B : Set α}
    (hB : IsBlock (zpowers σ) B) {M : ℕ} {source : Multiset ℕ}
    (h : IsMerging M source σ.partition.parts) :
    ∃ u : Multiset ℕ, u ≤ source ∧
      u.sum = B.ncard*(orbit (zpowers σ) B).ncard := by
  let U := blockUnion (zpowers σ) B
  have hU : ∀ x ∈ U.toFinite.toFinset, σ x ∈ U.toFinite.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    have he := blockUnion_fixed (G := zpowers σ) B ⟨σ,mem_zpowers σ⟩
    have hm := smul_mem_smul_set (a := (⟨σ,mem_zpowers σ⟩ : zpowers σ)) hx
    rwa [he] at hm
  obtain ⟨u,hu,he⟩ := invariant_subset_factor_subsum σ U.toFinite.toFinset hU h
  refine ⟨u,hu,he.trans ?_⟩
  rw [←Set.ncard_eq_toFinset_card]
  exact blockUnion_card hB

/-- Absence of proper block-union subsums forces the block number to
divide every cycle length. -/
theorem block_number_dvd_parts (σ : Perm α) {B : Set α}
    (hB : IsBlock (zpowers σ) B) (hne : B.Nonempty) {r M : ℕ}
    (hn : B.ncard*r = Nat.card α) {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts)
    (hsub : ∀ k : ℕ, 0 < k → k < r →
      ∀ u : Multiset ℕ, u ≤ source → u.sum ≠ B.ncard*k) :
    ∀ d ∈ σ.partition.parts, r ∣ d := by
  let U := blockUnion (zpowers σ) B
  let k := (orbit (zpowers σ) B).ncard
  have hk : 0 < k := (Set.ncard_pos (orbit (zpowers σ) B).toFinite).mpr ⟨B,mem_orbit_self B⟩
  have hBpos : 0 < B.ncard := (Set.ncard_pos B.toFinite).mpr hne
  have hcard : U.ncard = B.ncard*k := blockUnion_card hB
  have hkle : k ≤ r := by
    have hle := Set.ncard_le_ncard (Set.subset_univ U)
    rw [Set.ncard_univ,hcard,←hn] at hle
    exact Nat.le_of_mul_le_mul_left hle hBpos
  have hkr : k = r := by
    by_contra hkr
    obtain ⟨u,hu,he⟩ := blockUnion_factor_subsum σ hB hm
    exact hsub k hk (lt_of_le_of_ne hkle hkr) u hu he
  have hU : U = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ U)
    rw [Set.ncard_univ,hcard,hkr,hn]
  intro d hd
  rw [partition_eq_cycleBlocks_map] at hd
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hd
  obtain ⟨a,ha⟩ := cycleBlock_nonempty σ i
  have hmem : a ∈ U := hU.symm ▸ Set.mem_univ a
  have hv := cyclic_blockUnion_period_dvd σ hB hmem
  change k ∣ Function.minimalPeriod σ a at hv
  rwa [hkr,cycleBlock_minimalPeriod σ i ha,hi] at hv

/-- A primitive-action criterion using complete factorization partitions.
The witness permutation may vary with the possible block size. -/
theorem primitive_of_merging_subsums {G : Subgroup (Perm α)}
    [IsPretransitive G α]
    (hw : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s*r = Nat.card α →
      ∃ σ ∈ G, ∃ M : ℕ, ∃ source : Multiset ℕ,
        IsMerging M source σ.partition.parts ∧
        (∀ k : ℕ, 0 < k → k < r →
          ∀ u : Multiset ℕ, u ≤ source → u.sum ≠ s*k) ∧
        ∃ d : ℕ, source.count d = 1 ∧ ¬r ∣ d) :
    IsPreprimitive G α where
  isTrivialBlock_of_isBlock := by
    intro B hB
    by_cases hsmall : B.Subsingleton
    · exact Or.inl hsmall
    right
    by_contra hu
    have hs : 2 ≤ B.ncard := by
      rw [←B.ncard_le_one_iff_subsingleton] at hsmall
      omega
    have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by omega)
    have hn := hB.ncard_block_mul_ncard_orbit_eq hne
    have hr : 2 ≤ (orbit G B).ncard := by
      have hle := le_of_not_gt (fun h => hu (hB.eq_univ_of_card_lt h))
      rw [←hn] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    obtain ⟨σ,hσ,M,source,hm,hsub,d,hd,hnd⟩ := hw _ _ hs hr hn
    have hcyc : IsBlock (zpowers σ) B := by
      intro g₁ g₂ hne
      have hle : zpowers σ ≤ G := zpowers_le.mpr hσ
      exact @hB ⟨g₁.val,hle g₁.prop⟩ ⟨g₂.val,hle g₂.prop⟩ hne
    exact hnd (block_number_dvd_parts σ hcyc hne hn hm hsub d
      (hm.unique_part_persists hd))

end TaylorGalois.PermutationMerging
