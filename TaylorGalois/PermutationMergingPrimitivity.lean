import TaylorGalois.PermutationBlockMergingObstruction

/-!
# A finite certificate for primitivity of bounded mergings

Small block numbers are ruled out by missing factor-part subsums.  For
the other ranges, five large unique parts, or four large unique parts
not divisible by the block size, suffice.  The latter two alternatives
use only gcd information on original parts below the stated cutoff.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv MulAction Subgroup Set
open scoped Pointwise Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_cycleIndices_of_unique_parts {σ : Perm α} {M : ℕ}
    {source : Multiset ℕ} (hm : IsMerging M source σ.partition.parts)
    (J : Finset ℕ) (hunique : ∀ d ∈ J, source.count d = 1) :
    ∃ I : Finset (CycleIndex σ), I.card = J.card ∧
      Set.InjOn (fun i => (cycleBlock σ i).card) I ∧
      I.image (fun i => (cycleBlock σ i).card) = J := by
  have hex (d : J) : ∃ i : CycleIndex σ, (cycleBlock σ i).card = d.val := by
    have hd := hm.unique_part_persists (hunique d.val d.prop)
    rw [partition_eq_cycleBlocks_map] at hd
    obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hd
    exact ⟨i,he⟩
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro d e he
    apply Subtype.ext
    exact (hf d).symm.trans ((congrArg (fun i => (cycleBlock σ i).card) he).trans (hf e))
  let I := Finset.univ.image f
  refine ⟨I,?_,?_,?_⟩
  · simp only [I,Finset.card_image_of_injective _ hfinj,Finset.card_univ,
      Fintype.card_coe]
  · intro i hi j hj he
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hj
    have hde : d = e := Subtype.ext ((hf d).symm.trans (he.trans (hf e)))
    exact congrArg f hde
  · ext d
    constructor
    · intro hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
      rw [hf]
      exact e.prop
    · intro hd
      exact Finset.mem_image.mpr ⟨f ⟨d,hd⟩,
        Finset.mem_image.mpr ⟨⟨d,hd⟩,Finset.mem_univ _,rfl⟩,hf _⟩

/-- The large-part alternatives of the deterministic primitivity
criterion, stated entirely in terms of integers and a source partition. -/
structure LargePartsBlockWitness (source : Multiset ℕ) (M n s : ℕ) where
  gcdBound : ℕ
  cutoff : ℕ
  candidates : Finset ℕ
  dimension : n < 4*(cutoff+1)
  gcd_le : ∀ d ∈ source, ∀ e ∈ source,
    d ≠ e → d ≤ cutoff → e ≤ cutoff → Nat.gcd d e ≤ gcdBound
  unique : ∀ d ∈ candidates, source.count d = 1
  small : ∀ d ∈ candidates, d ≤ cutoff
  long : ∀ d ∈ candidates, (gcdBound*M)*s < d
  obstruction :
    (gcdBound < s ∧ 5 ≤ candidates.card) ∨
    (4 ≤ candidates.card ∧ ∀ d ∈ candidates, ¬s ∣ d)

theorem LargePartsBlockWitness.excludes_block {G : Subgroup (Perm α)}
    [IsPretransitive G α] {σ : Perm α} (hσ : σ ∈ G)
    {B : Set α} (hB : IsBlock G B) (hne : B.Nonempty)
    {M : ℕ} {source : Multiset ℕ} (hM : 0 < M)
    (hm : IsMerging M source σ.partition.parts)
    (W : LargePartsBlockWitness source M (Nat.card α) B.ncard) : False := by
  obtain ⟨I,hIcard,hIinj,hIimage⟩ :=
    exists_cycleIndices_of_unique_parts hm W.candidates W.unique
  have hmem (i : CycleIndex σ) (hi : i ∈ I) :
      (cycleBlock σ i).card ∈ W.candidates := by
    rw [←hIimage]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨H⟩ := exists_largeCycleUnionFamily hσ hB hne hM hm W.gcd_le I hIinj
    (fun i hi => W.unique _ (hmem i hi))
    (fun i hi => W.small _ (hmem i hi))
    (fun i hi => W.long _ (hmem i hi))
  rcases W.obstruction with hmiddle | hlarge
  · have hcard := H.card_le_four W.dimension
      (fun i _ => Finset.card_pos.mpr (cycleBlock_nonempty σ i)) hmiddle.1
      (fun i hi j hj hij => W.gcd_le _
        (Multiset.count_pos.mp (W.unique _ (hmem i hi) ▸ Nat.zero_lt_one)) _
        (Multiset.count_pos.mp (W.unique _ (hmem j hj) ▸ Nat.zero_lt_one))
        (fun he => hij (hIinj hi hj he)) (W.small _ (hmem i hi)) (W.small _ (hmem j hj)))
    rw [hIcard] at hcard
    omega
  · have hcard := H.nondividing_card_lt_four W.dimension
    have he : I.filter (fun i => ¬B.ncard ∣ (cycleBlock σ i).card) = I := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      exact hlarge.2 _ (hmem i hi)
    rw [he,hIcard] at hcard
    omega

/-- A deterministic primitivity criterion with three alternatives:
missing subsums, five large unique parts, or four nondividing parts.
The witnessing permutation may depend on the proposed block size. -/
theorem primitive_of_merging_three_ranges {G : Subgroup (Perm α)}
    [IsPretransitive G α]
    (hw : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s*r = Nat.card α →
      ∃ σ ∈ G, ∃ M : ℕ, 0 < M ∧ ∃ source : Multiset ℕ,
        IsMerging M source σ.partition.parts ∧
        (((∀ k : ℕ, 0 < k → k < r →
          ∀ u : Multiset ℕ, u ≤ source → u.sum ≠ s*k) ∧
          ∃ d : ℕ, source.count d = 1 ∧ ¬r ∣ d) ∨
        Nonempty (LargePartsBlockWitness source M (Nat.card α) s))) :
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
    obtain ⟨σ,hσ,M,hM,source,hm,halt⟩ := hw _ _ hs hr hn
    rcases halt with hsmall | hlarge
    · obtain ⟨hsub,d,hd,hnd⟩ := hsmall
      have hcyc : IsBlock (zpowers σ) B :=
        translated_block_cyclic hσ hB (mem_orbit_self B)
      exact hnd (block_number_dvd_parts σ hcyc hne hn hm hsub d
        (hm.unique_part_persists hd))
    · exact (Classical.choice hlarge).excludes_block hσ hB hne hM hm

end TaylorGalois.PermutationMerging
