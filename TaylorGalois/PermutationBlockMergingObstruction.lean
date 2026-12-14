import TaylorGalois.PermutationBlockOrbitGeometry

/-!
# Large cycles obstruct imprimitive bounded mergings

The gcd event in Bary-Soroker--Koukoulopoulos--Kozma, Lemma 12.2,
controls only original parts at most `n/4`.  In the proof of Lemma 12.9,
the other cycle in a partial cyclic union can come from a larger part.
We retain several candidates: a problematic partial union then contains
more than `n/4` points, so at most three disjoint unions are problematic.
Consequently five large unique parts suffice in the middle range, and
four large unique parts avoiding the block-size divisor suffice in the
large-block-number range.  No gcd hypothesis on large original parts is
used here.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv MulAction Subgroup Set
open scoped Pointwise Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of blocks visited by two cycles is at most the merging
multiplier times the gcd of their original lengths. -/
theorem common_divisor_le_multiplier_gcd {q l d m : ℕ}
    (hl : 0 < l) (hm : 0 < m) (hql : q ∣ l) (hqd : q ∣ d*m) :
    q ≤ m*Nat.gcd l d := by
  have hd : q ∣ m*Nat.gcd l d := by
    have he := Nat.dvd_gcd (dvd_mul_of_dvd_right hql m)
      (show q ∣ m*d by simpa only [Nat.mul_comm] using hqd)
    simpa only [Nat.gcd_mul_left] using he
  exact Nat.le_of_dvd (Nat.mul_pos hm (Nat.gcd_pos_of_pos_left _ hl)) hd

/-- If a long unique cycle does not fill its cyclic union of blocks,
then that union has more than the cutoff number of points.  The gcd
assumption is required only below the cutoff. -/
theorem partial_blockUnion_card_gt {σ : Perm α} {C : Set α}
    (hC : IsBlock (zpowers σ) C) {i : CycleIndex σ} {a : α}
    (ha : a ∈ cycleBlock σ i) (haC : a ∈ C)
    {M g cutoff : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts)
    (hunique : source.count (cycleBlock σ i).card = 1)
    (hsmall : (cycleBlock σ i).card ≤ cutoff)
    (hgcd : ∀ d ∈ source, ∀ e ∈ source,
      d ≠ e → d ≤ cutoff → e ≤ cutoff → Nat.gcd d e ≤ g)
    (hlong : (g*M)*C.ncard < (cycleBlock σ i).card)
    (hpartial : (cycleBlock σ i).card ≠ (blockUnion (zpowers σ) C).ncard) :
    cutoff < (blockUnion (zpowers σ) C).ncard := by
  let U := blockUnion (zpowers σ) C
  have hsub : (cycleBlock σ i : Set α) ⊆ U := cycleBlock_subset_blockUnion ha haC
  have hnot : ¬U ⊆ (cycleBlock σ i : Set α) := by
    intro h
    have he := Set.Subset.antisymm hsub h
    apply hpartial
    rw [←Set.ncard_coe_finset,he]
  obtain ⟨y,hyU,hy⟩ := Set.not_subset.mp hnot
  have hycover : y ∈ Finset.univ.biUnion (cycleBlock σ) := by
    rw [cycleBlock_cover]; exact Finset.mem_univ _
  obtain ⟨j,_,hyj⟩ := Finset.mem_biUnion.mp hycover
  have hji : j ≠ i := by intro he; subst j; exact hy hyj
  obtain ⟨d,hd,m,hmpos,hmM,he⟩ :=
    (hm.erase_unique hunique).part_origin (cycleBlock_card_mem_partition_erase σ hji)
  have hdsource : d ∈ source := Multiset.mem_of_le (Multiset.erase_le _ _) hd
  have hdl : d ≠ (cycleBlock σ i).card := by
    intro heq
    subst d
    have hc := Multiset.count_pos.mpr hd
    rw [Multiset.count_erase_self,hunique] at hc
    omega
  have hlsource : (cycleBlock σ i).card ∈ source :=
    Multiset.count_pos.mp (hunique ▸ Nat.zero_lt_one)
  have hcard : (cycleBlock σ j).card ≤ U.ncard := by
    have hsubj := cycleBlock_subset_fixed σ j (blockUnion_fixed C) hyj hyU
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsubj
  have hdlarge : cutoff < d := by
    by_contra h
    have hdsmall : d ≤ cutoff := by omega
    have hgd := hgcd _ hlsource d hdsource hdl.symm hsmall hdsmall
    have hi := cyclic_blockUnion_period_dvd σ hC (hsub ha)
    have hj := cyclic_blockUnion_period_dvd σ hC hyU
    rw [cycleBlock_minimalPeriod σ i ha] at hi
    rw [cycleBlock_minimalPeriod σ j hyj,he] at hj
    have hbound := common_divisor_le_multiplier_gcd
      (Finset.card_pos.mpr (cycleBlock_nonempty σ i)) hmpos hi hj
    have hbound' := (hbound.trans (Nat.mul_le_mul_left m hgd)).trans
      (Nat.mul_le_mul_right g hmM)
    have hgt := blocks_visited_gt_of_cycle_long hC ha haC hlong
    rw [Nat.mul_comm M g] at hbound'
    omega
  have hdle : d ≤ d*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hmpos
  rw [he] at hcard
  exact lt_of_lt_of_le hdlarge (hdle.trans hcard)

/-- Four disjoint sets each containing more than a quarter of the
ambient points are impossible. -/
theorem card_lt_four_of_disjoint_large {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (U : ι → Finset α) {cutoff : ℕ}
    (hdisjoint : (I : Set ι).PairwiseDisjoint U)
    (hlarge : ∀ i ∈ I, cutoff < (U i).card)
    (hn : Nat.card α < 4*(cutoff+1)) : I.card < 4 := by
  have hsum : I.card*(cutoff+1) ≤ Nat.card α := by
    calc
      I.card*(cutoff+1) = ∑ i ∈ I, (cutoff+1) := by simp
      _ ≤ ∑ i ∈ I, (U i).card := Finset.sum_le_sum (fun i hi => by
        have := hlarge i hi; omega)
      _ = (I.biUnion U).card := (Finset.card_biUnion hdisjoint).symm
      _ ≤ Nat.card α := by simpa only [Nat.card_eq_fintype_card] using
        Finset.card_le_univ (I.biUnion U)
  by_contra h
  have hfour : 4 ≤ I.card := by omega
  have := (Nat.mul_le_mul_right (cutoff+1) hfour).trans hsum
  omega

/-- The finite geometric data needed for the repaired block argument. -/
structure LargeCycleUnionFamily {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (length : ι → ℕ) (s cutoff : ℕ) where
  carrier : ι → Finset α
  disjoint : (I : Set ι).PairwiseDisjoint carrier
  full_divides : ∀ i ∈ I, length i = (carrier i).card → s ∣ length i
  partial_large : ∀ i ∈ I, length i ≠ (carrier i).card → cutoff < (carrier i).card

theorem LargeCycleUnionFamily.nondividing_card_lt_four {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {length : ι → ℕ} {s cutoff : ℕ}
    (H : LargeCycleUnionFamily (α := α) I length s cutoff)
    (hn : Nat.card α < 4*(cutoff+1)) :
    (I.filter (fun i => ¬s ∣ length i)).card < 4 := by
  apply card_lt_four_of_disjoint_large _ H.carrier
  · intro i hi j hj hij
    exact H.disjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  · intro i hi
    obtain ⟨hi,hnd⟩ := Finset.mem_filter.mp hi
    exact H.partial_large i hi (fun he => hnd (H.full_divides i hi he))
  · exact hn

theorem LargeCycleUnionFamily.card_le_four {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {length : ι → ℕ} {s cutoff g : ℕ}
    (H : LargeCycleUnionFamily (α := α) I length s cutoff)
    (hn : Nat.card α < 4*(cutoff+1))
    (hpos : ∀ i ∈ I, 0 < length i) (hgs : g < s)
    (hgcd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.gcd (length i) (length j) ≤ g) :
    I.card ≤ 4 := by
  have hfull : (I.filter (fun i => length i = (H.carrier i).card)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hj
    by_contra hij
    have hdiv := Nat.dvd_gcd (H.full_divides i hi hei) (H.full_divides j hj hej)
    have hle := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hpos i hi)) hdiv).trans
      (hgcd i hi j hj hij)
    omega
  have hpartial : (I.filter (fun i => ¬length i = (H.carrier i).card)).card < 4 := by
    apply card_lt_four_of_disjoint_large _ H.carrier
    · intro i hi j hj hij
      exact H.disjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
    · intro i hi
      exact H.partial_large i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    · exact hn
  have hsum := Finset.card_filter_add_card_filter_not
    (s := I) (p := fun i => length i = (H.carrier i).card)
  omega

/-- Construct the disjoint unions from a genuine block system and
actual cycles of a bounded merging. -/
theorem exists_largeCycleUnionFamily {G : Subgroup (Perm α)}
    [IsPretransitive G α] {σ : Perm α} (hσ : σ ∈ G)
    {B : Set α} (hB : IsBlock G B) (hne : B.Nonempty)
    {M g cutoff : ℕ} {source : Multiset ℕ} (hM : 0 < M)
    (hm : IsMerging M source σ.partition.parts)
    (hgcd : ∀ d ∈ source, ∀ e ∈ source,
      d ≠ e → d ≤ cutoff → e ≤ cutoff → Nat.gcd d e ≤ g)
    (I : Finset (CycleIndex σ))
    (hinj : Set.InjOn (fun i => (cycleBlock σ i).card) I)
    (hunique : ∀ i ∈ I, source.count (cycleBlock σ i).card = 1)
    (hsmall : ∀ i ∈ I, (cycleBlock σ i).card ≤ cutoff)
    (hlong : ∀ i ∈ I, (g*M)*B.ncard < (cycleBlock σ i).card) :
    Nonempty (LargeCycleUnionFamily (α := α) I
      (fun i => (cycleBlock σ i).card) B.ncard cutoff) := by
  choose C hC a ha haC using exists_translated_block_meeting_cycle (G := G) hne σ
  let U (i : CycleIndex σ) := blockUnion (zpowers σ) (C i)
  have hcard (i : CycleIndex σ) : (C i).ncard = B.ncard := by
    obtain ⟨q,hq⟩ := hC i
    rw [←hq,Set.ncard_smul_set]
  have hcyc (i : CycleIndex σ) : IsBlock (zpowers σ) (C i) :=
    translated_block_cyclic hσ hB (hC i)
  have hsource (i : CycleIndex σ) (hi : i ∈ I) : (cycleBlock σ i).card ∈ source :=
    Multiset.count_pos.mp (hunique i hi ▸ Nat.zero_lt_one)
  have hpair (i : CycleIndex σ) (hi : i ∈ I) (j : CycleIndex σ) (hj : j ∈ I)
      (hij : i ≠ j) : Nat.gcd (cycleBlock σ i).card (cycleBlock σ j).card ≤ g :=
    hgcd _ (hsource i hi) _ (hsource j hj)
      (fun he => hij (hinj hi hj he)) (hsmall i hi) (hsmall j hj)
  refine ⟨{
    carrier := fun i => (U i).toFinite.toFinset
    disjoint := ?_
    full_divides := ?_
    partial_large := ?_ }⟩
  · intro i hi j hj hij
    apply Set.Finite.disjoint_toFinset.mpr
    apply blockUnions_disjoint_of_gcd hσ hB (hC i) (hC j)
      (ha i) (haC i) (ha j) (haC j) _ (hpair i hi j hj hij)
    rw [hcard]
    have h := hlong i hi
    have hgM : g ≤ g*M := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left g hM
    have hmul := Nat.mul_le_mul_right B.ncard hgM
    exact lt_of_le_of_lt hmul h
  · intro i hi he
    have hu : (U i).ncard = B.ncard*(orbit (zpowers σ) (C i)).ncard := by
      rw [show U i = blockUnion (zpowers σ) (C i) from rfl,
        blockUnion_card (hcyc i),hcard]
    rw [←Set.ncard_eq_toFinset_card,hu] at he
    exact ⟨_,he⟩
  · intro i hi he
    rw [←Set.ncard_eq_toFinset_card] at he ⊢
    apply partial_blockUnion_card_gt (hcyc i) (ha i) (haC i) hm
      (hunique i hi) (hsmall i hi) hgcd _ he
    rw [hcard]
    exact hlong i hi

end TaylorGalois.PermutationMerging
