import TaylorGalois.PermutationBlocks
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Blocks meeting a long inertia orbit

The argument is purely about finite permutation actions.  If a block meets an
orbit much larger than its complement, and the block itself is small, the block
must lie in that orbit.  In particular, an odd long orbit forces the block size
to be odd.  This is useful when passing total complexity to the orbit fields
that occur in the larger-multiplier families.
-/

open MulAction Subgroup Set
open scoped Pointwise

namespace TaylorGalois.Tail

variable {G α : Type*} [Group G] [MulAction G α]

/-- Cutting a block by an invariant set does not change its stabilizer, provided
the intersection is nonempty. -/
theorem stabilizer_inter_eq_of_fixed {B S : Set α} (hB : IsBlock G B)
    (hS : IsFixedBlock G S) (hne : (B ∩ S).Nonempty) :
    stabilizer G (B ∩ S) = stabilizer G B := by
  obtain ⟨x, hxB, hxS⟩ := hne
  apply le_antisymm
  · intro g hg
    change g • B = B
    apply hB.smul_eq_of_mem hxB
    have hx : g • x ∈ B ∩ S := by
      rw [← show g • (B ∩ S) = B ∩ S from hg]
      exact smul_mem_smul_set ⟨hxB, hxS⟩
    exact hx.1
  · intro g hg
    change g • (B ∩ S) = B ∩ S
    rw [smul_set_inter, show g • B = B from hg, hS g]

/-- The translates of a block contained in an invariant set are pairwise
disjoint and all have the same size. -/
theorem block_mul_orbit_card_le_fixed [Finite α] {B S : Set α}
    (hB : IsBlock G B) (hS : IsFixedBlock G S) (hBS : B ⊆ S) :
    B.ncard * (orbit G B).ncard ≤ S.ncard := by
  have hu : (⋃ T ∈ orbit G B, T) ⊆ S := by
    intro x hx
    obtain ⟨T, ⟨g, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
    have hsub : g • B ⊆ g • S := Set.image_mono hBS
    simpa only [hS g] using hsub hx
  have hd : (orbit G B).PairwiseDisjoint id :=
    isBlock_iff_pairwiseDisjoint_range_smul.mp hB
  have hr (T : Set α) (hT : T ∈ orbit G B) : T.ncard = B.ncard := by
    obtain ⟨g, rfl⟩ := hT
    exact Set.ncard_smul_set g B
  have heq : (⋃ T ∈ orbit G B, T).ncard =
      B.ncard * (orbit G B).ncard := by
    rw [Set.Finite.ncard_biUnion (orbit G B).toFinite (fun T _ ↦ T.toFinite) hd,
      finsum_mem_congr rfl hr,
      finsum_mem_eq_finite_toFinset_sum _ (orbit G B).toFinite]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Set.ncard_eq_toFinset_card]
  rw [← heq]
  exact Set.ncard_le_ncard hu

/-- A block meeting a sufficiently long orbit lies entirely in that orbit.
The quantitative bound keeps the block size visible. -/
theorem block_subset_long_orbit [Finite α] {B : Set α} (hB : IsBlock G B)
    {x : α} (hx : x ∈ B)
    (hl : (B.ncard - 1) * (orbit G x)ᶜ.ncard < (orbit G x).ncard) :
    B ⊆ orbit G x := by
  by_contra hsub
  obtain ⟨y, hyB, hyO⟩ := Set.not_subset.mp hsub
  let O := orbit G x
  have hO : IsFixedBlock G O := .orbit x
  have hOc : IsFixedBlock G Oᶜ := by
    intro g
    rw [smul_set_compl, hO g]
  have hD : IsBlock G (B ∩ O) := hB.inter hO.isBlock
  have hC : IsBlock G (B ∩ Oᶜ) := hB.inter hOc.isBlock
  have hxD : x ∈ B ∩ O := ⟨hx, mem_orbit_self x⟩
  have hyC : y ∈ B ∩ Oᶜ := ⟨hyB, hyO⟩
  have hDb : stabilizer G (B ∩ O) = stabilizer G B :=
    stabilizer_inter_eq_of_fixed hB hO ⟨x, hxD⟩
  have hCb : stabilizer G (B ∩ Oᶜ) = stabilizer G B :=
    stabilizer_inter_eq_of_fixed hB hOc ⟨y, hyC⟩
  have ht : (orbit G (B ∩ O)).ncard = (orbit G (B ∩ Oᶜ)).ncard := by
    rw [← index_stabilizer, ← index_stabilizer, hDb, hCb]
  have hm : (B ∩ O).ncard * (orbit G (B ∩ Oᶜ)).ncard = O.ncard := by
    rw [← ht]
    exact block_mul_orbit_card hD hxD Set.inter_subset_right
  have hc := block_mul_orbit_card_le_fixed hC hOc Set.inter_subset_right
  have hcp : 1 ≤ (B ∩ Oᶜ).ncard := (Set.ncard_pos).mpr ⟨y, hyC⟩
  have htO : (orbit G (B ∩ Oᶜ)).ncard ≤ Oᶜ.ncard := by
    have h := Nat.mul_le_mul_right (orbit G (B ∩ Oᶜ)).ncard hcp
    simpa only [one_mul] using h.trans hc
  have hdB : (B ∩ O).ncard ≤ B.ncard - 1 := by
    have hproper : B ∩ O ⊂ B := by
      refine ⟨Set.inter_subset_left, ?_⟩
      intro hb
      exact hyO (hb hyB).2
    have hlt := Set.ncard_lt_ncard hproper
    omega
  have hbound : O.ncard ≤ (B.ncard - 1) * Oᶜ.ncard := by
    rw [← hm]
    exact Nat.mul_le_mul hdB htO
  exact hl.not_ge hbound

/-- The block size divides a sufficiently long orbit that meets it. -/
theorem block_card_dvd_long_orbit [Finite α] {B : Set α} (hB : IsBlock G B)
    {x : α} (hx : x ∈ B)
    (hl : (B.ncard - 1) * (orbit G x)ᶜ.ncard < (orbit G x).ncard) :
    B.ncard ∣ (orbit G x).ncard := by
  exact ⟨_, (block_mul_orbit_card hB hx (block_subset_long_orbit hB hx hl)).symm⟩

/-- An odd long orbit forces every sufficiently small block meeting it to have
odd size. -/
theorem block_odd_of_long_odd_orbit [Finite α] {B : Set α} (hB : IsBlock G B)
    {x : α} (hx : x ∈ B)
    (hl : (B.ncard - 1) * (orbit G x)ᶜ.ncard < (orbit G x).ncard)
    (ho : Odd (orbit G x).ncard) : Odd B.ncard :=
  ho.of_dvd_nat (block_card_dvd_long_orbit hB hx hl)

/-- If one subgroup fixes a point, a proper normal-subgroup orbit has size
at most the complement of any orbit of the first subgroup.  In the inertia
application this bounds the block size by the number of unit roots. -/
theorem normal_orbit_card_le_complement_of_fixed [Finite α] [IsPretransitive G α]
    (H I : Subgroup G) [H.Normal] (x z : α)
    (hz : ∀ g : I, g • z = z) (hH : orbit H x ≠ Set.univ) :
    (orbit H x).ncard ≤ (orbit I x)ᶜ.ncard := by
  let B := orbit H x
  let Z := orbit H z
  let O := orbit I x
  have hB : IsBlock G B := IsBlock.orbit_of_normal x
  have hZ (g : I) : (g : G) • Z = Z := by
    change (g : G) • orbit H z = orbit H z
    rw [smul_orbit_eq_orbit_smul, show (g : G) • z = z from hz g]
  have hcardZ : Z.ncard = B.ncard := by
    obtain ⟨g, hg⟩ := exists_smul_eq G x z
    have he : g • B = Z := by
      change g • orbit H x = orbit H z
      rw [smul_orbit_eq_orbit_smul, hg]
    rw [← he, Set.ncard_smul_set]
  by_cases hBZ : B = Z
  · have hxZ : x ∈ Z := hBZ ▸ (show x ∈ B from mem_orbit_self x)
    have hOB : O ⊆ B := by
      rintro y ⟨g, rfl⟩
      change (g : G) • x ∈ B
      rw [hBZ, ← hZ g]
      exact smul_mem_smul_set hxZ
    have hle := Set.ncard_le_ncard hOB
    have htwo : 2*B.ncard ≤ Nat.card α := by
      by_contra! hlt
      exact hH (hB.eq_univ_of_card_lt (by simpa only [mul_comm] using hlt))
    have hsum := Set.ncard_add_ncard_compl O
    change B.ncard ≤ Oᶜ.ncard
    omega
  · have hZO : Z ⊆ Oᶜ := by
      intro y hyZ hyO
      obtain ⟨g, hg⟩ := hyO
      have hxZ : x ∈ Z := by
        have hval : (g : G) • x = y := hg
        have hgx : (g : G) • x ∈ Z := by rw [hval]; exact hyZ
        rw [← hZ g] at hgx
        exact smul_mem_smul_set_iff.mp hgx
      exact hBZ (orbit_eq_iff.mpr hxZ)
    change B.ncard ≤ Oᶜ.ncard
    rw [← hcardZ]
    exact Set.ncard_le_ncard hZO

end TaylorGalois.Tail
