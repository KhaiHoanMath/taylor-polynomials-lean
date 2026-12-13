import TaylorGalois.TailLargerOrbits
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cyclic unions of blocks

The blocks met by one permutation cycle form an invariant union. Every
other cycle in this union has length divisible by the number of these
blocks. This is the block-system observation used in the random
permutation argument of Bary-Soroker--Koukoulopoulos--Kozma, Section 12.2.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open MulAction Subgroup Set
open scoped Pointwise Classical

variable {G α : Type*} [Group G] [MulAction G α]

/-- The union of all translates of a block under the acting subgroup. -/
def blockUnion (G : Type*) [Group G] [MulAction G α] (B : Set α) : Set α :=
  ⋃ T ∈ orbit G B, T

theorem mem_blockUnion {B : Set α} {y : α} :
    y ∈ blockUnion G B ↔ ∃ g : G, y ∈ g • B := by
  constructor
  · intro hy
    obtain ⟨T,hT,hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨g,rfl⟩ := hT
    exact ⟨g,hy⟩
  · rintro ⟨g,hy⟩
    exact mem_iUnion₂.mpr ⟨g • B,⟨g,rfl⟩,hy⟩

theorem blockUnion_fixed (B : Set α) : IsFixedBlock G (blockUnion G B) := by
  intro g
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hx⟩ := mem_blockUnion.mp hx
    apply mem_blockUnion.mpr
    exact ⟨g*h,by simpa only [mul_smul] using smul_mem_smul_set (a := g) hx⟩
  · intro hy
    obtain ⟨h,hy⟩ := mem_blockUnion.mp hy
    refine ⟨g⁻¹ • y,?_,smul_inv_smul g y⟩
    apply mem_blockUnion.mpr
    exact ⟨g⁻¹*h,by simpa only [mul_smul] using smul_mem_smul_set (a := g⁻¹) hy⟩

theorem blockUnion_card [Finite α] {B : Set α} (hB : IsBlock G B) :
    (blockUnion G B).ncard = B.ncard*(orbit G B).ncard := by
  have hd : (orbit G B).PairwiseDisjoint id :=
    isBlock_iff_pairwiseDisjoint_range_smul.mp hB
  have hr (T : Set α) (hT : T ∈ orbit G B) : T.ncard = B.ncard := by
    obtain ⟨g,rfl⟩ := hT
    exact Set.ncard_smul_set g B
  rw [blockUnion,Set.Finite.ncard_biUnion (orbit G B).toFinite
    (fun T _ => T.toFinite) hd,finsum_mem_congr rfl hr,
    finsum_mem_eq_finite_toFinset_sum _ (orbit G B).toFinite]
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,←Set.ncard_eq_toFinset_card]

theorem block_inter_orbit_card {B : Set α} (hB : IsBlock G B)
    {x : α} (hx : x ∈ B) :
    (B ∩ orbit G x).ncard*(orbit G B).ncard = (orbit G x).ncard := by
  have hO : IsFixedBlock G (orbit G x) := .orbit x
  have hD : IsBlock G (B ∩ orbit G x) := hB.inter hO.isBlock
  have hxD : x ∈ B ∩ orbit G x := ⟨hx,mem_orbit_self x⟩
  have hstab := Tail.stabilizer_inter_eq_of_fixed hB hO ⟨x,hxD⟩
  have he := block_mul_orbit_card hD hxD inter_subset_right
  rwa [←index_stabilizer,hstab,index_stabilizer] at he

theorem numBlocks_dvd_orbit {B : Set α} (hB : IsBlock G B)
    {x : α} (hx : x ∈ B) : (orbit G B).ncard ∣ (orbit G x).ncard := by
  exact ⟨(B ∩ orbit G x).ncard,by rw [←block_inter_orbit_card hB hx,Nat.mul_comm]⟩

theorem blockUnion_orbit_dvd {B : Set α} (hB : IsBlock G B)
    {y : α} (hy : y ∈ blockUnion G B) :
    (orbit G B).ncard ∣ (orbit G y).ncard := by
  obtain ⟨g,hy⟩ := mem_blockUnion.mp hy
  have he := numBlocks_dvd_orbit (hB.translate g) hy
  rwa [orbit_smul] at he

theorem blockUnion_orbit_subset {B : Set α} {y : α} (hy : y ∈ blockUnion G B) :
    orbit G y ⊆ blockUnion G B := by
  rintro z ⟨g,rfl⟩
  rw [←blockUnion_fixed B g]
  exact smul_mem_smul_set hy

/-- For a cyclic action these orbit cardinalities are the exact cycle lengths. -/
theorem cyclic_blockUnion_period_dvd [Fintype α] (σ : Equiv.Perm α)
    {B : Set α} (hB : IsBlock (zpowers σ) B)
    {y : α} (hy : y ∈ blockUnion (zpowers σ) B) :
    (orbit (zpowers σ) B).ncard ∣ Function.minimalPeriod σ y := by
  have hd := blockUnion_orbit_dvd hB hy
  have he : Function.minimalPeriod σ y = (orbit (zpowers σ) y).ncard := by
    rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact MulAction.minimalPeriod_eq_card σ y
  rwa [he]

end TaylorGalois.PermutationMerging
