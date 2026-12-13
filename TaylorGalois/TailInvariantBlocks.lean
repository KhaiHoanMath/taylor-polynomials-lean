import TaylorGalois.TailOrbitDivisibility

/-!
# An invariant fiber bounds every proper block

If a subgroup has a long orbit and an invariant set of coprime size,
every proper block in a transitive ambient action fits into the
complement of the long orbit.
-/

noncomputable section
namespace TaylorGalois.Tail
open MulAction Subgroup Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

theorem block_mul_orbit_card_eq_fixed {B S : Set X} (hB : IsBlock G B)
    (hS : IsFixedBlock G S) (hBS : B ⊆ S)
    (hc : ∀ x ∈ S, ∃ g : G, x ∈ g • B) :
    B.ncard*(orbit G B).ncard = S.ncard := by
  have hu : (⋃ T ∈ orbit G B, T) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨T,⟨g,rfl⟩,hx⟩ := Set.mem_iUnion₂.mp hx
      have hsub : g • B ⊆ g • S := Set.image_mono hBS
      simpa only [hS g] using hsub hx
    · intro hx
      obtain ⟨g,hg⟩ := hc x hx
      exact Set.mem_iUnion₂.mpr ⟨g • B,⟨g,rfl⟩,hg⟩
  have hd : (orbit G B).PairwiseDisjoint id :=
    isBlock_iff_pairwiseDisjoint_range_smul.mp hB
  have hr (T : Set X) (hT : T ∈ orbit G B) : T.ncard = B.ncard := by
    obtain ⟨g,rfl⟩ := hT
    exact Set.ncard_smul_set g B
  rw [← hu,Set.Finite.ncard_biUnion (orbit G B).toFinite (fun T _ => T.toFinite) hd,
    finsum_mem_congr rfl hr,
    finsum_mem_eq_finite_toFinset_sum _ (orbit G B).toFinite]
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,← Set.ncard_eq_toFinset_card]

theorem orbit_blocks_eq_of_large {B : Set X} (hB : IsBlock G B)
    (I : Subgroup G) {x : X} (hx : x ∈ B)
    (hl : (orbit I x)ᶜ.ncard < B.ncard) : orbit I B = orbit G B := by
  apply Set.Subset.antisymm
  · rintro T ⟨i,rfl⟩
    exact ⟨(i : G),rfl⟩
  · rintro T ⟨g,rfl⟩
    have hmeet : (g • B ∩ orbit I x).Nonempty := by
      by_contra h
      have ht : g • B ⊆ (orbit I x)ᶜ := by
        intro y hy hO
        exact h ⟨y,hy,hO⟩
      have hc := Set.ncard_le_ncard ht
      rw [Set.ncard_smul_set] at hc
      exact hl.not_ge hc
    obtain ⟨y,hyB,i,hi⟩ := hmeet
    have he : g • B = (i : G) • B :=
      hB.smul_eq_smul_of_nonempty ⟨y,hyB,hi ▸ smul_mem_smul_set hx⟩
    exact ⟨i,he.symm⟩

variable [IsPretransitive G X]

theorem numBlocks_dvd_fixed_of_orbit_eq {B S : Set X} (hB : IsBlock G B)
    (I : Subgroup G) {x : X} (hx : x ∈ B)
    (he : orbit I B = orbit G B) (hS : IsFixedBlock I S) :
    (orbit G B).ncard ∣ S.ncard := by
  by_cases hne : S.Nonempty
  · let D := B ∩ S
    have hD : IsBlock I D := hB.subgroup.inter hS.isBlock
    have hcover (y : X) (hy : y ∈ S) : ∃ i : I, y ∈ i • D := by
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      have hT : g • B ∈ orbit I B := he.symm ▸ (show g • B ∈ orbit G B from ⟨g,rfl⟩)
      obtain ⟨i,hi⟩ := hT
      refine ⟨i,?_⟩
      change y ∈ i • (B ∩ S)
      rw [smul_set_inter,hS i]
      change (i : G) • B = g • B at hi
      change y ∈ (i : G) • B ∩ S
      rw [hi]
      exact ⟨hg ▸ smul_mem_smul_set hx,hy⟩
    have hDne : D.Nonempty := by
      obtain ⟨y,hy⟩ := hne
      obtain ⟨i,hi⟩ := hcover y hy
      exact ⟨i⁻¹ • y,by simpa using smul_mem_smul_set (a := i⁻¹) hi⟩
    have hstab : stabilizer I D = stabilizer I B :=
      stabilizer_inter_eq_of_fixed hB.subgroup hS hDne
    have hcards : (orbit I D).ncard = (orbit G B).ncard := by
      rw [← index_stabilizer,hstab,index_stabilizer,he]
    have hprod := block_mul_orbit_card_eq_fixed hD hS (show D ⊆ S from inter_subset_right) hcover
    rw [hcards] at hprod
    exact ⟨D.ncard,by simpa only [mul_comm] using hprod.symm⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.ncard_empty]
    exact dvd_zero _

theorem proper_block_le_complement_of_coprime_fixed {B S : Set X}
    (hB : IsBlock G B) (I : Subgroup G) {x : X} (hx : x ∈ B)
    (hS : IsFixedBlock I S) (hc : (orbit I x).ncard.Coprime S.ncard)
    (hproper : B ≠ univ) : B.ncard ≤ (orbit I x)ᶜ.ncard := by
  by_contra! hl
  have he := orbit_blocks_eq_of_large hB I hx hl
  have hd₁ : (orbit G B).ncard ∣ (orbit I x).ncard :=
    (block_small_or_numBlocks_dvd_orbit hB I hx).resolve_left hl.not_ge
  have hd₂ := numBlocks_dvd_fixed_of_orbit_eq hB I hx he hS
  have hone : (orbit G B).ncard = 1 := Nat.eq_one_of_dvd_one (by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd hd₁ hd₂)
  have hbcard := hB.ncard_block_mul_ncard_orbit_eq ⟨x,hx⟩
  rw [hone,mul_one] at hbcard
  apply hproper
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
  rw [Set.ncard_univ,hbcard]

end TaylorGalois.Tail
