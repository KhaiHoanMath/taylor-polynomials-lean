import TaylorGalois.InertiaHalfIncidence

/-!
# Four disjoint triples in degree twelve

Suppose the products of a fixed three-cycle with each of three others
of pairwise disjoint support belong to the group. If a permutation
fixes the first triple and moves only part of another, its commutator
with the corresponding product has support of size at most five.
Otherwise the six-point supports disjoint from the first triple are
precisely the three pairs of the remaining triples, which is excluded
by the incidence calculation.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical

namespace TaylorGalois.Inertia.Twelve

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {a b c d σ : Perm α} {A B C D S : Finset α}

private theorem comm_power (h : Commute σ b) (hb : b.IsThreeCycle)
    {x : α} (hx : x ∈ b.support) (he : σ x = x) : Disjoint b.support σ.support := by
  apply Finset.disjoint_left.mpr
  intro y hy
  obtain ⟨k,rfl⟩ := hb.isCycle.sameCycle (mem_support.mp hx) (mem_support.mp hy)
  rw [notMem_support, ← Perm.mul_apply, (h.zpow_right k).eq, Perm.mul_apply, he]

private theorem full_or_disjoint (hn : Nat.card α = 12) (h₂ : IsMultiplyPretransitive G α 2)
    (hnot : ¬ alternatingGroup α ≤ G)
    (hb : b.IsThreeCycle) (hd : a.Disjoint b) (h : a*b ∈ G)
    (hS : Supported G S) (hfix : Disjoint a.support S) :
    b.support ⊆ S ∨ Disjoint b.support S := by
  obtain ⟨σ,hσ,rfl⟩ := hS
  by_cases he : b.support ⊆ σ.support
  · exact Or.inl he
  right
  obtain ⟨x,hx,hx'⟩ := not_subset.mp he
  have hcom : Commute a σ := (disjoint_iff_disjoint_support.mpr hfix).commute
  have hmem : σ*b*σ⁻¹*b⁻¹ ∈ G := by
    rw [hd.commute.eq] at h
    have hm := G.mul_mem (G.mul_mem (G.mul_mem hσ h) (G.inv_mem hσ)) (G.inv_mem h)
    rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, hcom.inv_right.right_comm] at hm
    convert hm using 1
    group
  have hsize : (σ*b*σ⁻¹*b⁻¹).support.card ≤ 5 := by
    apply (card_le_card (support_mul_le _ _)).trans
    rw [support_inv,support_conj,Finset.sup_eq_union]
    have hi : 0 < ((b.support.map σ.toEmbedding) ∩ b.support).card := by
      apply card_pos.mpr
      refine ⟨x,mem_inter.mpr ⟨?_,hx⟩⟩
      exact mem_map.mpr ⟨x,hx,notMem_support.mp hx'⟩
    have hcard := card_union_add_card_inter (b.support.map σ.toEmbedding) b.support
    rw [card_map,hb.card_support] at hcard
    omega
  have hh : σ*b*σ⁻¹*b⁻¹ = 1 := by
    by_contra hne
    exact hnot (Short.of_support h₂ (by omega) hmem hne hsize)
  have hsb : Commute σ b := by
    change σ*b = b*σ
    calc
      _ = (σ*b*σ⁻¹*b⁻¹)*b*σ := by group
      _ = _ := by rw [hh,one_mul]
  exact comm_power hsb hb hx (notMem_support.mp hx')

omit [Fintype α] in
private theorem six_card (hB : B.card = 3) (hC : C.card = 3) (hBC : Disjoint B C) :
    (B ∪ C).card = 6 := by rw [card_union_of_disjoint hBC,hB,hC]

private theorem comp_pair (hn : Nat.card α = 12)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3) (hD : D.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (A ∪ B)ᶜ = C ∪ D := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    have hd : Disjoint (C ∪ D) (A ∪ B) := by
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hAC.symm,hBC.symm⟩,hAD.symm,hBD.symm⟩
    exact mem_compl.mpr (disjoint_left.mp hd hx)
  rw [card_compl,← Nat.card_eq_fintype_card,hn,six_card hA hB hAB,six_card hC hD hCD]

private theorem pair_of_two
    (hBC : Disjoint B C) (hB : B.card = 3) (hC : C.card = 3)
    (hD : D.card = 3) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (he : (A ∪ B)ᶜ = C ∪ D) (he' : (A ∪ C)ᶜ = B ∪ D)
    (hs : S.card = 6) (hfix : Disjoint A S)
    (hb : B ⊆ S ∨ Disjoint B S) (hc : C ⊆ S ∨ Disjoint C S) :
    S = B ∪ C ∨ S = B ∪ D ∨ S = C ∪ D := by
  rcases hb with hb|hb
  · rcases hc with hc|hc
    · exact .inl (eq_of_subset_of_card_le (union_subset hb hc)
        (by rw [hs,six_card hB hC hBC])).symm
    · right;left
      rw [← he']
      apply eq_of_subset_of_card_le
      · exact fun _ hx => mem_compl.mpr
          (disjoint_left.mp (disjoint_union_right.mpr ⟨hfix.symm,hc.symm⟩) hx)
      rw [he',six_card hB hD hBD,hs]
  right;right
  rw [← he]
  apply eq_of_subset_of_card_le
  · exact fun _ hx => mem_compl.mpr
      (disjoint_left.mp (disjoint_union_right.mpr ⟨hfix.symm,hb.symm⟩) hx)
  rw [he,six_card hC hD hCD,hs]

private theorem pair_supported (hab : a*b ∈ G) (hac : a*c ∈ G)
    (hd : b.Disjoint c) : Supported G (b.support ∪ c.support) := by
  have ht := G.mul_mem (G.inv_mem hab) hac
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at ht
  exact ⟨_,ht,by rw [hd.inv_left.support_mul,support_inv]⟩

omit [Fintype α] in
private theorem pair_ne (hc : C.card = 3) (hBC : Disjoint B C) (hCD : Disjoint C D) :
    B ∪ C ≠ B ∪ D := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  intro h
  have hx' : x ∈ B ∪ D := h ▸ mem_union_right B hx
  exact (mem_union.mp hx').elim (disjoint_left.mp hBC.symm hx) (disjoint_left.mp hCD hx)

theorem four_triples (hn : Nat.card α = 12) (h₂ : IsMultiplyPretransitive G α 2)
    (ha : a.IsThreeCycle) (hb : b.IsThreeCycle) (hc : c.IsThreeCycle) (hd : d.IsThreeCycle)
    (hab : a.Disjoint b) (hac : a.Disjoint c) (had : a.Disjoint d)
    (hbc : b.Disjoint c) (hbd : b.Disjoint d) (hcd : c.Disjoint d)
    (hub : a*b ∈ G) (huc : a*c ∈ G) (hud : a*d ∈ G) : alternatingGroup α ≤ G := by
  by_contra hnot
  let A := a.support
  let B := b.support
  let C := c.support
  let D := d.support
  have hA : A.card = 3 := ha.card_support
  have hB : B.card = 3 := hb.card_support
  have hC : C.card = 3 := hc.card_support
  have hD : D.card = 3 := hd.card_support
  have hAB : Disjoint A B := disjoint_iff_disjoint_support.mp hab
  have hAC : Disjoint A C := disjoint_iff_disjoint_support.mp hac
  have hAD : Disjoint A D := disjoint_iff_disjoint_support.mp had
  have hBC : Disjoint B C := disjoint_iff_disjoint_support.mp hbc
  have hBD : Disjoint B D := disjoint_iff_disjoint_support.mp hbd
  have hCD : Disjoint C D := disjoint_iff_disjoint_support.mp hcd
  have he := comp_pair hn hA hB hC hD hAB hAC hAD hBC hBD hCD
  have he' := comp_pair hn hA hC hB hD hAC hAB hAD hBC.symm hCD hBD
  have he'' := comp_pair hn hA hD hB hC hAD hAB hAC hBD.symm hCD.symm hBC
  have hbc' : B ∪ C ∈ family G := by
    rw [← he'']
    apply family_compl hn
    rw [family_iff,he'']
    exact ⟨six_card hA hD hAD,⟨_,hud,had.support_mul⟩,pair_supported hub huc hbc⟩
  have hbd' : B ∪ D ∈ family G := by
    rw [← he']
    apply family_compl hn
    rw [family_iff,he']
    exact ⟨six_card hA hC hAC,⟨_,huc,hac.support_mul⟩,pair_supported hub hud hbd⟩
  have hcd' : C ∪ D ∈ family G := by
    rw [← he]
    apply family_compl hn
    rw [family_iff,he]
    exact ⟨six_card hA hB hAB,⟨_,hub,hab.support_mul⟩,pair_supported huc hud hcd⟩
  have eq : ((family G).filter (fun S => Disjoint A S)) =
      {B ∪ C,B ∪ D,C ∪ D} := by
    ext S
    rw [mem_filter,mem_insert,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hs,hfix⟩
      obtain ⟨hs',hm,_⟩ := family_iff.mp hs
      exact pair_of_two hBC hB hC hD hBD hCD he he' hs' hfix
        (full_or_disjoint hn h₂ hnot hb hab hub hm hfix)
        (full_or_disjoint hn h₂ hnot hc hac huc hm hfix)
    rintro (rfl|rfl|rfl)
    · exact ⟨hbc',disjoint_union_right.mpr ⟨hAB,hAC⟩⟩
    · exact ⟨hbd',disjoint_union_right.mpr ⟨hAB,hAD⟩⟩
    · exact ⟨hcd',disjoint_union_right.mpr ⟨hAC,hAD⟩⟩
  apply not_three hn h₂ hA
  rw [eq]
  apply card_eq_three.mpr
  refine ⟨_,_,_,pair_ne hC hBC hCD,?_,?_,rfl⟩
  · rw [union_comm B C]
    exact pair_ne hB hBC.symm hBD
  · rw [union_comm B D,union_comm C D]
    exact pair_ne hB hBD.symm hBC

end TaylorGalois.Inertia.Twelve
