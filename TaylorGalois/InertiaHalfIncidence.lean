import TaylorGalois.InertiaHalfShort

/-!
# A degree twelve incidence obstruction

Take a complement-stable family of six-point sets preserved by a doubly
transitive action. For any triple, the number of sets disjoint from it cannot equal three. Indeed, the number of sets separating a
specified ordered pair is 3/11 of the size of the family. Counting
separations cyclically around the triple would force the size to be 33,
which contradicts complement stability.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical

namespace TaylorGalois.Inertia.Twelve

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    {S : Finset α}

def Supported (G : Subgroup (Perm α)) (S : Finset α) : Prop :=
  ∃ σ ∈ G, σ.support = S

noncomputable def family (G : Subgroup (Perm α)) : Finset (Finset α) :=
  univ.filter fun S => S.card = 6 ∧ Supported G S ∧ Supported G Sᶜ

theorem family_iff :
    S ∈ family G ↔ S.card = 6 ∧ Supported G S ∧ Supported G Sᶜ := by simp [family]

theorem family_compl (hn : Nat.card α = 12) (h : S ∈ family G) : Sᶜ ∈ family G := by
  obtain ⟨hc,hs,ht⟩ := family_iff.mp h
  rw [family_iff,card_compl, ← Nat.card_eq_fintype_card, hn,hc,compl_compl]
  exact ⟨by decide,ht,hs⟩

theorem family_stable {g : Perm α} (hg : g ∈ G) (h : S ∈ family G) :
    g.finsetCongr S ∈ family G := by
  obtain ⟨hc,⟨u,hu,he⟩,⟨v,hv,he'⟩⟩ := family_iff.mp h
  rw [family_iff,finsetCongr_apply,card_map]
  refine ⟨hc,⟨_,G.mul_mem (G.mul_mem hg hu) (G.inv_mem hg),?_⟩,
    ⟨_,G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg),?_⟩⟩
  · rw [support_conj,he]
  · rw [support_conj,he']
    ext x
    rw [mem_map_equiv,mem_compl,mem_compl,mem_map_equiv]

noncomputable section

private def hit (G : Subgroup (Perm α)) (x : α) : ℕ :=
  ∑ S ∈ family G, if x ∈ S then 1 else 0

private def cut (G : Subgroup (Perm α)) (x y : α) : ℕ :=
  ∑ S ∈ family G, if x ∈ S ∧ y ∉ S then 1 else 0

private def miss (G : Subgroup (Perm α)) (A : Finset α) : ℕ :=
  ∑ S ∈ family G, if Disjoint A S then 1 else 0

private theorem complement_sum (hn : Nat.card α = 12) (f : Finset α → ℕ) :
    ∑ S ∈ family G, f Sᶜ = ∑ S ∈ family G, f S := by
  apply sum_nbij' (·ᶜ) (·ᶜ)
  · exact fun _ h => family_compl hn h
  · exact fun _ h => family_compl hn h
  · intros; simp
  · intros; simp
  · intros; rfl

private theorem twice_hit (hn : Nat.card α = 12) (x : α) :
    2 * hit G x = (family G).card := by
  unfold hit
  rw [two_mul]
  nth_rw 1 [← complement_sum hn (fun S => if x ∈ S then 1 else 0)]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ family G, 1 := by
      apply sum_congr rfl
      intro S _
      by_cases h : x ∈ S <;> simp [h]
    _ = _ := by simp

private theorem cut_eq (h₂ : IsMultiplyPretransitive G α 2) {x y u v : α}
    (hxy : x ≠ y) (huv : u ≠ v) : cut G x y = cut G u v := by
  obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp h₂ hxy huv
  change g.val x = u at hg
  change g.val y = v at hg'
  subst u v
  apply sum_nbij' g.val.finsetCongr g.val.symm.finsetCongr
  · exact fun _ h => family_stable g.property h
  · exact fun _ h => family_stable (G.inv_mem g.property) h
  · exact fun _ _ => g.val.finsetCongr.symm_apply_apply _
  · exact fun _ _ => g.val.finsetCongr.apply_symm_apply _
  intro S _
  simp only [finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]

private theorem cut_count (hn : Nat.card α = 12) (h₂ : IsMultiplyPretransitive G α 2)
    {x y : α} (hxy : x ≠ y) : 11 * cut G x y = 6 * hit G x := by
  have h : ∑ u : α, cut G x u = 11 * cut G x y := by
    rw [← add_sum_erase _ _ (mem_univ x)]
    have hzero : cut G x x = 0 := by simp [cut]
    rw [hzero,zero_add,sum_congr rfl (fun u hu => cut_eq h₂ (mem_erase.mp hu).1.symm hxy),
      sum_const,card_erase_of_mem (mem_univ x),card_univ, ← Nat.card_eq_fintype_card,hn,
      smul_eq_mul]
  rw [← h]
  unfold cut hit
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro S hS
  by_cases hx : x ∈ S
  · simp only [hx,true_and,if_true,sum_boole,Nat.cast_id,mul_one]
    rw [filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff,card_compl,← Nat.card_eq_fintype_card,
      hn,(family_iff.mp hS).1]
  · simp [hx]

private theorem triple_count (hn : Nat.card α = 12) (x y z : α) :
    2 * miss G {x,y,z} + cut G x y + cut G y z + cut G z x = (family G).card := by
  let f := fun S : Finset α => if Disjoint ({x,y,z} : Finset α) S then 1 else 0
  have h : 2 * miss G {x,y,z} = (∑ S ∈ family G, f Sᶜ) + ∑ S ∈ family G, f S := by
    rw [complement_sum hn,two_mul]
    rfl
  rw [h]
  unfold cut
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ family G, 1 := by
      apply sum_congr rfl
      intro S _
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
        simp [f,Finset.disjoint_insert_left,hx,hy,hz]
    _ = _ := by simp

theorem not_three (hn : Nat.card α = 12) (h₂ : IsMultiplyPretransitive G α 2)
    {A : Finset α} (hA : A.card = 3) :
    ((family G).filter (fun S => Disjoint A S)).card ≠ 3 := by
  intro h
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hA
  have hh := twice_hit (G:=G) hn x
  have hc := cut_count hn h₂ hxy
  have ht := triple_count (G:=G) hn x y z
  rw [cut_eq h₂ hyz hxy,cut_eq h₂ hxz.symm hxy,miss,sum_boole,Nat.cast_id,h] at ht
  omega

end
end TaylorGalois.Inertia.Twelve
