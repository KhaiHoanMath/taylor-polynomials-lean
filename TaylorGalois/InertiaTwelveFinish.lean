import TaylorGalois.InertiaTwelveMeet
import TaylorGalois.InertiaHalfTriples

/-!
# The degree twelve criterion

The elements of types (11,1), (9,3) and (6,6) suffice. A Sylow
three-subgroup supplies a permutation moving the outer triple and one
orbit of the cube. Conjugating by the nine-cycle with its accompanying
three-cycle produces the remaining two products required for the
incidence obstruction.
-/

open Equiv Equiv.Perm Finset MulAction
open scoped Classical
namespace TaylorGalois.Inertia.Twelve

variable {α : Type*} [Fintype α] [DecidableEq α] {P G : Subgroup (Perm α)}
  {σ τ v a b : Perm α} {U : Finset α}

private theorem three_commute (ha : a.IsThreeCycle)
    (hs : ∀ x, σ x ∈ a.support ↔ x ∈ a.support)
    (ho : ∀ x ∈ a.support, (σ^3) x = x) : Commute σ a := by
  ext x
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hx : x ∈ a.support
  · have hax := apply_mem_support.mpr hx
    have h1 := (hs x).mpr hx
    have h2 := (hs _).mpr hax
    have h3 := (hs _).mpr (apply_mem_support.mpr hax)
    have h4 := ha.nodup_iff_mem_support.mpr hx
    have h5 : a (a (a x)) = x := by
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_two, ← pow_succ, show 2+1=3 by rfl, ← ha.orderOf,
        pow_orderOf_eq_one];rfl
    have h6 := ho x hx
    have h7 := ho (a x) hax
    have h8 := σ.injective
    simp only [ha.support_eq_iff_mem_support.mpr hx,mem_insert,mem_singleton] at h1 h2 h3
    simp only [pow_succ,pow_zero,one_mul,Perm.mul_apply] at h6 h7
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at h4
    grind
  · rw [notMem_support.mp hx,notMem_support.mp ((hs x).not.mpr hx)]

private theorem split_six (hn : Nat.card α = 12) (h : Nine σ U)
    (hv : v.support.card = 6) (hu : Uᶜ ⊆ v.support)
    (hs : ∀ x, v x ∈ U ↔ x ∈ U) :
    ∃ a b : Perm α, a*b = v ∧ a.IsThreeCycle ∧ b.IsThreeCycle ∧
      a.support = Uᶜ ∧ b.support ⊆ U ∧ Commute σ a := by
  let s := fun x => x ∉ U
  have hs' : ∀ x, s (v x) ↔ s x := fun x => (hs x).not
  let a : Perm α := ofSubtype (v.subtypePerm hs')
  let b := a⁻¹ * v
  have ha (x : α) (hx : x ∉ U) : a x = v x := by
    unfold a
    rw [ofSubtype_apply_of_mem _ (show s x from hx)]
    rfl
  have ha' (x : α) (hx : x ∈ U) : a x = x :=
    ofSubtype_apply_of_not_mem _ (show ¬s x from not_not.mpr hx)
  have he : a.support = Uᶜ := by
    ext x
    by_cases hx : x ∈ U
    · simp [ha' _ hx,hx]
    rw [mem_support,ha x hx,mem_compl]
    exact iff_of_true (mem_support.mp (hu (mem_compl.mpr hx))) hx
  have hab : a*b = v := mul_inv_cancel_left _ _
  have hsub : b.support ⊆ U := by
    intro x hx
    by_contra h'
    apply mem_support.mp hx
    unfold b
    rw [Perm.mul_apply,← ha x h']
    exact a.symm_apply_apply _
  have hd : a.Disjoint b := disjoint_iff_disjoint_support.mpr (by
    rw [he]
    exact disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (hsub hy))
  have hac : a.IsThreeCycle := card_support_eq_three_iff.mp (by
    rw [he,card_compl,← Nat.card_eq_fintype_card,hn,h.card])
  have hbc : b.IsThreeCycle := card_support_eq_three_iff.mp (by
    rw [← hab,hd.card_support_mul,hac.card_support] at hv;omega)
  refine ⟨a,b,hab,hac,hbc,he,hsub,three_commute hac ?_ ?_⟩
  · intro x
    rw [he,mem_compl,mem_compl]
    simpa using (h.mem_iff x 1).not
  intro x hx
  exact notMem_support.mp (by rw [h.supp];exact mem_compl.mp (he ▸ hx))

private theorem disjoint_shift (h : Nine σ U) (hb : b.IsThreeCycle)
    (hsub : b.support ⊆ U) (hc : Commute (σ^3) b) (i : ℕ) (hi : ¬3 ∣ i) :
    b.Disjoint (σ^i * b * (σ^i)⁻¹) := by
  apply disjoint_iff_disjoint_support.mpr
  rw [support_conj]
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy'
  have hle : ((σ^3).cycleOf x).support ⊆ b.support := by
    intro z hz
    obtain ⟨j,rfl⟩ := (mem_support_cycleOf_iff.mp hz).1
    apply mem_support.mpr
    rw [← Perm.mul_apply, ← (hc.zpow_left j).eq, Perm.mul_apply]
    exact ((σ^3)^j).injective.ne (mem_support.mp hx)
  have he := eq_of_subset_of_card_le hle (by rw [hb.card_support,h.cube_card (hsub hx)])
  rw [← he] at hy
  exact hi ((h.same_iff (hsub hx) (show (σ^i) x = _ from rfl)).mp (mem_support_cycleOf_iff.mp hy).1)

private theorem packet (hn : Nat.card α = 12) (h₂ : IsMultiplyPretransitive G α 2)
    (h : Nine σ U) (hσ : σ ∈ G) (hv : a*b ∈ G)
    (ha : a.IsThreeCycle) (hb : b.IsThreeCycle)
    (he : a.support = Uᶜ) (hsub : b.support ⊆ U)
    (hc : Commute σ a) (hc' : Commute (σ^3) b) : alternatingGroup α ≤ G := by
  let f (i : ℕ) := σ^i * b * (σ^i)⁻¹
  have htrip (i : ℕ) : (f i).IsThreeCycle := card_support_eq_three_iff.mp (by
    unfold f;rw [card_support_conj,hb.card_support])
  have hd (i : ℕ) : a.Disjoint (f i) := by
    apply disjoint_iff_disjoint_support.mpr
    unfold f
    rw [he,support_conj]
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx'
    exact mem_compl.mp hx ((h.mem_iff y i).mpr (hsub hy))
  have hg (i : ℕ) : a * f i ∈ G := by
    have hm := G.mul_mem (G.mul_mem (G.pow_mem hσ i) hv) (G.inv_mem (G.pow_mem hσ i))
    rwa [← mul_assoc, (hc.pow_left i).eq, mul_assoc,mul_assoc] at hm
  have hab : a.Disjoint b := disjoint_iff_disjoint_support.mpr (by
    rw [he]
    exact disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (hsub hy))
  have hd₁ := disjoint_shift h hb hsub hc' 1 (by decide)
  have hd₂ := disjoint_shift h hb hsub hc' 2 (by decide)
  have hd₃ : (f 1).Disjoint (f 2) := by
    have hh := hd₁.conj (σ^1)
    unfold f
    convert hh using 1
    group
  exact four_triples hn h₂ ha hb (htrip 1) (htrip 2) hab (hd 1) (hd 2) hd₁ hd₂ hd₃ hv
    (hg 1) (hg 2)

private theorem fixed_free (hn : Nat.card α = 12) (hσ : σ ∈ G)
    (hc : σ.cycleType = {6} + {6}) :
    ∃ τ ∈ G, τ^3 = 1 ∧ ∀ x, τ x ≠ x := by
  obtain ⟨a,b,rfl,hd,ha,hb,he,hf⟩ := Short.split_type hc
  have ho : orderOf a = 6 := ha.orderOf.trans he
  have ho' : orderOf b = 6 := hb.orderOf.trans hf
  have h₁ := ha.support_pow_eq_iff.mpr (show ¬ orderOf a ∣ 2 by rw [ho];decide)
  have h₂ := hb.support_pow_eq_iff.mpr (show ¬ orderOf b ∣ 2 by rw [ho'];decide)
  refine ⟨(a*b)^2,G.pow_mem hσ 2,?_,?_⟩
  · rw [← pow_mul,hd.commute.mul_pow,show 2*3=6 by rfl]
    rw [show a^6 = 1 by rw [← ho,pow_orderOf_eq_one],
      show b^6 = 1 by rw [← ho',pow_orderOf_eq_one],one_mul]
  have hd' : (a^2).Disjoint (b^2) := disjoint_iff_disjoint_support.mpr (by
    rw [h₁,h₂];exact disjoint_iff_disjoint_support.mp hd)
  have he' : ((a*b)^2).support = univ := eq_univ_of_card _ (by
    rw [hd.commute.mul_pow,hd'.card_support_mul,h₁,h₂,he,hf,← Nat.card_eq_fintype_card,hn])
  intro x
  exact mem_support.mp (by rw [he'];exact mem_univ _)

theorem twelve [IsPretransitive G α] (hn : Nat.card α = 12)
    (h₁₁ : ∃ σ ∈ G, σ.cycleType = {11})
    (h₉ : ∃ σ ∈ G, σ.cycleType = {9} + {3})
    (h₆ : ∃ σ ∈ G, σ.cycleType = {6} + {6}) : alternatingGroup α ≤ G := by
  obtain ⟨u,hu,hu'⟩ := h₁₁
  have h₂ := Short.double_type (n:=11) hn hu hu'
  obtain ⟨σ,hσ,hc⟩ := h₉
  obtain ⟨U,h⟩ := Nine.of_type hc
  obtain ⟨w,hw,hw'⟩ := h₆
  obtain ⟨τ,hτ,ht,hf⟩ := fixed_free hn hw hw'
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P,hP,h₃,hσ',g,hg⟩ := Short.align (i:=2) (j:=1) (p:=3) hσ hτ h.pow ht
  have ht' : (g*τ*g⁻¹)^3 = 1 := by rw [conj_pow,ht];group
  have hf' (x : α) : (g*τ*g⁻¹) x ≠ x := by
    rw [Perm.mul_apply,Perm.mul_apply]
    exact fun he => hf _ (g.injective (he.trans (g.apply_symm_apply x).symm))
  by_contra hnot
  have hmin (z : Perm α) (hz : z ∈ P) (hne : z ≠ 1) : 6 ≤ z.support.card := by
    by_contra! hsmall
    exact hnot (Short.of_support h₂ (by omega) (hP hz) hne (by omega))
  obtain ⟨v,hv,hm,hv'⟩ := h.six_fixed hn h₃ hσ' hg ht' hf' hmin
  obtain ⟨a,b,hab,ha,hb,he,hsub,hcom⟩ := split_six hn h hm hv' (h.stable hn h₃ hσ' hv)
  have hcomm : Commute (σ^3) b := by
    have hcomm := h.central_cube hn h₃ hσ' hv hmin
    rw [← hab] at hcomm
    apply mul_left_cancel (a:=a)
    rw [← mul_assoc,← (hcom.pow_left 3).eq,mul_assoc,hcomm.eq,mul_assoc]
  exact hnot (packet hn h₂ h hσ (hab.symm ▸ hP hv) ha hb he hsub hcom hcomm)

end TaylorGalois.Inertia.Twelve
