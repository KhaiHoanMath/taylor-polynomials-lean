import TaylorGalois.InertiaSylow

/-!
# Degree twenty-four via the Sylow seven-subgroups

The tenth and fourteenth powers of the element of type (14,10) have
complementary supports of sizes fourteen and ten. Align the first
power with an element moving twenty-one points of order seven in a
common Sylow subgroup. The latter must preserve the ten-point set
and induce a seven-cycle there. The permutations supported on the
ten-point set have a normalizer containing the alternating group by
the prime-cycle criterion, and hence contain it themselves.
-/

open Equiv Equiv.Perm MulAction Finset Subgroup
open scoped Classical

namespace TaylorGalois.Inertia.Short

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {σ τ : Perm α}

private theorem ten_normalizer (hn : Nat.card α = 10)
    (hσ : σ ∈ G) (hs : σ^5 = 1) (hf : ∀ x, σ x ≠ x)
    (hτ : τ ∈ G) (ht : τ^7 = 1) (hne : τ ≠ 1) : alternatingGroup α ≤ G := by
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ho : orderOf τ = 7 :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr ht)).resolve_left
      (mt orderOf_eq_one_iff.mp hne)
  have hc : τ.IsCycle := isCycle_of_prime_order' (by rw [ho]; exact hp)
    (by rw [ho, ← Nat.card_eq_fintype_card, hn]; decide)
  have he : τ.support.card = 7 := hc.orderOf.symm.trans ho
  have hit (x : α) : ∃ y ∈ τ.support, σ.SameCycle x y := by
    let S := (σ.cycleOf x).support
    have hk : S.card = 5 := prime_support_size hs (mem_support.mpr (hf x))
    have hnd : ¬ Disjoint τ.support S := by
      intro h
      have := (τ.support ∪ S).card_le_univ
      rw [card_union_of_disjoint h,he,hk, ← Nat.card_eq_fintype_card, hn] at this
      omega
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hnd
    exact ⟨y,hy,(mem_support_cycleOf_iff.mp hy').1⟩
  have : IsPretransitive G α := by
    constructor
    intro x y
    obtain ⟨a,ha,i,hi⟩ := hit x
    obtain ⟨b,hb,j,hj⟩ := hit y
    obtain ⟨k,hk⟩ := hc.sameCycle (mem_support.mp ha) (mem_support.mp hb)
    refine ⟨⟨(σ^j)⁻¹ * τ^k * σ^i,
      G.mul_mem (G.mul_mem (G.inv_mem (G.zpow_mem hσ j)) (G.zpow_mem hτ k)) (G.zpow_mem hσ i)⟩,?_⟩
    change ((σ^j)⁻¹ * τ^k * σ^i) x = y
    rw [Perm.mul_apply,Perm.mul_apply,hi,hk,← hj]
    exact (σ^j).symm_apply_apply _
  apply alternating_of_large_prime_dvd hp (by omega) (by omega)
  have hd := orderOf_dvd_natCard (⟨τ,hτ⟩ : G)
  rwa [Subgroup.orderOf_mk,ho] at hd

private theorem three_cycle (hn : 3 ≤ Nat.card α) : ∃ σ : Perm α, σ.IsThreeCycle := by
  let e := Fintype.equivFin α
  rw [Nat.card_eq_fintype_card] at hn
  let x : Fin (Fintype.card α) := ⟨0,by omega⟩
  let y : Fin (Fintype.card α) := ⟨1,by omega⟩
  let z : Fin (Fintype.card α) := ⟨2,by omega⟩
  have h (a b : Fin (Fintype.card α)) (hne : a.val ≠ b.val) : e.symm a ≠ e.symm b :=
    e.symm.injective.ne (mt (congrArg Fin.val) hne)
  exact ⟨_,isThreeCycle_swap_mul_swap_same (h x y (by simp [x,y]))
    (h x z (by simp [x,z])) (h y z (by simp [y,z]))⟩

private theorem ten_subset (hp : IsPreprimitive G α)
    (hσ : σ ∈ G) (hs : σ ^ 5 = 1) (hm : σ.support.card = 10)
    (hτ : τ ∈ G) (ht : τ^7 = 1) (hne : ∃ x ∈ σ.support, τ x ≠ x)
    (hw : ∀ x, τ x ∈ σ.support ↔ x ∈ σ.support) : alternatingGroup α ≤ G := by
  let s := fun x => x ∈ σ.support
  let Ω := Subtype s
  have he : Nat.card Ω = 10 := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_coe σ.support).trans hm
  have hk (x : α) : s (σ x) ↔ s x := by simp [s]
  let u : Perm Ω := σ.subtypePerm hk
  let v : Perm Ω := τ.subtypePerm hw
  let H := G.comap (ofSubtype : Perm Ω →* Perm α)
  have hu : u ∈ H := by
    change ofSubtype u ∈ G
    rw [show ofSubtype u = σ from ofSubtype_subtypePerm hk fun _ h => mem_support.mpr h]
    exact hσ
  have hv : v ∈ normalizer H := subtype_normalizes hτ hw
  have hu₅ : u^5 = 1 := by
    unfold u
    rw [subtypePerm_pow]
    ext x
    change (σ^5) x.val = x.val
    rw [hs];rfl
  have hv₇ : v^7 = 1 := by
    unfold v
    rw [subtypePerm_pow]
    ext x
    change (τ^7) x.val = x.val
    rw [ht];rfl
  obtain ⟨x,hx,hx'⟩ := hne
  have hux (a : Ω) : u a ≠ a := fun h => mem_support.mp a.property (congrArg Subtype.val h)
  have hv₀ : v ≠ 1 := fun h => hx' (congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩ : Ω)))
  have ha := ten_normalizer he (le_normalizer hu) hu₅ hux hv hv₇ hv₀
  have hh : alternatingGroup Ω ≤ H := alternating_of_normalized (by omega)
    (fun _ ht z hz => (mem_normalizer_iff.mp (ha ht) z).mp hz)
    hu (fun h => hux ⟨x,hx⟩ (DFunLike.congr_fun h _))
  obtain ⟨w,hw'⟩ := three_cycle (show 3 ≤ Nat.card Ω by omega)
  have hz : (ofSubtype w).IsThreeCycle := card_support_eq_three_iff.mp (by
    rw [support_ofSubtype,card_map];convert! hw'.card_support using 3)
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp hz (hh hw'.mem_alternatingGroup)

private theorem complementary (hn : Nat.card α = 24)
    (hσ : σ ∈ G) (hc : σ.cycleType = {14} + {10}) :
    ∃ μ ∈ G, ∃ β ∈ G, μ^5 = 1 ∧ μ.support.card = 10 ∧ β^7 = 1 ∧
      β.support.card = 14 ∧ ∀ x, x ∈ μ.support ↔ x ∉ β.support := by
  obtain ⟨a,b,rfl,hd,ha,hb,he,hf⟩ := split_type hc
  have ho : orderOf a = 14 := ha.orderOf.trans he
  have ho' : orderOf b = 10 := hb.orderOf.trans hf
  have hu : b^14 ∈ G := by
    have h := G.pow_mem hσ 14
    rwa [hd.commute.mul_pow, ← ho, pow_orderOf_eq_one, one_mul, ho] at h
  have hv : a^10 ∈ G := by
    have h := G.pow_mem hσ 10
    rwa [hd.commute.mul_pow, ← ho', pow_orderOf_eq_one, mul_one, ho'] at h
  have hu' := hb.support_pow_eq_iff.mpr (show ¬ orderOf b ∣ 14 by rw [ho'];decide)
  have hv' := ha.support_pow_eq_iff.mpr (show ¬ orderOf a ∣ 10 by rw [ho];decide)
  refine ⟨b^14,hu,a^10,hv,?_,by rw [hu',hf],?_,by rw [hv',he],?_⟩
  · rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ho']
    decide
  · rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ho]
    decide
  have hall : (a*b).support = univ := eq_univ_of_card _ (by
    rw [hd.card_support_mul,he,hf,← Nat.card_eq_fintype_card,hn])
  intro x
  rw [hu',hv']
  refine ⟨fun h h' => Finset.disjoint_left.mp (disjoint_iff_disjoint_support.mp hd) h' h,fun h => ?_⟩
  have hm : x ∈ (a*b).support := hall.symm ▸ mem_univ _
  rw [hd.support_mul] at hm
  exact (mem_union.mp hm).resolve_left h

private theorem twentyone (hσ : σ ∈ G) (hc : σ.cycleType = {21} + {3}) :
    ∃ τ ∈ G, τ^7 = 1 ∧ τ.support.card = 21 := by
  obtain ⟨a,b,rfl,hd,ha,hb,he,hf⟩ := split_type hc
  have ho : orderOf a = 21 := ha.orderOf.trans he
  have ho' : orderOf b = 3 := hb.orderOf.trans hf
  have hu : a^3 ∈ G := by
    have h := G.pow_mem hσ 3
    rwa [hd.commute.mul_pow, ← ho', pow_orderOf_eq_one, mul_one, ho'] at h
  refine ⟨a^3,hu,?_,?_⟩
  · rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ho]
  rw [ha.support_pow_eq_iff.mpr (by rw [ho];decide),he]

theorem twentyfour [IsPretransitive G α] (hn : Nat.card α = 24)
    (h₂₃ : ∃ σ ∈ G, σ.cycleType = {23})
    (h₁₄ : ∃ σ ∈ G, σ.cycleType = {14} + {10})
    (h₂₁ : ∃ σ ∈ G, σ.cycleType = {21} + {3}) : alternatingGroup α ≤ G := by
  obtain ⟨σ,hσ,hc⟩ := h₂₃
  have h₂ := double_type (n:=23) hn hσ hc
  obtain ⟨u,hu,hu'⟩ := h₁₄
  obtain ⟨v,hv,hv'⟩ := h₂₁
  obtain ⟨μ,hμ,β,hβ,hm,he,hb,hf,hcomp⟩ := complementary hn hu hu'
  obtain ⟨τ,hτ,ht,hk⟩ := twentyone hv hv'
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P,hP,h₇,hβ',g,hg⟩ := align (i:=1) (j:=1) (p:=7) hβ hτ hb ht
  have hw := preserve_support h₇ (by omega) hβ' hb hg
  apply ten_subset (isPreprimitive_of_is_two_pretransitive h₂) hμ hm he (hP hg)
  · rw [conj_pow,ht]
    group
  · by_contra! he'
    have hsub : (g*τ*g⁻¹).support ⊆ β.support := by
      intro x hx
      by_contra hx'
      exact (mem_support.mp hx) (he' x ((hcomp x).mpr hx'))
    have := card_le_card hsub
    rw [card_support_conj,hk,hf] at this
    omega
  exact fun x => by rw [hcomp,hcomp,hw]

end TaylorGalois.Inertia.Short
