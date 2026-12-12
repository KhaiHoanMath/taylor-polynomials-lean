import TaylorGalois.InertiaSylow

/-!
# The cube of a permutation of type (9,3)

In a three-subgroup on twelve letters the support of the nine-cycle
is an orbit. If no nonidentity element moves at most five letters,
a central element agrees everywhere with a power of the original
permutation. The central subgroup therefore contains its cube.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical

namespace TaylorGalois.Inertia.Twelve

variable {α : Type*} [Fintype α] [DecidableEq α]
  {G P : Subgroup (Perm α)} {σ τ : Perm α} {U : Finset α}

structure Nine (σ : Perm α) (U : Finset α) : Prop where
  card : U.card = 9
  pow : σ ^ 9 = 1
  period : ∀ x ∈ U, ∀ k : ℕ, (σ ^ k) x = x ↔ 9 ∣ k
  trans : ∀ x ∈ U, ∀ y ∈ U, σ.SameCycle x y
  supp : (σ ^ 3).support = U

namespace Nine

theorem of_type (hc : σ.cycleType = {9} + {3}) : ∃ U, Nine σ U := by
  obtain ⟨a,b,rfl,hd,ha,hb,he,hf⟩ := Short.split_type hc
  have ho : orderOf a = 9 := ha.orderOf.trans he
  have ho' : orderOf b = 3 := hb.orderOf.trans hf
  have hl (x : α) (hx : x ∈ a.support) (k : ℕ) : ((a*b)^k) x = (a^k) x := by
    have hx' := (hd x).resolve_left (mem_support.mp hx)
    rw [hd.commute.mul_pow,Perm.mul_apply,pow_apply_eq_self_of_apply_eq_self hx']
  refine ⟨a.support,he,?_,?_,?_,?_⟩
  · rw [hd.commute.mul_pow, ← ho, pow_orderOf_eq_one, one_mul, ho,
      ← orderOf_dvd_iff_pow_eq_one,ho']
    decide
  · intro x hx k
    rw [hl x hx k, ← ho]
    constructor
    · intro h
      by_contra h'
      exact mem_support.mp (show x ∈ (a^k).support by rw [ha.support_pow_eq_iff.mpr h']; exact hx) h
    · intro h
      rw [orderOf_dvd_iff_pow_eq_one.mp h]
      rfl
  · intro x hx y hy
    obtain ⟨k,_,_,hk⟩ := SameCycle.exists_pow_eq a
      (ha.sameCycle (mem_support.mp hx) (mem_support.mp hy))
    exact ⟨(k:ℤ),by rw [zpow_natCast,hl x hx k,hk]⟩
  rw [hd.commute.mul_pow,← ho',pow_orderOf_eq_one,mul_one,ho',
    ha.support_pow_eq_iff.mpr (by rw [ho];decide)]

variable (h : Nine σ U)
include h

theorem nonempty : U.Nonempty := card_pos.mp (by rw [h.card]; decide)

theorem order : orderOf σ = 9 := by
  obtain ⟨x,hx⟩ := h.nonempty
  exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr h.pow)
    ((h.period _ hx _).mp (by rw [pow_orderOf_eq_one]; rfl))

theorem reduced (k : ℕ) : σ ^ (k % 9) = σ ^ k := by
  rw [← h.order]
  exact pow_mod_orderOf σ k

theorem pos_offset {x y : α} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ k : ℕ, k < 9 ∧ (σ ^ k) x = y := by
  obtain ⟨k,_,_,hk⟩ := SameCycle.exists_pow_eq σ (h.trans x hx y hy)
  exact ⟨k%9, by omega, by rw [h.reduced,hk]⟩

theorem power_congr {x : α} (hx : x ∈ U) {i j : ℕ}
    (he : (σ ^ i) x = (σ ^ j) x) : i % 9 = j % 9 := by
  have hfix : (σ ^ (8*j+i)) x = x := by
    rw [pow_add,Perm.mul_apply,he,← Perm.mul_apply,← pow_add,
      show 8*j+j = 9*j by omega,pow_mul,h.pow,one_pow]
    rfl
  have := (h.period x hx _).mp hfix
  omega

theorem mem_iff (x : α) (k : ℕ) : (σ^k) x ∈ U ↔ x ∈ U := by
  rw [← h.supp,mem_support,mem_support,← Perm.mul_apply,
    (Commute.pow_pow_self σ 3 k).eq,Perm.mul_apply, ne_eq, (σ^k).injective.eq_iff]

theorem stable (hn : Nat.card α = 12) (hp : IsPGroup 3 P) (hσ : σ ∈ P) (hτ : τ ∈ P) :
    ∀ x, τ x ∈ U ↔ x ∈ U := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Short.preserve_large_orbit (p:=3) (i:=2) hp (by omega) hσ h.card h.trans hτ

theorem central_cube (hn : Nat.card α = 12) (hp : IsPGroup 3 P)
    (hσ : σ ∈ P) (hτ : τ ∈ P)
    (hmin : ∀ z ∈ P, z ≠ 1 → 6 ≤ z.support.card) : Commute (σ^3) τ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Nontrivial P := by
    refine ⟨⟨(⟨σ,hσ⟩ : P),1,fun he => ?_⟩⟩
    have hs : σ = 1 := congrArg Subtype.val he
    have ho := h.order
    simp [hs] at ho
  have := hp.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center P)
  let w : Perm α := z.val.val
  have hw : w ∈ P := z.val.property
  have hc (v : Perm α) (hv : v ∈ P) : Commute w v :=
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp z.property) (⟨v,hv⟩ : P)).symm
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨k,hk,hx'⟩ := h.pos_offset hx ((h.stable hn hp hσ hw x).mpr hx)
  have he : σ^k = w := by
    have he' (y : α) (hy : y ∈ U) : (σ^k) y = w y := by
      obtain ⟨j,_,rfl⟩ := h.pos_offset hx hy
      rw [← Perm.mul_apply,(Commute.pow_pow_self σ k j).eq, Perm.mul_apply,hx',
        ← Perm.mul_apply,← ((hc σ hσ).pow_right j).eq, Perm.mul_apply]
    have hsub : (w⁻¹*σ^k).support ⊆ Uᶜ := by
      intro y hy
      apply mem_compl.mpr
      intro hmem
      apply mem_support.mp hy
      rw [Perm.mul_apply,he' y hmem]
      exact w.symm_apply_apply _
    have hle := card_le_card hsub
    rw [card_compl, ← Nat.card_eq_fintype_card,hn,h.card] at hle
    symm
    apply inv_mul_eq_one.mp
    by_contra hne
    have := hmin _ (P.mul_mem (P.inv_mem hw) (P.pow_mem hσ _)) hne
    omega
  have hk' : k ≠ 0 := by
    intro hk'
    rw [hk',pow_zero] at he
    exact hz (Subtype.ext (Subtype.ext he.symm))
  have ht := hc τ hτ
  rw [← he] at ht
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (k*m)%9=3 := by
    interval_cases k
    all_goals first | contradiction | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨6,rfl⟩
  rw [← hm,h.reduced,pow_mul]
  exact ht.pow_left m

end Nine
end TaylorGalois.Inertia.Twelve
