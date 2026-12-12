import TaylorGalois.InertiaHalfShort
import Mathlib.GroupTheory.Sylow

/-!
# Aligning permutations of prime power order

Inside a common Sylow subgroup, every orbit has prime power size. In
particular a cycle as long as a maximal possible orbit cannot be crossed
by any of the other elements.
-/

open Equiv Equiv.Perm MulAction Subgroup
open scoped Classical Pointwise

namespace TaylorGalois.Inertia.Short

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {σ τ : Perm α} {p : ℕ} [Fact p.Prime] {i j n : ℕ}

omit [Fintype α] [DecidableEq α] [Fact p.Prime] in
private theorem in_sylow (hσ : σ ∈ G) (ho : σ ^ p ^ i = 1) :
    ∃ Q : Sylow p G, (⟨σ,hσ⟩ : G) ∈ Q := by
  let g : G := ⟨σ,hσ⟩
  have hg : IsPGroup p (zpowers g) := IsPGroup.of_card_dvd_pow (n:=i) (by
    rw [Nat.card_zpowers,Subgroup.orderOf_mk,orderOf_dvd_iff_pow_eq_one]
    exact ho)
  obtain ⟨Q,hQ⟩ := hg.exists_le_sylow
  exact ⟨Q,hQ (Subgroup.mem_zpowers g)⟩

theorem align (hσ : σ ∈ G) (hτ : τ ∈ G) (ho : σ ^ p ^ i = 1) (ho' : τ ^ p ^ j = 1) :
    ∃ P : Subgroup (Perm α), P ≤ G ∧ IsPGroup p P ∧ σ ∈ P ∧
      ∃ g : Perm α, g*τ*g⁻¹ ∈ P := by
  obtain ⟨Q,hQ⟩ := in_sylow hσ ho
  obtain ⟨R,hR⟩ := in_sylow hτ ho'
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G R Q
  refine ⟨Q.toSubgroup.map G.subtype,?_,Q.isPGroup'.map G.subtype,⟨⟨σ,hσ⟩,hQ,rfl⟩,g.val,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨MulAut.conj g ⟨τ,hτ⟩,?_,rfl⟩
  rw [← hg, Sylow.coe_subgroup_smul]
  exact Subgroup.smul_mem_pointwise_smul _ _ _ hR

omit [DecidableEq α] in
theorem preserve_large_orbit (hp : IsPGroup p G) (hn : Nat.card α < p^(i+1))
    (hσ : σ ∈ G)
    {S : Finset α} (hcard : S.card = p^i)
    (hc : ∀ x ∈ S, ∀ y ∈ S, σ.SameCycle x y) (hτ : τ ∈ G) :
    ∀ x, τ x ∈ S ↔ x ∈ S := by
  have haux (x : α) (hx : x ∈ S) : (S:Set α) = orbit G x := by
    have hsub : (S:Set α) ⊆ orbit G x := by
      intro y hy
      obtain ⟨m,hm⟩ := hc x hx y hy
      exact mem_orbit_iff.mpr ⟨⟨σ^m,G.zpow_mem hσ m⟩,hm⟩
    have hle : (orbit G x).ncard ≤ Nat.card α := Set.ncard_le_card _
    obtain ⟨j,hj⟩ := hp.card_orbit x
    rw [Nat.card_coe_set_eq] at hj
    have hj' : j ≤ i := by
      by_contra! e
      exact (Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos e).not_gt
        (hj.symm.trans_lt (hle.trans_lt hn))
    exact Set.eq_of_subset_of_ncard_le hsub (by
      rw [hj,Set.ncard_coe_finset,hcard]
      exact Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hj')
  intro x
  constructor
  · intro hx
    change x ∈ (S:Set α)
    rw [haux _ hx]
    exact mem_orbit_iff.mpr ⟨⟨τ⁻¹,G.inv_mem hτ⟩, τ.symm_apply_apply _⟩
  · intro hx
    change τ x ∈ (S:Set α)
    rw [haux _ hx]
    exact mem_orbit_iff.mpr ⟨⟨τ,hτ⟩,rfl⟩

omit [Fact p.Prime] in
theorem split_type (hc : σ.cycleType = {i} + {j}) :
    ∃ a b : Perm α, σ = a*b ∧ a.Disjoint b ∧ a.IsCycle ∧ b.IsCycle ∧
      a.support.card = i ∧ b.support.card = j := by
  obtain ⟨a,b,rfl,hd,ha,hi⟩ := mem_cycleType_iff.mp
    (show i ∈ σ.cycleType from by rw [hc];simp)
  rw [hd.cycleType_mul, ha.cycleType, hi, add_right_inj] at hc
  have hb : b.IsCycle := card_cycleType_eq_one.mp (by rw [hc]; simp)
  rw [hb.cycleType,Multiset.singleton_inj] at hc
  exact ⟨a,b,rfl,hd,ha,hb,hi,hc⟩

theorem prime_support_size (ho : σ ^ p = 1) {x : α} (hx : x ∈ σ.support) :
    (σ.cycleOf x).support.card = p := by
  have hc := isCycle_cycleOf σ (mem_support.mp hx)
  have hd := (orderOf_cycleOf_dvd_orderOf σ x).trans (orderOf_dvd_iff_pow_eq_one.mpr ho)
  rw [hc.orderOf] at hd
  exact ((Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ hd).resolve_left
    (by have := hc.two_le_card_support; omega)

theorem preserve_support (hp : IsPGroup p G) (hn : Nat.card α < p^2)
    (hσ : σ ∈ G) (ho : σ ^ p = 1) (hτ : τ ∈ G) :
    ∀ x, τ x ∈ σ.support ↔ x ∈ σ.support := by
  have aux {u : Perm α} (hu : u ∈ G) (x : α) (hx : x ∈ σ.support) : u x ∈ σ.support := by
    have hk : (σ.cycleOf x).support.card = p^1 := by rw [pow_one,prime_support_size ho hx]
    have hcycle (y : α) (hy : y ∈ (σ.cycleOf x).support) : σ.SameCycle x y :=
      (mem_support_cycleOf_iff.mp hy).1
    apply support_cycleOf_le σ x
    exact (preserve_large_orbit hp hn hσ hk
      (fun y hy z hz => (hcycle y hy).symm.trans (hcycle z hz)) hu x).mpr
        (mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,hx⟩)
  intro x
  exact ⟨fun h => by simpa using aux (G.inv_mem hτ) (τ x) h, aux hτ x⟩

omit [Fact p.Prime] [Fintype α] [DecidableEq α] in
theorem subtype_normalizes {s : α → Prop} [DecidablePred s] (hσ : σ ∈ G)
    (h : ∀ x, s (σ x) ↔ s x) :
    σ.subtypePerm h ∈ normalizer (G.comap (ofSubtype : Perm (Subtype s) →* Perm α)) := by
  let t := σ.subtypePerm h
  have eq (u : Perm (Subtype s)) :
      ofSubtype (t*u*t⁻¹) = σ * ofSubtype u * σ⁻¹ := by
    apply mul_right_cancel (b:=σ)
    rw [mul_assoc _ σ⁻¹ σ,inv_mul_cancel,mul_one]
    ext x
    by_cases hx : s x
    · have hy : s (σ x) := (h x).mpr hx
      rw [Perm.mul_apply,Perm.mul_apply,ofSubtype_apply_of_mem _ hy,ofSubtype_apply_of_mem _ hx]
      have he : (⟨σ x,hy⟩ : Subtype s) = t ⟨x,hx⟩ := rfl
      rw [he,Perm.mul_apply,show t⁻¹ (t ⟨x,hx⟩) = ⟨x,hx⟩ from t.symm_apply_apply _,Perm.mul_apply]
      rfl
    · rw [Perm.mul_apply,Perm.mul_apply,ofSubtype_apply_of_not_mem _ ((h x).not.mpr hx),
        ofSubtype_apply_of_not_mem _ hx]
  rw [mem_normalizer_iff]
  intro u
  change ofSubtype u ∈ G ↔ ofSubtype (t*u*t⁻¹) ∈ G
  rw [eq]
  exact (mem_normalizer_iff.mp (le_normalizer hσ)) _

end TaylorGalois.Inertia.Short
