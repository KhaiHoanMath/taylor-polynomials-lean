import TaylorGalois.SekiOrbital
import TaylorGalois.InertiaPrimitive
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# A two-transitivity criterion from two-cycle permutations

Suppose a transitive group contains, for every proper factorization
`n = m*r`, a permutation with two cycles of lengths `j,n-j` such that
neither factor divides `j`. Assume at least one such permutation exists
also in case `n` is prime. Then the group is doubly transitive.

First the ordinary block argument gives primitivity. If an ordered pair
has a proper orbit among pairs of distinct points, consider its directed
orbital graph. Choose one partition into two cycles, and let `d` be the
sum of its cross-valencies. Take the gcd `m` of `n` and all cut sizes
with this same sum. Double counting gives `n ∣ m*d` and `0 < d < n`,
so `m` is a proper, nontrivial divisor of `n`. For any cut with a
different sum, orthogonality gives `n ∣ m*j`, where `j` is its size.
Thus each cycle length is divisible by `m` or by `n/m`, a contradiction.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical Pointwise

namespace TaylorGalois.Orbital

variable {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop} {s : Finset α}
  {a b n : ℕ}

private theorem gcd_dvd_helper {J : Finset ℕ} {d : ℕ}
    (h : ∀ j ∈ J, n ∣ j * d) : n ∣ J.gcd id * d := by
  have he : n ∣ J.gcd (fun j ↦ id j * d) := dvd_gcd h
  rw [Finset.gcd_mul_right, normalize_eq] at he
  exact he

/-- A nontrivial cut with an intermediate sum of cross-valencies
forces a common factorization obstruction for *all* cuts of this relation. -/
theorem Cut.obstruction (h : Cut R s a b) (hn : Nat.card α = n)
    (hs : 0 < s.card) (hs' : s.card < n) (hd : 0 < a+b) (hd' : a+b < n) :
    ∃ m r : ℕ, 2 ≤ m ∧ m ≤ r ∧ m*r = n ∧
      ∀ (t : Finset α) (c e : ℕ), Cut R t c e → m ∣ t.card ∨ r ∣ t.card := by
  let J := insert n ((range n).filter (fun j ↦
    ∃ (u : Finset α) (v w : ℕ), Cut R u v w ∧ u.card = j ∧ v+w = a+b))
  let m := J.gcd id
  have hm : m ∣ n := gcd_dvd (mem_insert_self _ _)
  have hm' : m ∣ s.card :=
    gcd_dvd (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hs',s,a,b,h,rfl,rfl⟩))
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm' hs
  have hmlt : m < n := lt_of_le_of_lt (Nat.le_of_dvd hs hm') hs'
  have hm2 : 2 ≤ m := by
    have hh : n ∣ m * (a+b) := by
      apply gcd_dvd_helper
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact dvd_mul_right _ _
      · obtain ⟨u,v,w,hu,rfl,he⟩ := (mem_filter.mp hj).2
        rw [← he, ← hu.degree hn]
        exact dvd_mul_right _ _
    by_contra! hmz
    rw [show m = 1 by omega, one_mul] at hh
    have := Nat.le_of_dvd hd hh
    omega
  obtain ⟨r,hr⟩ := hm
  have hr2 : 2 ≤ r := by
    by_contra! hz
    have hh := Nat.mul_le_mul_left m (show r ≤ 1 by omega)
    rw [mul_one, ← hr] at hh
    omega
  have allcuts (t : Finset α) (c e : ℕ) (ht : Cut R t c e) :
      m ∣ t.card ∨ r ∣ t.card := by
    by_cases hce : c+e = a+b
    · left
      apply gcd_dvd (f := id) (b := t.card)
      have ht' : t.card ≤ n := by rw [← hn,Nat.card_eq_fintype_card]; exact card_le_univ _
      rcases ht'.eq_or_lt with he|hlt
      · exact he.symm ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hlt,t,c,e,ht,rfl,hce⟩)
    right
    apply Nat.dvd_of_mul_dvd_mul_left hmpos
    rw [← hr]
    apply gcd_dvd_helper
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact dvd_mul_right _ _
    · obtain ⟨u,v,w,hu,rfl,he⟩ := (mem_filter.mp hj).2
      exact hu.orthogonal ht hn (by rw [he]; exact Ne.symm hce)
  rcases le_total m r with hle|hle
  · exact ⟨m,r,hm2,hle,hr.symm,allcuts⟩
  · exact ⟨r,m,hr2,hle,(Nat.mul_comm _ _).trans hr.symm,
      fun t c e ht ↦ (allcuts t c e ht).symm⟩

end TaylorGalois.Orbital

namespace TaylorGalois.Inertia
open Orbital

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {n : ℕ}

private theorem cut_of_types [IsPretransitive G α] {R : α → α → Prop} (h : Invariant G R)
    (hn : Nat.card α = n) {j : ℕ} (hj : 2 ≤ j) (hjn : j+2 ≤ n)
    (hw : ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) :
    ∃ (s : Finset α) (a b : ℕ), s.card = j ∧ Cut R s a b := by
  obtain ⟨σ,hσ,hc⟩ := hw
  rw [part, part, if_pos (by omega), if_pos (by omega)] at hc
  obtain ⟨S,hS,h₁,h₂⟩ := partition_of_cycleType hc (by omega)
  let s := S.toFinset
  have hcoe : (s : Set α) = S := Set.coe_toFinset _
  have hs : s.card = j := by rw [← Set.ncard_coe_finset, hcoe, hS]
  have hcs := card_add_card_compl s
  rw [← Nat.card_eq_fintype_card, hn] at hcs
  obtain ⟨a,b,hab⟩ := exists_cut (s := s) h hσ
    (by rw [hcoe]; exact h₁) (by rw [coe_compl, hcoe]; exact h₂)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  exact ⟨s,a,b,hs,hab⟩

/-- The factor-avoidance hypothesis for two-cycle elements forces
two-transitivity, independent of any classification of finite groups. -/
theorem double_of_types [IsPretransitive G α] (hn : Nat.card α = n) (_hn0 : 4 ≤ n)
    (hw0 : ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ∃ σ ∈ G, σ.cycleType = part j + part (n-j))
    (hw : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m*r = n →
      ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧
        ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) :
    IsMultiplyPretransitive G α 2 := by
  have hp := primitive_of_types hn hw
  apply is_two_pretransitive_iff.mpr
  intro x y z w hxy hzw
  by_contra hm
  have h := invariant_orbitRel G x y
  obtain ⟨j,hj,hjn,ht⟩ := hw0
  obtain ⟨s,a,b,hs,hcut⟩ := cut_of_types h hn hj hjn ht
  have hcs := card_add_card_compl s
  rw [← Nat.card_eq_fintype_card, hn] at hcs
  obtain ⟨hd,hd'⟩ := hcut.bounds (card_pos.mp (by omega)) (card_pos.mp (by omega))
    hxy hzw hm hn
  obtain ⟨m,r,hm2,hmr,he,hall⟩ := hcut.obstruction hn (by omega) (by omega) hd hd'
  obtain ⟨k,hk,hkn,h₁,h₂,hh⟩ := hw m r hm2 hmr he
  obtain ⟨t,c,e,ht,hcut'⟩ := cut_of_types h hn hk hkn hh
  obtain hdiv|hdiv := hall t c e hcut'
  · exact h₁ (ht ▸ hdiv)
  · exact h₂ (ht ▸ hdiv)

end TaylorGalois.Inertia

