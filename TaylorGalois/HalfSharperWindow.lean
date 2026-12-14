import TaylorGalois.HalfSharperAvoidance
import TaylorGalois.HalfSharperHigh
import TaylorGalois.HalfCompositeWindow

/-!
# One-sided endpoint trimming at the reduced polynomial-weight cutoff

The sign of the numerator decides which endpoint needs a strip of length
about `|a|`. The opposite endpoint loses at most four primes. Trimming
both long strips is unnecessary when the coefficient-unit margin is zero.
-/

namespace TaylorGalois.Primes.HalfSharper
open Nat Finset PrimeSupply Reciprocal Shift
open scoped Classical

private theorem endpoint_cost {n x L : ℕ} (hx : 0 < x) (hL : L ≤ n)
    (hD : x+L ≤ 200*L) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ n < p ∧ x ≤ p ∧ p < x+L) :
    (∏ p ∈ S,p) ≤ 2^(10*L) := by
  apply le_trans (b := (200*3)^L) ?_
    ((Nat.pow_le_pow_left (by decide : 200*3 ≤ 2^10) L).trans_eq (by rw [← pow_mul]))
  have hcast (i : ℕ) : (x:ℤ)+((1:ℕ):ℤ)*(i:ℤ) = ((x+i:ℕ):ℤ) := by simp
  rw [← one_mul 200]
  apply large_factors_upper (a:=(x:ℤ)) (by decide)
  · intro i hi
    rw [hcast,Int.natAbs_natCast]
    omega
  intro p hp
  obtain ⟨hpr,hnp,hlo,hhi⟩ := hS p hp
  refine ⟨hpr,by omega,p-x,by omega,?_⟩
  rw [hcast,Nat.add_sub_of_le hlo]


theorem retained_outside {a : ℤ} {n m : ℕ} {A : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : 100*a.natAbs ≤ n)
    (hm : 2 ≤ m) (hsm : m ≤ n.sqrt)
    (hA : A.card ≤ n.sqrt+n.sqrt/10+2) :
    ∃ p ∈ window n,Away a m p ∧ (n:ℤ)+a < p ∧
      (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ A := by
  let P := (window n).filter (fun p => Away a m p)
  let L := n/100+8
  let x := if 0 ≤ a then n else 2*n+1-L
  let D := if 0 ≤ a then Ioc (2*n-4) (2*n) else ∅
  let T := P.filter (fun p => x ≤ p ∧ p < x+L)
  have hp (p) (h : p ∈ P) : p ∈ window n ∧ p.Prime ∧ n+1 < p ∧ p ≤ 2*n ∧ Away a m p := by
    obtain ⟨hw,ha⟩ := mem_filter.mp h
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hw
    exact ⟨hw,hpr,(mem_Ioc.mp hmem).1,(mem_Ioc.mp hmem).2,ha⟩
  have hDc : D.card ≤ 4 := by
    unfold D
    split
    · rw [Nat.card_Ioc]; omega
    · simp
  have hx : 0 < x := by unfold x L; split <;> omega
  have hL : L ≤ n := by unfold L; omega
  have hD : x+L ≤ 200*L := by unfold x L; split <;> omega
  have ht : (∏ p ∈ T,p) ≤ 2^(10*L) := endpoint_cost hx hL hD (by
    intro p h
    obtain ⟨hP,hx⟩ := mem_filter.mp h
    have hh := hp p hP
    exact ⟨hh.2.1,by omega,hx⟩)
  by_contra! hnone
  have hcover : P \ T ⊆ D ∪ A := by
    intro p h
    obtain ⟨hP,hT⟩ := mem_sdiff.mp h
    have hh := hp p hP
    by_cases he : p ∈ A
    · exact mem_union_right _ he
    apply mem_union_left
    have hno := hnone p hh.1 hh.2.2.2.2
    have hbad : ¬((n:ℤ)+a < p ∧ (p:ℤ)+4 ≤ 2*n+a) :=
      fun h => he (hno h.1 h.2)
    have ht' : ¬(x ≤ p ∧ p < x+L) := fun h => hT (mem_filter.mpr ⟨hP,h⟩)
    have habs : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
    have habs' : -a ≤ (a.natAbs:ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
    unfold D x L at *
    split_ifs at * <;> (try simp only [mem_Ioc]) <;> omega
  have hc : (P \ T).card ≤ n.sqrt+n.sqrt/10+6 :=
    (card_le_card hcover).trans ((card_union_le D A).trans (by omega))
  have hr : (∏ p ∈ P \ T,p) ≤ 2^(3*n/100) := block_set_bound hn
    (fun p h => (hp p (mem_sdiff.mp h).1).2.2.2.1) hc
  have hprod : (∏ p ∈ P,p) ≤ 2^(10*L+3*n/100) := by
    rw [← prod_inter_mul_prod_sdiff P T,inter_eq_right.mpr (filter_subset _ _),pow_add]
    exact Nat.mul_le_mul ht hr
  apply (product_away hn a hm hsm).not_ge
  exact hprod.trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega))

/-- A high-window prime after all complementary-divisor exceptions. -/
theorem high_outside {a : ℤ} {n : ℕ} {A : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : 100*a.natAbs ≤ n)
    (hA : A.card ≤ 2*n.sqrt+n.sqrt/10+16) :
    ∃ p,p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧
      3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ A := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  let L := n/100+8
  let x := if 0 ≤ a then 3*n/2 else 2*n+1-L
  let D := if 0 ≤ a then Ioc (2*n-4) (2*n) else Ioc (3*n/2) (3*n/2+4)
  let T := P.filter (fun p => x ≤ p ∧ p < x+L)
  have hp (p) (h : p ∈ P) : p.Prime ∧ n+1 < p ∧ p ≤ 2*n ∧ 3*n < 2*p := by
    obtain ⟨hwin,hhi⟩ := mem_filter.mp h
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hwin
    exact ⟨hpr,(mem_Ioc.mp hmem).1,(mem_Ioc.mp hmem).2,hhi⟩
  have hDc : D.card ≤ 4 := by
    unfold D
    split <;> rw [Nat.card_Ioc] <;> omega
  have hx : 0 < x := by unfold x L; split <;> omega
  have hL : L ≤ n := by unfold L; omega
  have hD : x+L ≤ 200*L := by unfold x L; split <;> omega
  have ht : (∏ p ∈ T,p) ≤ 2^(10*L) := endpoint_cost hx hL hD (by
    intro p h
    obtain ⟨hP,hx⟩ := mem_filter.mp h
    have hh := hp p hP
    exact ⟨hh.1,by omega,hx⟩)
  by_contra! hnone
  have hcover : P \ T ⊆ D ∪ A := by
    intro p h
    obtain ⟨hP,hT⟩ := mem_sdiff.mp h
    have hh := hp p hP
    by_cases he : p ∈ A
    · exact mem_union_right _ he
    apply mem_union_left
    have hno := hnone p hh.1 hh.2.2.2 hh.2.2.1
    have hbad : ¬(3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a) :=
      fun h => he (hno h.1 h.2)
    have ht' : ¬(x ≤ p ∧ p < x+L) := fun h => hT (mem_filter.mpr ⟨hP,h⟩)
    have habs : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
    have habs' : -a ≤ (a.natAbs:ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
    unfold D x L at *
    split_ifs at * <;> simp only [mem_Ioc] <;> omega
  have hc : (P \ T).card ≤ 2*n.sqrt+n.sqrt/10+20 :=
    (card_le_card hcover).trans ((card_union_le D A).trans (by omega))
  have hr : (∏ p ∈ P \ T,p) ≤ 2^(48*n/1000) := short_set_bound hn
    (fun p h => (hp p (mem_sdiff.mp h).1).2.2.1) hc
  have hprod : High.upper n ≤ 2^(10*L+48*n/1000) := by
    change (∏ p ∈ P,p) ≤ _
    rw [← prod_inter_mul_prod_sdiff P T,inter_eq_right.mpr (filter_subset _ _),pow_add]
    exact Nat.mul_le_mul ht hr
  apply (high_product hn).not_ge
  exact hprod.trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega))

end TaylorGalois.Primes.HalfSharper
