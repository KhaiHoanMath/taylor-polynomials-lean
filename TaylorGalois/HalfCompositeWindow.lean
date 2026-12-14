import TaylorGalois.HalfCompositeArithmetic

/-! # Upper half-integral witnesses after an exponential product exclusion -/

set_option maxHeartbeats 800000

namespace TaylorGalois.Primes.HalfComposite
open Nat Finset PrimeSupply Reciprocal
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

/-- The reduced high-prime window retains a witness after a product
exclusion of `2^(2*floor(n/1500))`, in addition to the existing small set. -/
theorem exists_prime_outside_cost {a : ℤ} {n : ℕ} {E B : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6)
    (hBpos : ∀ p ∈ B, 1 ≤ p) (hB : (∏ p ∈ B,p) ≤ 2^(2*(n/1500))) :
    ∃ p, p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧
      3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ E ∪ B := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  let L := n/100+8
  let x := if 0 ≤ a then 3*n/2 else 2*n+1-L
  let A := if 0 ≤ a then Ioc (2*n-4) (2*n) else Ioc (3*n/2) (3*n/2+4)
  let T := P.filter (fun p => x ≤ p ∧ p < x+L)
  have hp (p) (h : p ∈ P) : p.Prime ∧ n+1 < p ∧ p ≤ 2*n ∧ 3*n < 2*p := by
    obtain ⟨hwin,hhi⟩ := mem_filter.mp h
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hwin
    exact ⟨hpr,(mem_Ioc.mp hmem).1,(mem_Ioc.mp hmem).2,hhi⟩
  have hAc : A.card ≤ 4 := by
    unfold A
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
  have hcover : P \ T ⊆ A ∪ (E ∪ B) := by
    intro p h
    obtain ⟨hP,hT⟩ := mem_sdiff.mp h
    have hh := hp p hP
    by_cases he : p ∈ E ∪ B
    · exact mem_union_right _ he
    apply mem_union_left
    have hno := hnone p hh.1 hh.2.2.2 hh.2.2.1
    have hbad : ¬(3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a) :=
      fun h => he (hno h.1 h.2)
    have ht' : ¬(x ≤ p ∧ p < x+L) := fun h => hT (mem_filter.mpr ⟨hP,h⟩)
    have habs : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
    have habs' : -a ≤ (a.natAbs:ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
    unfold A x L at *
    split_ifs at * <;> simp only [mem_Ioc] <;> omega
  let U := (P \ T).filter (fun p => p ∈ A ∪ E)
  have hUsub : U ⊆ A ∪ E := by intro p hp; exact (mem_filter.mp hp).2
  have hUc : U.card ≤ n.sqrt/10+10 :=
    (card_le_card hUsub).trans ((card_union_le A E).trans (by omega))
  have hu : (∏ p ∈ U,p) ≤ 2^(n/250) := HalfInfinite.small_set_bound hn
    (fun p h => (hp p (mem_sdiff.mp (mem_filter.mp h).1).1).2.2.1) hUc
  have hVsub : (P \ T) \ U ⊆ B := by
    intro p h
    obtain ⟨hpR,hpU⟩ := mem_sdiff.mp h
    have hh := hcover hpR
    have hnot : p ∉ A ∪ E := fun h => hpU (mem_filter.mpr ⟨hpR,h⟩)
    rcases mem_union.mp hh with ha | hrest
    · exact (hnot (mem_union_left _ ha)).elim
    rcases mem_union.mp hrest with he | hb
    · exact (hnot (mem_union_right _ he)).elim
    · exact hb
  have hv : (∏ p ∈ (P \ T) \ U,p) ≤ 2^(2*(n/1500)) :=
    (prod_le_prod_of_subset_of_one_le' hVsub (fun p hp _ => hBpos p hp)).trans hB
  have hrest : (∏ p ∈ P \ T,p) ≤ 2^(n/250+2*(n/1500)) := by
    rw [← prod_inter_mul_prod_sdiff (P \ T) U,
      inter_eq_right.mpr (filter_subset _ _),pow_add]
    exact Nat.mul_le_mul hu hv
  have hprod : High.upper n ≤ 2^(10*L+n/250+2*(n/1500)) := by
    change (∏ p ∈ P,p) ≤ _
    rw [← prod_inter_mul_prod_sdiff P T,inter_eq_right.mpr (filter_subset _ _)]
    exact (Nat.mul_le_mul ht hrest).trans_eq (by rw [← pow_add]; congr 1; omega)
  apply (HalfInfinite.high_product hn).not_ge
  exact hprod.trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega))

theorem witness_of_prime {a : ℤ} {n p : ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hpr : p.Prime) (hlo : 3*n < 2*p) (hhi : p ≤ 2*n)
    (hshort : 3*(n:ℤ)+2*a+7 ≤ 2*p) (hupper : (p:ℤ)+4 ≤ 2*n+a) :
    ∃ j, Witness a 2 n p j ∧ 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧
      n < 2*j ∧ a+2*(j:ℤ) = p := by
  have haodd := nonintegral ha (by decide)
  have hpodd := hpr.eq_two_or_odd
  have habs' : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
  have habs'' : -a ≤ (a.natAbs:ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
  let j := ((p:ℤ)-a).toNat/2
  have he : a+2*(j:ℤ) = p := by unfold j; omega
  have hj : j ≤ n := by omega
  have w : Witness a 2 n p j := by
    refine ⟨hpr,by omega,?_,by omega,hj,1,?_,by omega⟩
    · rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    · intro h
      rw [Int.natCast_dvd] at h
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) h
  exact ⟨j,w,by omega,by omega,by omega,he⟩

end TaylorGalois.Primes.HalfComposite
