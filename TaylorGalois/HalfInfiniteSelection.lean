import TaylorGalois.HalfInfiniteBounds
import TaylorGalois.ReciprocalRow

/-!
# Half-integral short-cycle witnesses in all sufficiently large degrees

The numerator moves only one substantial endpoint of the upper-prime
window. The opposite endpoint costs at most four integers. This leaves
room for the small exceptional set used by polynomial weights.
-/

namespace TaylorGalois.Primes.HalfInfinite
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

theorem exists_short_prime {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) :
    ∃ p, p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧
      3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ E := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  let L := n/100+8
  let x := if 0 ≤ a then 3*n/2 else 2*n+1-L
  let A := if 0 ≤ a then Ioc (2*n-4) (2*n) else Ioc (3*n/2) (3*n/2+4)
  let B := P.filter (fun p => x ≤ p ∧ p < x+L)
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
  have hb : (∏ p ∈ B,p) ≤ 2^(10*L) := endpoint_cost hx hL hD (by
    intro p h
    obtain ⟨hP,hx⟩ := mem_filter.mp h
    have hh := hp p hP
    exact ⟨hh.1,by omega,hx⟩)
  by_contra! hnone
  have hcover : P \ B ⊆ A ∪ E := by
    intro p h
    obtain ⟨hP,hB⟩ := mem_sdiff.mp h
    have hh := hp p hP
    by_cases he : p ∈ E
    · exact mem_union_right _ he
    apply mem_union_left
    have hno := hnone p hh.1 hh.2.2.2 hh.2.2.1
    have hbad : ¬(3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a) :=
      fun h => he (hno h.1 h.2)
    have hb' : ¬(x ≤ p ∧ p < x+L) := fun h => hB (mem_filter.mpr ⟨hP,h⟩)
    have habs : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
    have habs' : -a ≤ (a.natAbs:ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
    unfold A x L at *
    split_ifs at * <;> simp only [mem_Ioc] <;> omega
  have hc : (P \ B).card ≤ n.sqrt/10+10 := by
    have := (card_le_card hcover).trans (card_union_le A E)
    omega
  have hs : (∏ p ∈ P \ B,p) ≤ 2^(n/250) := small_set_bound hn
    (fun p h => (hp p (mem_sdiff.mp h).1).2.2.1) hc
  have hBsub : B ⊆ P := filter_subset _ _
  have hprod : High.upper n ≤ 2^(10*L+n/250) := by
    change (∏ p ∈ P,p) ≤ _
    rw [← prod_inter_mul_prod_sdiff P B,inter_eq_right.mpr hBsub,pow_add]
    exact Nat.mul_le_mul hb hs
  apply (high_product hn).not_ge
  exact hprod.trans (Nat.pow_le_pow_right (by decide) (by unfold L; omega))

theorem short_witness {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ n < 2*j ∧ a+2*(j:ℤ) = p := by
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout⟩ := exists_short_prime hn habs hE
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
  exact ⟨p,j,w,hlo,hout,by omega,by omega,by omega,he⟩

end TaylorGalois.Primes.HalfInfinite
