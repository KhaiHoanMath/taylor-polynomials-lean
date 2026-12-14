import TaylorGalois.HalfCompositeWindow
import TaylorGalois.HalfCompositeDivisors

/-! # Prime selections avoiding all block and short-cycle obstructions -/

namespace TaylorGalois.Primes.HalfComposite
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

private theorem product_union_le {S T : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) :
    (∏ p ∈ S ∪ T,p) ≤ (∏ p ∈ S,p)*(∏ p ∈ T,p) := by
  have hi : 1 ≤ ∏ p ∈ S ∩ T,p := one_le_prod' (fun p hp => hS p (mem_inter.mp hp).1)
  have he := prod_union_inter (s₁:=S) (s₂:=T) (f:=fun p : ℕ => p)
  nlinarith only [hi,he,Nat.zero_le (∏ p ∈ S ∪ T,p)]

theorem avoiding_witness {a : ℤ} {n m r : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hs : SmallPrimeSupport a n) (hE : E.card ≤ n.sqrt/10+6)
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ n < 2*j := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  let D := fun d => P.filter (fun p => ∃ j, Witness a 2 n p j ∧ a+2*(j:ℤ)=p ∧ d ∣ j)
  have hpos (d p : ℕ) (hp : p ∈ D d) : 1 ≤ p :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.pos
  have hcost (d : ℕ) (hd : 2 ≤ d) (hdn : d ∣ n) :
      (∏ p ∈ D d,p) ≤ 2^(n/1500) :=
    divisor_cost (by omega) ha (by omega) hs hd hdn (fun p hp => (mem_filter.mp hp).2)
  have hmdiv : m ∣ n := ⟨r,he.symm⟩
  have hrdiv : r ∣ n := ⟨m,(Nat.mul_comm r m).trans he |>.symm⟩
  have hprod : (∏ p ∈ D m ∪ D r,p) ≤ 2^(2*(n/1500)) := by
    apply (product_union_le (hpos m)).trans
    exact (Nat.mul_le_mul (hcost m hm hmdiv) (hcost r (by omega) hrdiv)).trans_eq
      (by rw [← pow_add]; congr 1; omega)
  have hpos' (p : ℕ) (hp : p ∈ D m ∪ D r) : 1 ≤ p := by
    rcases mem_union.mp hp with h | h
    · exact hpos m p h
    · exact hpos r p h
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
    exists_prime_outside_cost hn habs hE hpos' hprod
  obtain ⟨j,w,hj,hj',hjn,hlin⟩ := witness_of_prime hn ha habs hpr hlo hhi hshort hupper
  have hpP : p ∈ P := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hpr⟩,hlo⟩
  have hnE : p ∉ E := fun h => hout (mem_union_left _ h)
  have hnD : p ∉ D m ∪ D r := fun h => hout (mem_union_right _ h)
  refine ⟨p,j,w,hlo,hnE,by omega,hj',?_,?_,hjn⟩
  · intro hd
    exact hnD (mem_union_left _ (mem_filter.mpr ⟨hpP,j,w,hlin,hd⟩))
  · intro hd
    exact hnD (mem_union_right _ (mem_filter.mpr ⟨hpP,j,w,hlin,hd⟩))

theorem short_witness {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hs : SmallPrimeSupport a n) (hE : E.card ≤ n.sqrt/10+6) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n ∧ n < 2*j := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  let T := P.filter (fun p => ∃ j, Witness a 2 n p j ∧ a+2*(j:ℤ)=p ∧
    j+2 ≤ n ∧ (n-j) ∣ n)
  have hdata : ∀ p ∈ T, ∃ j, Witness a 2 n p j ∧ a+2*(j:ℤ)=p ∧
      j+2 ≤ n ∧ (n-j) ∣ n := fun p hp => (mem_filter.mp hp).2
  choose! j w he hj hd using hdata
  have hlarge (p : ℕ) (hp : p ∈ T) : 65536 ≤ n-j p := by
    by_contra! hsmall
    have hnj : j p ≤ n := by have := hj p hp; omega
    have hdj : (n-j p) ∣ j p := by
      have h := Nat.dvd_sub (hd p hp) (dvd_refl (n-j p))
      simpa only [Nat.sub_sub_self hnj] using h
    exact index_not_dvd_small (by omega) (w p hp).prime (w p hp).large
      (he p hp) hs (by have := hj p hp; omega) (hd p hp) hsmall hdj
  have hc := short_divisor_cards (by omega : 0 < n)
    (fun p hp => ⟨he p hp,(w p hp).le,hlarge p hp,hd p hp⟩)
  have hup (p : ℕ) (hp : p ∈ T) : p ≤ 2*n :=
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2
  have hcost : (∏ p ∈ T,p) ≤ 2^(2*(n/1500)) :=
    (short_divisor_product hn hup hc.1 hc.2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos (p : ℕ) (hp : p ∈ T) : 1 ≤ p := (w p hp).prime.pos
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
    exists_prime_outside_cost hn habs hE hpos hcost
  obtain ⟨i,wi,hi,hi',hin,hlin⟩ := witness_of_prime hn ha habs hpr hlo hhi hshort hupper
  have hpP : p ∈ P := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hpr⟩,hlo⟩
  refine ⟨p,i,wi,hlo,fun h => hout (mem_union_left _ h),hi,hi',?_,hin⟩
  intro hd
  exact hout (mem_union_right _ (mem_filter.mpr ⟨hpP,i,wi,hlin,hi',hd⟩))

theorem odd_degree {a : ℤ} {n : ℕ} (ha : a.natAbs.Coprime 2)
    (hs : SmallPrimeSupport a n) : Odd n := by
  have hnd : ¬2 ∣ n := fun h =>
    (Nat.prime_two.coprime_iff_not_dvd.mp ha.symm) (hs 2 Nat.prime_two h (by decide))
  exact Nat.odd_iff.mpr (by omega)

end TaylorGalois.Primes.HalfComposite
