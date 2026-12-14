import TaylorGalois.HalfCompositeSelection
import TaylorGalois.HalfBlockGroup

/-! # All inertia tests for degrees with supported small prime divisors -/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes.HalfComposite
open scoped Classical

/-- The full pair of inertia tests at the reduced cutoff for the
explicit small-prime-support class of degrees. -/
theorem half_composite_supply {a : ℤ} {n J : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hs : SmallPrimeSupport a n)
    (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n) :
    (∃ j k, HalfBlockWitness a n J E j ∧ HalfBlockWitness a n J E k ∧
      j ≠ k ∧ j+k ≠ n) ∧ Inertia.Tests (HalfBlockWitness a n J E) n := by
  obtain ⟨p,j,wp,hp,hpE,_,_,hjn,he⟩ := Primes.HalfInfinite.short_witness
    hn ha habs (by omega : E.card ≤ n.sqrt/10+6)
  have hc : (insert p E).card ≤ n.sqrt/10+6 := (card_insert_le _ _).trans (by omega)
  obtain ⟨q,k,wq,hq,hqE,_,_,hkn,heq⟩ := Primes.HalfInfinite.short_witness hn ha habs hc
  have hqE' : q ≠ p ∧ q ∉ E := by simpa using hqE
  refine ⟨⟨j,k,⟨p,wp,hp,hpE,by omega⟩,⟨q,wq,hq,hqE'.2,by omega⟩,
    by omega,by omega⟩,?_⟩
  constructor
  · obtain ⟨p,j,w,hp,hpE,hshort,hjn,hnot,hj⟩ :=
      Primes.HalfComposite.short_witness hn ha habs hs (by omega : E.card ≤ n.sqrt/10+6)
    exact ⟨j,hshort,hjn,hnot,p,w,hp,hpE,by omega⟩
  · intro m r hm hmr he
    obtain ⟨p,j,w,hp,hpE,hj,hjn,hmj,hrj,hnj⟩ :=
      avoiding_witness hn ha habs hs (by omega : E.card ≤ n.sqrt/10+6) hm hmr he
    exact ⟨j,hj,hjn,hmj,hrj,p,w,hp,hpE,by omega⟩

end TaylorGalois.Reciprocal
