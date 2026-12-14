import TaylorGalois.HalfSharperSelection
import TaylorGalois.HalfInfinitePrime

/-!
# Half-integral Galois groups with the appendix's exclusion budget

The prime supply is valid from one million onward, with arbitrary
polynomial-weight exclusions and without a condition on prime factors
of the section degree. Only the three Newton-polygon vertices must be
units at each retained witness prime.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The full half-integral group conclusion with the reduced exclusion
budget, at every degree in the analytic range. -/
theorem half_group_large_of_zero_margin_card (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n,u i ≠ 0)
    (hw : ∀ p j,p ∉ E → J ≤ j → Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  have hi := half_irreducible_large F hn ha habs hE hJ hF hu (fun p j _ => hw p j)
  have ht : Inertia.Tests (fun j => ∃ p,Witness a 2 n p j ∧ p ∉ E ∧ J ≤ j) n := by
    constructor
    · obtain ⟨p,j,w,_,hp,hshort,hjn,hdiv,hj,_⟩ :=
        Primes.HalfSharper.short_witness hn ha habs (by omega : E.card ≤ n.sqrt/10+6)
      exact ⟨j,hshort,hjn,hdiv,p,w,hp,by omega⟩
    · intro m r hm hmr he
      obtain ⟨p,j,w,hp,hj,hjn,hmj,hrj,hnj,_⟩ :=
        Primes.HalfSharper.avoiding_witness hn ha habs
          (by omega : E.card ≤ n.sqrt/10+1) hm hmr he
      exact ⟨j,hj,hjn,hmj,hrj,p,w,hp,by omega⟩
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree = n := by
    obtain ⟨j,_,_,_,p,w,_⟩ := ht.short
    rw [natDegree_map,w.degree hu]
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro j ⟨p,w,hp,hJj⟩
  have : Fact p.Prime := ⟨w.prime⟩
  simpa only [w.degree hu] using
    Inertia.twoEdge_cycles (w.twoEdge_weights hu (hw p j hp hJj w))
      (by rw [w.degree hu]; exact w.large) (hF p w.prime w.large) rfl

end TaylorGalois.Reciprocal
