import TaylorGalois.HalfTwinArithmetic
import TaylorGalois.HalfBlockGroup

/-!
# Half-integral Galois groups from constant-size certified blocks

Five twin pairs and six primes in a separate short window discharge
all inertia tests for every numerator allowed by the reduced cutoff.
The conclusion is uniform in the number field and degree within a block.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes.HalfBlock
open scoped Classical

/-- Constant-size prime data supply both irreducibility witnesses and
all block-size tests, without any polynomial exclusion set. -/
theorem half_supply_of_twin_block {L U n : ℕ} (D : Primes.HalfTwin.DegreeBlock L U)
    {a : ℤ} (hL : 3000≤L) (hLn : L≤n) (hnU : n≤U)
    (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs≤n) :
    (∃ j k,HalfBlockWitness a n 0 ∅ j ∧ HalfBlockWitness a n 0 ∅ k ∧
      j≠k ∧ j+k≠n) ∧ Inertia.Tests (HalfBlockWitness a n 0 ∅) n := by
  have hn : 100≤n := by omega
  have hshort (p : ℕ) (hp : p ∈ D.short.primes) :
      3*n<2*p ∧ 100*p+1000≤199*n := by
    have h := D.short.valid p hp
    omega
  choose! j w hj he using fun p (hp : p ∈ D.short.primes) =>
    half_witness_in_window ha hn habs (D.short.valid p hp).1 (hshort p hp).1 (hshort p hp).2
  have hjbounds (p : ℕ) (hp : p ∈ D.short.primes) :
      2≤j p ∧ j p+2≤n ∧ 4*(n-j p)+7≤n ∧ n<9*(n-j p) := by
    have hpw := D.short.valid p hp
    have hpe := he p hp
    omega
  obtain ⟨S,hS,hsub,hs⟩ := D.short.survivors (E:=∅) (by omega : n≠0) (by simp)
    (fun p hp => (he p hp).symm) (fun p hp => by have := hjbounds p hp; omega)
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hS
  have hp' := hsub hp
  have hq' := hsub hq
  have hneq : j p≠j q := by
    intro h
    apply hpq
    have hpz := he p hp'
    have hqz := he q hq'
    omega
  have ht : Inertia.Tests (HalfBlockWitness a n 0 ∅) n := by
    constructor
    · exact ⟨j p,(hjbounds p hp').2.2.1,(hjbounds p hp').2.1,(hs p hp).2,
        p,w p hp',(hshort p hp').1,by simp,by omega⟩
    · intro m r hm hmr hmrn
      have hpairs (z : ℕ) (hz : z ∈ endpoints D.pairs.pairs) :
          3*n<2*z ∧ 100*z+1000≤199*n := by
        have h := D.pairs.endpoint_valid hz
        exact ⟨by omega,by omega⟩
      choose! k v hk hev using fun z (hz : z ∈ endpoints D.pairs.pairs) =>
        half_witness_in_window ha hn habs (D.pairs.endpoint_valid hz).1
          (hpairs z hz).1 (hpairs z hz).2
      obtain ⟨T,hT,hTsub,hgood⟩ := D.pairs.survivors hLn hm hmr hmrn
        (fun z hz => (hev z hz).symm)
      obtain ⟨z,hz,_,_,_⟩ := one_lt_card.mp hT
      have hz' := hTsub hz
      have hzw := (hpairs z hz').2
      have hze := hev z hz'
      have hzi := hk z hz'
      exact ⟨k z,by omega,by omega,(hgood z hz).1,(hgood z hz).2,
        z,v z hz',(hpairs z hz').1,by simp,by omega⟩
  exact ⟨⟨j p,j q,
    ⟨p,w p hp',(hshort p hp').1,by simp,by omega⟩,
    ⟨q,w q hq',(hshort q hq').1,by simp,by omega⟩,
    hneq,by have := hj p hp'; have := hj q hq'; omega⟩,ht⟩

/-- Every row with unit weights at the certified primes has the full
alternating/symmetric conclusion on a finite twin-prime block. -/
theorem half_group_of_twin_block (F : Type*) [Field F] [NumberField F]
    {L U n : ℕ} (D : Primes.HalfTwin.DegreeBlock L U) {a : ℤ} {u : ℕ → ℚ}
    (hL : 3000≤L) (hLn : L≤n) (hnU : n≤U)
    (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs≤n)
    (hF : UnramifiedAbove F n) (hu : ∀ i≤n,u i≠0)
    (hw : ∀ p j,3*n<2*p → Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g≤Central.image g ∧ (Odd n → Central.image g=⊤) := by
  obtain ⟨⟨j,k,⟨p,wp,hp,_,_⟩,⟨q,wq,hq,_,_⟩,hne,hsum⟩,ht⟩ :=
    half_supply_of_twin_block D hL hLn hnU ha habs
  have hi := weighted_irreducible F wp wq hne hsum hF hu (hw p j hp wp) (hw q k hq wq)
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree=n := by
    rw [natDegree_map,wp.degree hu]
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro i ⟨z,wz,hz,_,_⟩
  have : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (hw z i hz wz))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

end TaylorGalois.Reciprocal
