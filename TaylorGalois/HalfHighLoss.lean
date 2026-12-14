import TaylorGalois.HalfHighLossArithmetic
import TaylorGalois.HalfHighSupply
import TaylorGalois.HalfInfinitePrime

/-!
# Explicit logarithmic prime losses for half-integral rows

For the full upper window `(3*n/2,2*n]`, coefficient exceptions may have
product at most `2^(n/2000)`. The resulting explicit cardinal allowance
has order `n/log n`, with onset `n ≥ 2^80`. The manuscript's numerical
corollary has a smaller window and specified progression classes, so its
exact-onset conclusion is a different claim.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes
open scoped Classical

/-- Actual group conclusion under a product budget for bad primes. -/
theorem half_group_of_high_product_loss (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hEpos : ∀ p ∈ E,1 ≤ p) (hE : (∏ p ∈ E,p) ≤ 2^(n/2000))
    (hJ : 100*J ≤ n) (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n,u i ≠ 0)
    (hw : ∀ p j,3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) := by
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have ht := HalfHigh.high_total_product hn
  obtain ⟨p,j,wp,hp,hpE,_,_,hjn,hpLin⟩ :=
    HalfHighLoss.witness_of_products (A:=∅) hn ha habs
      (by simpa using (by omega : 4 ≤ 8*n.sqrt)) hEpos hE ht
  have hpE' : p ∉ E := by simpa using hpE
  obtain ⟨q,k,wq,hq,hqE,_,_,hkn,hqLin⟩ :=
    HalfHighLoss.witness_of_products (A:={p}) hn ha habs
      (by simpa using (by omega : 5 ≤ 8*n.sqrt)) hEpos hE ht
  have hqE' : q ≠ p ∧ q ∉ E := by simpa using hqE
  have hne : j ≠ k := by omega
  have hsum : j+k ≠ n := by omega
  have hi := weighted_irreducible F wp wq hne hsum hF hu
    (hw p j hp hpE' (by omega) wp) (hw q k hq hqE'.2 (by omega) wq)
  have htests : Inertia.Tests (HalfBlockWitness a n J E) n := by
    constructor
    · obtain ⟨p,j,w,hp,hpE,hshort,hju,hdiv,hjn,_⟩ :=
        HalfHighLoss.short_witness_of_products hn ha habs hEpos hE ht
      exact ⟨j,hshort,hju,hdiv,p,w,hp,hpE,by omega⟩
    · intro m r hm hmr he
      obtain ⟨p,j,w,hp,hpE,hj,hju,hmj,hrj,hjn,_⟩ :=
        HalfHighLoss.avoiding_witness_of_products hn ha habs hEpos hE hm hmr he ht
          (fun _ _ hd hr => HalfHigh.high_residue_product hn hd hr)
      exact ⟨j,hj,hju,hmj,hrj,p,w,hp,hpE,by omega⟩
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree=n := by
    rw [natDegree_map,wp.degree hu]
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply htests.mono
  rintro i ⟨z,wz,hz,hout,hJi⟩
  have : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (hw z i hz hout hJi wz))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

/-- Explicit cardinal allowance of order `n/log n` in the full window. -/
theorem half_group_of_high_logarithmic_loss (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hEsize : ∀ p ∈ E,p.Prime ∧ p ≤ 2*n)
    (hE : (Nat.log 2 (2*n)+1)*E.card ≤ n/2000)
    (hJ : 100*J ≤ n) (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n,u i ≠ 0)
    (hw : ∀ p j,3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) :=
  half_group_of_high_product_loss F hn ha habs (fun p hp => (hEsize p hp).1.pos)
    (HalfHighLoss.product_bound_of_card (fun p hp => (hEsize p hp).2) hE) hJ hF hu hw

/-- The original `2*C` coefficient margin is compatible with the
logarithmic exception budget. -/
theorem half_group_of_high_logarithmic_loss_at_margin
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {C : ℝ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hC : 2*C ≤ (n:ℝ)) (hF : UnramifiedAbove F n)
    (hEsize : ∀ p ∈ E,p.Prime ∧ p ≤ 2*n)
    (hE : (Nat.log 2 (2*n)+1)*E.card ≤ n/2000)
    (hu : ∀ i ≤ n,u i ≠ 0)
    (hv : ∀ p : ℕ,p.Prime → (n:ℝ)+C < p → p ∉ E →
      ∀ i ≤ n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) := by
  apply half_group_of_high_logarithmic_loss F (J:=0) hn ha habs hEsize hE (by omega) hF hu
  intro p j hp hpE _ w
  have hp' : (n:ℝ)+C < p := by
    have : (3:ℝ)*n < 2*p := by exact_mod_cast hp
    linarith
  constructor
  · intro i hi
    exact (hv p w.prime hp' hpE i hi).ge
  · intro i hi
    apply hv p w.prime hp' hpE i
    rcases hi with rfl | rfl | rfl
    · omega
    · exact w.le
    · exact le_rfl

end TaylorGalois.Reciprocal
