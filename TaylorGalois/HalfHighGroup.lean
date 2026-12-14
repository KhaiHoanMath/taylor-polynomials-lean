import TaylorGalois.HalfHighSupply
import TaylorGalois.HalfHighShort
import TaylorGalois.HalfReducedBinomial

/-!
# The exact positive-margin half-integral cutoff in every degree

The upper-window residue estimates supply the previously missing
block-factor tests above `2^80`. Together with the existing checked
initial range they establish the manuscript's cutoff with `2*C`, over
every number field and for arbitrary permitted rational weights.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset
open scoped Classical

/-- Upper-window Galois-group tests with the appendix's exceptional-set
budget, without a small-prime-support restriction. -/
theorem half_group_large_of_high_margin_card (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n,u i ≠ 0)
    (hw : ∀ p j,3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) := by
  have hi := half_irreducible_large F (by omega) ha habs hE hJ hF hu hw
  have ht : Inertia.Tests (HalfBlockWitness a n J E) n := by
    constructor
    · obtain ⟨p,j,w,hp,hpE,hshort,hjn,hdiv,hj,_⟩ :=
        Primes.HalfHighShort.short_witness hn ha habs (by omega : E.card ≤ n.sqrt/10+6)
      exact ⟨j,hshort,hjn,hdiv,p,w,hp,hpE,by omega⟩
    · intro m r hm hmr he
      obtain ⟨p,j,w,hp,hpE,hj,hjn,hmj,hrj,hnj,_⟩ :=
        Primes.HalfHigh.avoiding_witness hn ha habs
          (by omega : E.card ≤ n.sqrt/10+6) hm hmr he
      exact ⟨j,hj,hjn,hmj,hrj,p,w,hp,hpE,by omega⟩
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree=n := by
    obtain ⟨j,_,_,_,p,w,_⟩ := ht.short
    rw [natDegree_map,w.degree hu]
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro j ⟨p,w,hp,hpE,hJj⟩
  have : Fact p.Prime := ⟨w.prime⟩
  simpa only [w.degree hu] using
    Inertia.twoEdge_cycles (w.twoEdge_weights hu (hw p j hp hpE hJj w))
      (by rw [w.degree hu]; exact w.large) (hF p w.prime w.large) rfl

/-- The exact reduced half-integral cutoff, including the original
`2*C` coefficient margin, suffices in every degree. -/
theorem half_group_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C) (hn : halfThreshold F a C ≤ n)
    (hu : ∀ i ≤ n,u i ≠ 0)
    (hv : ∀ p : ℕ,p.Prime → (n:ℝ)+C < p → ∀ i ≤ n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) := by
  by_cases hlarge : 2^80 ≤ n
  · obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
    apply half_group_large_of_high_margin_card F (E:=∅) (J:=0) hlarge ha habs
      (by
        simp only [card_empty]
        have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
        omega)
      (by omega) hF hu
    intro p j hp _ _ w
    have hp' : (n:ℝ)+C < p := by
      have : (3:ℝ)*n < 2*p := by exact_mod_cast hp
      linarith
    constructor
    · intro i hi
      exact (hv p w.prime hp' i hi).ge
    · intro i hi
      apply hv p w.prime hp' i
      rcases hi with rfl | rfl | rfl
      · omega
      · exact w.le
      · exact le_rfl
  exact half_group_of_reduced_threshold_below_two_pow_eighty F ha hC hn (by omega) hu hv

/-- At the largest admissible margin `C=n/2`, units are needed only at
primes strictly greater than `3n/2`. This includes the entire formerly
uncovered infinite region. -/
theorem half_group_at_maximal_margin (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hF : ramificationBound F ≤ n) (hu : ∀ i ≤ n,u i ≠ 0)
    (hv : ∀ p : ℕ,p.Prime → 3*n < 2*p → ∀ i ≤ n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g=⊤) := by
  have hthreshold : halfThreshold F a ((n:ℝ)/2) ≤ n := by
    rw [halfThreshold,Nat.ceil_le,max_le_iff,max_le_iff]
    exact ⟨by exact_mod_cast habs,by linarith,by exact_mod_cast hF⟩
  apply half_group_of_reduced_threshold F ha (by positivity) hthreshold hu
  intro p hp hpn
  apply hv p hp
  have : (3:ℝ)*n < 2*p := by linarith
  exact_mod_cast this

/-- The exact positive-margin cutoff also gives the literal
alternating-or-symmetric classification. -/
theorem half_dichotomy_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C) (hn : halfThreshold F a C ≤ n)
    (hu : ∀ i ≤ n,u i ≠ 0)
    (hv : ∀ p : ℕ,p.Prime → (n:ℝ)+C < p → ∀ i ≤ n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ (Central.image g=Central.alt g ∨ Central.image g=⊤) := by
  obtain ⟨hi,hg,_⟩ := half_group_of_reduced_threshold F ha hC hn hu hv
  let g := (row a 2 n u).map (Rat.castHom F)
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have hclass := Sign.galois_image_of_alternating_containment
    (E:=g.SplittingField) g hi.separable hi.natDegree_pos hg
  refine ⟨hi,?_⟩
  by_cases hs : IsSquare g.discr
  · exact Or.inl (hclass.1 hs)
  · exact Or.inr (hclass.2 hs)

end TaylorGalois.Reciprocal
