import TaylorGalois.HalfInfiniteSelection
import TaylorGalois.HalfBlockConclusions
import TaylorGalois.HalfBlockBinomial

/-!
# The exact reduced half-integral cutoff for irreducibility and prime-degree groups

The finite certificates cover the initial interval. Beyond one million,
an elementary factorial-ratio estimate supplies short-cycle witnesses.
Two of these witnesses prove irreducibility in every degree. In prime
degree there is no proper block-size factorization to exclude, giving the
full symmetric group as well. Both statements include the polynomial-weight
appendix and binomial sections, without an upper bound on the degree.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes.HalfInfinite
open scoped Classical

theorem half_two_witnesses_large {a : ℤ} {n J : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n) :
    ∃ j k, HalfBlockWitness a n J E j ∧ HalfBlockWitness a n J E k ∧
      j ≠ k ∧ j+k ≠ n := by
  obtain ⟨p,j,wp,hp,hpE,_,_,hjn,he⟩ := short_witness hn ha habs (by omega : E.card ≤ n.sqrt/10+6)
  have hc : (insert p E).card ≤ n.sqrt/10+6 := (card_insert_le _ _).trans (by omega)
  obtain ⟨q,k,wq,hq,hqE,_,_,hkn,heq⟩ := short_witness hn ha habs hc
  have hqE' : q ≠ p ∧ q ∉ E := by simpa using hqE
  exact ⟨j,k,⟨p,wp,hp,hpE,by omega⟩,⟨q,wq,hq,hqE'.2,by omega⟩,by omega,by omega⟩

theorem half_irreducible_large (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hw : ∀ p j, 3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    Irreducible ((row a 2 n u).map (Rat.castHom F)) := by
  obtain ⟨j,k,⟨p,wp,hp,hpE,hJj⟩,⟨q,wq,hq,hqE,hJk⟩,hne,hsum⟩ :=
    half_two_witnesses_large hn ha habs hE hJ
  exact weighted_irreducible F wp wq hne hsum hF hu
    (hw p j hp hpE hJj wp) (hw q k hq hqE hJk wq)

theorem half_prime_supply {a : ℤ} {n J : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (hnp : n.Prime) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n) :
    (∃ j k, HalfBlockWitness a n J E j ∧ HalfBlockWitness a n J E k ∧
      j ≠ k ∧ j+k ≠ n) ∧ Inertia.Tests (HalfBlockWitness a n J E) n := by
  obtain ⟨p,j,wp,hp,hpE,hj,hj',hjn,he⟩ := short_witness hn ha habs (by omega : E.card ≤ n.sqrt/10+6)
  have hc : (insert p E).card ≤ n.sqrt/10+6 := (card_insert_le _ _).trans (by omega)
  obtain ⟨q,k,wq,hq,hqE,hk,hk',hkn,heq⟩ := short_witness hn ha habs hc
  have hqE' : q ≠ p ∧ q ∉ E := by simpa using hqE
  have hwp : HalfBlockWitness a n J E j := ⟨p,wp,hp,hpE,by omega⟩
  have hwq : HalfBlockWitness a n J E k := ⟨q,wq,hq,hqE'.2,by omega⟩
  have hnd : ¬(n-j) ∣ n := by
    intro hd
    rcases (Nat.dvd_prime hnp).mp hd with h | h <;> omega
  refine ⟨⟨j,k,hwp,hwq,by omega,by omega⟩,⟨⟨j,hj,hj',hnd,hwp⟩,?_⟩⟩
  intro m r hm hmr he
  have hmr' : 2*m ≤ n := by
    have := Nat.mul_le_mul_left m (hm.trans hmr)
    omega
  rcases (Nat.dvd_prime hnp).mp (show m ∣ n from ⟨r,he.symm⟩) with h | h <;> omega

theorem half_prime_group_large (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (hnp : n.Prime) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hw : ∀ p j, 3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨⟨j,k,⟨p,wp,hp,hpE,hJj⟩,⟨q,wq,hq,hqE,hJk⟩,hne,hsum⟩,ht⟩ :=
    half_prime_supply hn hnp ha habs hE hJ
  have hi := weighted_irreducible F wp wq hne hsum hF hu
    (hw p j hp hpE hJj wp) (hw q k hq hqE hJk wq)
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map,wp.degree hu]
  refine ⟨hi,Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro i ⟨z,wz,hz,hout,hJi⟩
  have : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (hw z i hz hout hJi wz))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

/-- The manuscript's exact reduced half-integral threshold suffices for
irreducibility in every degree, with no upper bound on the degree. -/
theorem half_irreducible_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C)
    (hn : halfThreshold F a C ≤ n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ)+C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible ((row a 2 n u).map (Rat.castHom F)) := by
  by_cases hsmall : n ≤ 1036784
  · exact (half_group_of_reduced_threshold_checked F ha hC hn hsmall hu hv).1
  obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
  apply half_irreducible_large F (E:=∅) (J:=0) (by omega) ha habs
    (by simp only [Finset.card_empty]; have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega)); omega)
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

/-- Every prime degree at the manuscript's exact reduced cutoff has
the full symmetric group. No upper bound on the degree is imposed. -/
theorem half_prime_group_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C)
    (hn : halfThreshold F a C ≤ n) (hnp : n.Prime)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ)+C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.image g = ⊤ := by
  obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha'
  have hodd : Odd n := hnp.odd_of_ne_two (by omega)
  suffices h : let g := (row a 2 n u).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) from
    ⟨h.1,h.2.2 hodd⟩
  by_cases hsmall : n ≤ 1036784
  · exact half_group_of_reduced_threshold_checked F ha hC hn hsmall hu hv
  apply half_prime_group_large F (E:=∅) (J:=0) (by omega) hnp ha habs
    (by simp only [Finset.card_empty]; have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega)); omega)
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

end TaylorGalois.Reciprocal

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The exact polynomial-weight appendix maximum suffices for
irreducibility in every half-integral degree. -/
theorem irreducible_at_half_appendix_bound (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n)
    (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    Irreducible ((∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom F)) := by
  by_cases hsmall : n ≤ 1036784
  · exact (group_at_half_appendix_bound_checked F ha hD hu he hk₀ hn hsmall
      hJ hD' hk hd hm hpre).1
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n := by
    have hle := le_sup (f := fun i => max (u i).num.natAbs (u i).den) (mem_range.mpr hi)
    have : prefixHeight u J ≤ n := by omega
    exact max_le_iff.mp (hle.trans this)
  obtain ⟨E,hE,hw⟩ := explicit_exclusions_after_tail ha (by decide) hD hu he hk₀
    (by omega) (by omega) (by omega) (by omega) (by omega) hpre'
  have hdw : A.natDegree+2 ≤ n.sqrt/10 := by
    have hroot : 10*(A.natDegree+2) ≤ n.sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hd])
    omega
  rw [← row_weights ha (by decide) n]
  exact half_irreducible_large F (by omega) ha habs (by omega) hJ hF
    (fun i _ => weights_ne ha (by decide) hu i) (fun p j _ => hw p j)

/-- Polynomially weighted half-integral tails at the exact appendix
maximum, for every prime degree. All actual leading-value prime losses
are included; there is no upper bound on the degree. -/
theorem prime_group_at_half_appendix_bound (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n) (hnp : n.Prime)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n)
    (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.image g = ⊤ := by
  have hn100 : 100 ≤ n := by nlinarith [Nat.zero_le A.natDegree]
  have hodd : Odd n := hnp.odd_of_ne_two (by omega)
  suffices h : let g := (∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) from
    ⟨h.1,h.2.2 hodd⟩
  by_cases hsmall : n ≤ 1036784
  · exact group_at_half_appendix_bound_checked F ha hD hu he hk₀ hn hsmall hJ hD' hk hd hm hpre
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n := by
    have hle := le_sup (f := fun i => max (u i).num.natAbs (u i).den) (mem_range.mpr hi)
    have : prefixHeight u J ≤ n := by omega
    exact max_le_iff.mp (hle.trans this)
  obtain ⟨E,hE,hw⟩ := explicit_exclusions_after_tail ha (by decide) hD hu he hk₀
    (by omega) (by omega) (by omega) (by omega) (by omega) hpre'
  have hdw : A.natDegree+2 ≤ n.sqrt/10 := by
    have hroot : 10*(A.natDegree+2) ≤ n.sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hd])
    omega
  rw [← row_weights ha (by decide) n]
  exact half_prime_group_large F (by omega) hnp ha habs (by omega) hJ hF
    (fun i _ => weights_ne ha (by decide) hu i) (fun p j _ => hw p j)

end TaylorGalois.Reciprocal.PolynomialWeights

namespace TaylorGalois.Binomial
open PrimeSupply Reciprocal Polynomial Central
open scoped Classical

/-- Irreducibility of every half-integral binomial section beyond the
exact reduced cutoff, without an upper degree bound. -/
theorem half_irreducible_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0 ≤ n) : Irreducible (B ((a:F)/2) n) := by
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha'
  by_cases hsmall : n ≤ 1036784
  · exact (half_group_checked F ha (by omega) hsmall habs hF).1
  obtain ⟨j,k,⟨p,wp,_,_,_⟩,⟨q,wq,_,_,_⟩,hne,hsum⟩ :=
    half_two_witnesses_large (E:=∅) (J:=0) (by omega) ha habs
      (by simp only [Finset.card_empty]; have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega)); omega)
      (by omega)
  exact irreducible_B_field_of_witnesses F (by decide : 2 ≠ 0)
    (nonintegral ha (by decide : 2 ≤ 2)) wp wq hne hsum hF

/-- All prime-degree half-integral binomial sections beyond the exact
reduced cutoff are irreducible with full symmetric Galois group. -/
theorem half_prime_group_of_reduced_threshold (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0 ≤ n) (hnp : n.Prime) :
    Irreducible (B ((a:F)/2) n) ∧ image (B ((a:F)/2) n) = ⊤ := by
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha'
  have hodd : Odd n := hnp.odd_of_ne_two (by omega)
  by_cases hsmall : n ≤ 1036784
  · obtain ⟨hi,_,ho⟩ := half_group_checked F ha (by omega) hsmall habs hF
    exact ⟨hi,ho hodd⟩
  obtain ⟨⟨j,k,⟨p,wp,_,_,_⟩,⟨q,wq,_,_,_⟩,hne,hsum⟩,ht⟩ :=
    half_prime_supply (E:=∅) (J:=0) (by omega) hnp ha habs
      (by simp only [Finset.card_empty]; have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega)); omega)
      (by omega)
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hi := irreducible_B_field_of_witnesses F (by decide : 2 ≠ 0) hnd wp wq hne hsum hF
  have hd := natDegree_B (admissible_rat F (by decide : 2 ≠ 0) hnd) n
  refine ⟨hi,(Inertia.Types.large_image ?_ hi hd (by omega)).2 hodd⟩
  apply ht.mono
  rintro i ⟨z,wz,_,_,_⟩
  exact Inertia.binomial_cycles (by decide) hnd wz (hF z wz.prime wz.large)

end TaylorGalois.Binomial
