import TaylorGalois.HalfTwinGroup
import TaylorGalois.HalfInfinitePrime
import TaylorGalois.HalfTwinCover

/-!
# The full reduced half-integral cutoff for binomial sections

The previously certified initial interval, the finite twin-prime cover,
and the all-degree analytic supply above `2^80` meet with no gap. Thus
the exact cutoff `ceil(max(100*|a|, R_F))` gives the complete alternating
or symmetric classification in every degree, including arbitrary composites.

This module gives the unbounded zero-margin reciprocal-row theorem and
the finite positive-margin range. The full positive-margin theorem at
the original `2*C` cutoff, in every degree, is assembled separately in
`HalfHighGroup` from the quantitative upper-window residue estimates.
`HalfPolynomialReduced` gives the complete polynomial-weight refinement.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The exact reduced positive-margin cutoff holds throughout the
entire certified range below `2^80`, with no condition on the degree's
prime factors and no strengthened margin assumption. -/
theorem half_group_of_reduced_threshold_below_two_pow_eighty
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0≤C) (hn : halfThreshold F a C≤n)
    (hn' : n<2^80) (hu : ∀ i≤n,u i≠0)
    (hv : ∀ p : ℕ,p.Prime → (n:ℝ)+C<p → ∀ i≤n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g≤Central.image g ∧ (Odd n → Central.image g=⊤) := by
  by_cases hsmall : n≤1036784
  · exact half_group_of_reduced_threshold_checked F ha hC hn hsmall hu hv
  obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
  obtain ⟨L,U,hL,hLn,hnU,⟨D⟩⟩ := Primes.HalfTwin.exists_block (n:=n) (by omega) hn'
  apply half_group_of_twin_block F D hL hLn hnU ha habs hF hu
  intro p j hp w
  have hp' : (n:ℝ)+C<p := by
    have : (3:ℝ)*n<2*p := by exact_mod_cast hp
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

/-- All half-integral row degrees are covered at the explicit linear
margin `100*ceil(C)`, without the former artificial `2^80` floor.
The stronger paper margin `2C` alone is not asserted here. -/
theorem half_group_at_linear_margin (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0≤C) (hn : halfThreshold F a C≤n)
    (hmargin : 100*⌈C⌉₊≤n) (hu : ∀ i≤n,u i≠0)
    (hv : ∀ p : ℕ,p.Prime → (n:ℝ)+C<p → ∀ i≤n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g≤Central.image g ∧ (Odd n → Central.image g=⊤) := by
  by_cases hsmall : n≤1036784
  · exact half_group_of_reduced_threshold_checked F ha hC hn hsmall hu hv
  obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
  have hw (p j : ℕ) (w : Witness a 2 n p j) (hp : (n:ℝ)+C<p) : GoodWeights n p j u := by
    constructor
    · intro i hi
      exact (hv p w.prime hp i hi).ge
    · intro i hi
      apply hv p w.prime hp i
      rcases hi with rfl | rfl | rfl
      · omega
      · exact w.le
      · exact le_rfl
  by_cases hlarge : 2^80≤n
  · have hb : bound a 2 ⌈C⌉₊≤n := by
      unfold bound
      norm_num
      omega
    apply half_group_of_card F ha hb hF hu (E:=∅)
      (by simp only [card_empty]; exact Nat.le_sqrt'.mpr (by omega))
    intro p j hp _ w
    have hCeil : C≤(⌈C⌉₊:ℝ) := Nat.le_ceil C
    have hp' : (n:ℝ)+(⌈C⌉₊:ℕ)<p := by exact_mod_cast hp
    exact hw p j w (by linarith)
  exact half_group_of_reduced_threshold_below_two_pow_eighty F ha hC hn (by omega) hu hv

/-- The exact reduced threshold gives the full group theorem when every
weight through degree `n` is nonzero and a unit at all primes above `n`. -/
theorem half_group_of_reduced_threshold_zero_margin (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hn : halfThreshold F a 0≤n)
    (hu : ∀ i≤n,u i≠0)
    (hv : ∀ p : ℕ,p.Prime → n<p → ∀ i≤n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g≤Central.image g ∧ (Odd n → Central.image g=⊤) := by
  apply half_group_at_linear_margin F ha (by positivity) hn (by norm_num) hu
  intro p hp hpn i hi
  exact hv p hp (by exact_mod_cast hpn) i hi

/-- The zero-margin row theorem gives the literal alternating-or-symmetric
classification, without an additional group-theoretic premise. -/
theorem half_dichotomy_of_reduced_threshold_zero_margin (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hn : halfThreshold F a 0≤n)
    (hu : ∀ i≤n,u i≠0)
    (hv : ∀ p : ℕ,p.Prime → n<p → ∀ i≤n,padicValRat p (u i)=0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ (Central.image g=Central.alt g ∨ Central.image g=⊤) := by
  obtain ⟨hi,hg,_⟩ := half_group_of_reduced_threshold_zero_margin F ha hn hu hv
  let g := (row a 2 n u).map (Rat.castHom F)
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have hclass := Sign.galois_image_of_alternating_containment
    (E:=g.SplittingField) g hi.separable hi.natDegree_pos hg
  refine ⟨hi,?_⟩
  by_cases hs : IsSquare g.discr
  · exact Or.inl (hclass.1 hs)
  · exact Or.inr (hclass.2 hs)

end TaylorGalois.Reciprocal

namespace TaylorGalois.Binomial
open PrimeSupply Reciprocal Polynomial Central
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {n : ℕ}

/-- Alternating containment and odd-degree symmetry in every degree at
the manuscript's exact reduced half-integral threshold. -/
theorem half_group_of_reduced_threshold (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0≤n) :
    let g := B ((a:F)/2) n
    Irreducible g ∧ alt g ≤ image g ∧ (Odd n → image g=⊤) := by
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have ha' : a≠0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  by_cases hsmall : n≤1036784
  · exact half_group_checked F ha (by omega) hsmall habs hF
  have hi := half_irreducible_of_reduced_threshold F ha hn
  have hnd := nonintegral ha (by decide : 2≤2)
  have hd := natDegree_B (admissible_rat F (by decide : 2≠0) hnd) n
  have ht : Inertia.Types (image (B ((a:F)/2) n)) n := by
    by_cases hlarge : 2^80≤n
    · have hb : bound a 2 0≤n := by
        unfold bound
        norm_num
        omega
      have htests := half_tests_of_card (E:=∅) ha hb
        (by simp only [Finset.card_empty]; exact Nat.le_sqrt'.mpr (by omega))
      apply htests.mono
      rintro j ⟨p,w,_,_⟩
      exact Inertia.binomial_cycles (by decide) hnd w (hF p w.prime w.large)
    · obtain ⟨L,U,hL,hLn,hnU,⟨D⟩⟩ := Primes.HalfTwin.exists_block (n:=n) (by omega) (by omega)
      obtain ⟨_,htests⟩ := half_supply_of_twin_block D hL hLn hnU ha habs
      apply htests.mono
      rintro j ⟨p,w,_,_,_⟩
      exact Inertia.binomial_cycles (by decide) hnd w (hF p w.prime w.large)
  exact ⟨hi,Inertia.Types.large_image ht hi hd (by omega)⟩

/-- Both directions of the discriminant square-class criterion hold at
the exact reduced half-integral cutoff, with no degree upper bound. -/
theorem half_classification_of_reduced_threshold (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0≤n) :
    let g := B ((a:F)/2) n
    Irreducible g ∧ (image g=alt g ↔ CountField.criterion F a 2 n) ∧
      (image g=⊤ ↔ ¬CountField.criterion F a 2 n) := by
  obtain ⟨hi,hg,ho⟩ := half_group_of_reduced_threshold F ha hn
  obtain ⟨habs,_,_⟩ := halfThreshold_spec F hn
  have ha' : a≠0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  let g := B ((a:F)/2) n
  have hnd := nonintegral ha (by decide : 2≤2)
  have hsep : g.Separable := separable_B (admissible_rat F (by decide) hnd) n
  have hdeg : 2≤g.natDegree := by
    have hd : g.natDegree=n := by
      simpa [g] using natDegree_B (admissible_rat F (by decide) hnd) n
    omega
  have hne := CountField.alt_ne_top g hsep hdeg
  have hsquare : IsSquare g.discr ↔ CountField.criterion F a 2 n := by
    rcases Nat.even_or_odd n with he | he
    · simpa [g,CountField.criterion,he] using
        isSquare_discr_rat_iff F (by decide : 2≠0) hnd (by omega) he
    · apply iff_of_false ?_ (fun h => (Nat.not_even_iff_odd.mpr he) h.1)
      intro hsq
      have hle := (image_le_alt_iff g hsep (by omega)).mpr hsq
      rw [show image g=⊤ from ho he] at hle
      exact hne (top_le_iff.mp hle)
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have hclass := Sign.galois_image_of_alternating_containment
    (E:=g.SplittingField) g hsep (by omega) hg
  rw [← hsquare]
  refine ⟨hi,⟨fun he => (image_le_alt_iff g hsep (by omega)).mp he.le,hclass.1⟩,
    ⟨?_,hclass.2⟩⟩
  intro ht hsq
  exact hne ((hclass.1 hsq).symm.trans ht)

end TaylorGalois.Binomial
