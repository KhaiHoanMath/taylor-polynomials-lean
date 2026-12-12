import TaylorGalois.InertiaAll

/-!
# Uniform half-integral rows in the small-degree ranges

A prime in the interior gives the odd sign in odd degree. In degree four
the prime seven gives a three-cycle. The other degrees combine the
prime-pair certificates with the coprime-index and large-degree tests.
-/

open Polynomial Equiv Equiv.Perm MulAction
open scoped Classical

namespace TaylorGalois.Reciprocal.Half

open Central Inertia

variable {F : Type*} [Field F] [NumberField F] {n j : ℕ} {u : ℕ → ℚ}

def Admissible (n : ℕ) (u : ℕ → ℚ) : Prop :=
  (∀ i ≤ n, u i ≠ 0) ∧ ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0

noncomputable abbrev sectionF (F : Type*) [Field F] [CharZero F] (n : ℕ) (u : ℕ → ℚ) :=
  (row 1 2 n u).map (Rat.castHom F)

theorem section_irreducible (hn : 1 ≤ n) (hf : UnramifiedAbove F n) (h : Admissible n u) :
    Irreducible (sectionF F n u) := by
  have hi := half_irreducible_field F hn hf u h.1 h.2
  rwa [half_map] at hi

theorem section_degree (F : Type*) [Field F] [NumberField F] (h : Admissible n u) :
    (sectionF F n u).natDegree = n := by
  rw [sectionF, natDegree_map]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [row_coeff,if_neg hi.not_ge]
  rw [row_coeff,if_pos le_rfl]
  push_cast
  exact div_ne_zero (mul_ne_zero (h.1 n le_rfl) one_ne_zero) (by positivity)

theorem section_cycles (hf : UnramifiedAbove F n) (h : Admissible n u)
    (hn : 2 ≤ n) (hp : (2*j+1).Prime) (hl : n < 2*j+1) (hu : j ≤ n) :
    ∃ σ ∈ image (sectionF F n u), σ.cycleType = part j + part (n-j) := by
  have w : Witness 1 2 n (2*j+1) j := by
    simpa [show (2*j+1)/2 = j by omega] using half_witness hn hp hl (by omega)
  exact witness_cycles w h.1 (h.2 _ hp hl) (hf _ hp hl)

theorem odd_sign (hn : 2 ≤ n) (hf : UnramifiedAbove F n) (h : Admissible n u)
    (ho : Odd n) : ∃ σ ∈ image (sectionF F n u), sign σ = -1 := by
  obtain ⟨p,q,hp,_,hl,hpq,hu⟩ := Primes.two hn
  obtain ⟨σ,hσ,hs⟩ := witness_cycles (half_witness hn hp hl (by omega)) h.1 (h.2 _ hp hl)
    (hf _ hp hl)
  have := hp.eq_two_or_odd
  exact ⟨σ,hσ,sign_of_interior hs (by omega) (by omega) ho⟩

theorem small (hn : 1 ≤ n) (hn' : n ≤ 3) (hf : UnramifiedAbove F n)
    (h : Admissible n u) : image (sectionF F n u) = ⊤ := by
  have hi := section_irreducible hn hf h
  have hd := section_degree F h
  apply image_eq_top_small hi hi.separable (by omega)
  intro h3 he
  obtain ⟨σ,hσ,hs⟩ := odd_sign (by omega) hf h (show Odd n from ⟨1,by omega⟩)
  exact (by decide : (1:ℤˣ) ≠ -1) ((mem_alternatingGroup.mp (he hσ)).symm.trans hs)

theorem quartic (hf : UnramifiedAbove F 4) (h : Admissible 4 u) :
    alt (sectionF F 4 u) ≤ image (sectionF F 4 u) := by
  let f := sectionF F 4 u
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hi : Irreducible f := section_irreducible (by decide) hf h
  have : IsPretransitive (image f) (f.rootSet f.SplittingField) :=
    gal_range_pretransitive (E := f.SplittingField) f hi
  have hn : Nat.card (f.rootSet f.SplittingField) = 4 := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)]
    exact section_degree F h
  obtain ⟨σ,hσ,hs⟩ := section_cycles hf h (by decide) (j:=3) (by decide) (by decide) (by decide)
  have ht : σ.IsThreeCycle := by
    rw [IsThreeCycle,hs]
    decide
  have hp := primitive_of_one_fixed_cycle hσ ht.isCycle (by rw [ht.card_support,hn])
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp ht hσ

theorem alternating_of_index (hf : UnramifiedAbove F n) (h : Admissible n u)
    (hp : (2*j+1).Prime) (hl : n < 2*j+1) (hj : 2 ≤ j) (hu : j+2 ≤ n)
    (hc : j.Coprime n) : alt (sectionF F n u) ≤ image (sectionF F n u) :=
  alternating_of_cycles (section_irreducible (by omega) hf h) (section_degree F h) hj hu hc
    (section_cycles hf h (by omega) hp hl (by omega))

theorem alternating_regular (hn : 1 ≤ n) (hf : UnramifiedAbove F n) (h : Admissible n u)
    (he : n ≠ 6 ∧ n ≠ 10 ∧ n ≠ 12 ∧ n ≠ 24) :
    alt (sectionF F n u) ≤ image (sectionF F n u) := by
  by_cases h₃ : n ≤ 3
  · rw [small hn h₃ hf h]
    exact le_top
  by_cases h₄ : n = 4
  · subst n
    exact quartic hf h
  by_cases hlarge : 10000000 ≤ n
  · exact (half_all_large F hlarge hf u h.1 h.2).2.1
  by_cases hm : 26 ≤ n
  · exact half_alternating_field F (prime_pairs n hm (by omega)) hf u h.1 h.2
  by_cases hs : (8 ≤ n ∧ n ≤ 9) ∨ (14 ≤ n ∧ n ≤ 21)
  · exact half_alternating_field F (prime_pair_small hs) hf u h.1 h.2
  have : n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 22 ∨ n = 23 ∨ n = 25 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply alternating_of_index (j:=3) hf h <;> decide
  · apply alternating_of_index (j:=5) hf h <;> decide
  · apply alternating_of_index (j:=9) hf h <;> decide
  · apply alternating_of_index (j:=11) hf h <;> decide
  · apply alternating_of_index (j:=15) hf h <;> decide
  · apply alternating_of_index (j:=21) hf h <;> decide
  · apply alternating_of_index (j:=23) hf h <;> decide

/-- Odd degrees have full symmetric group for every admissible row. -/
theorem symmetric_odd (hf : UnramifiedAbove F n) (h : Admissible n u) (ho : Odd n) :
    image (sectionF F n u) = ⊤ := by
  have hoa := ho
  obtain ⟨k,hk⟩ := hoa
  by_cases h₃ : n ≤ 3
  · exact small (by omega) h₃ hf h
  obtain ⟨σ,hσ,hs⟩ := odd_sign (by omega) hf h ho
  exact symmetric_of_alternating_of_odd (alternating_regular (by omega) hf h (by omega)) hσ hs

end TaylorGalois.Reciprocal.Half
