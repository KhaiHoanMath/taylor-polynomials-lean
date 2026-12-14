import TaylorGalois.HalfHighGroup

/-!
# Exact root-action classification at the half-integral cutoff

The positive-margin group theorem concerns the actual polynomial over the
chosen number field. Its discriminant therefore gives both directions of
the alternating/symmetric classification at the same cutoff. The second
endpoint makes the maximal allowed margin usable without a separate
valuation calculation: every nonzero rational row with numerator and
denominator at most `3*n/2` satisfies the required local unit condition.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Central

/-- At the exact reduced cutoff the discriminant decides the actual
alternating or symmetric root-action group. No stronger degree or margin
bound is needed for either direction of either equivalence. -/
theorem half_classification_of_reduced_threshold
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C) (hn : halfThreshold F a C ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n : ℝ) + C < p →
      ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ (image g = alt g ↔ IsSquare g.discr) ∧
      (image g = ⊤ ↔ ¬IsSquare g.discr) := by
  classical
  obtain ⟨hi, hg, _⟩ := half_group_of_reduced_threshold F ha hC hn hu hv
  obtain ⟨habs, _, _⟩ := halfThreshold_spec F hn
  have ha0 : a ≠ 0 := fun hz =>
    nonintegral ha (by decide : 2 ≤ 2) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha0
  let g := (row a 2 n u).map (Rat.castHom F)
  have hden : a + (2 : ℤ) * n ≠ 0 := by
    intro hz
    exact nonintegral ha (by decide) ⟨-(n : ℤ), by norm_num; omega⟩
  have hc : (row a 2 n u).coeff n ≠ 0 := by
    rw [row_coeff, if_pos le_rfl]
    exact div_ne_zero (mul_ne_zero (hu n le_rfl) (Int.cast_ne_zero.mpr ha0))
      (Int.cast_ne_zero.mpr hden)
  have hdeg : 2 ≤ g.natDegree := by
    rw [show g = (row a 2 n u).map (Rat.castHom F) from rfl, natDegree_map]
    exact (by omega : 2 ≤ n).trans (le_natDegree_of_ne_zero hc)
  have hne := Binomial.CountField.alt_ne_top g hi.separable hdeg
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) :=
    ⟨SplittingField.splits g⟩
  have h := Sign.galois_image_of_alternating_containment
    (E := g.SplittingField) g hi.separable (by omega) hg
  refine ⟨hi, ⟨fun he => (image_le_alt_iff g hi.separable (by omega)).mp he.le, h.1⟩,
    ⟨?_, h.2⟩⟩
  intro ht hsq
  exact hne ((h.1 hsq).symm.trans ht)

/-- Bounded rational numerators and denominators directly supply the unit
hypothesis at the largest allowed margin, including `C = n/2`. The bounds
may depend on the degree and no compatibility between different rows is
required. -/
theorem half_group_of_bounded_rational_weights
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (habs : 100 * a.natAbs ≤ n)
    (hF : ramificationBound F ≤ n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hsize : ∀ i ≤ n,
      2 * (u i).num.natAbs ≤ 3 * n ∧ 2 * (u i).den ≤ 3 * n) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  apply half_group_at_maximal_margin F ha habs hF hu
  intro p _ hp i hi
  have hni := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hu i hi))
  have hnum := Nat.not_dvd_of_pos_of_lt hni
    (show (u i).num.natAbs < p by have := (hsize i hi).1; omega)
  have hden := Nat.not_dvd_of_pos_of_lt (u i).den_pos
    (show (u i).den < p by have := (hsize i hi).2; omega)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnum,
    padicValNat.eq_zero_of_not_dvd hden]

end TaylorGalois.Reciprocal
