import TaylorGalois.ExtremalMain

/-!
# Closed forms of the extremal comparison

These statements discharge the comparison-field condition under the
two alternatives in the manuscript: absence of quadratic subfields,
or a denominator outside the six exceptional values. They include
the optimizing binomial array and the uniform little-o comparison.

For an arbitrary number field and denominator, a suitable comparison
field is realized inside its algebraic closure with relative degree
at most two. No quantitative logarithmic rate is asserted here.
-/

namespace TaylorGalois.Extremal
open Filter Topology Binomial.CountField

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ} {C : ℝ}

/-- The same-field part of the extremal corollary, including attainment
and a comparison uniform over all admissible multiplier arrays. -/
theorem same_field_conclusions
    (hs : (¬∃ L : IntermediateField ℚ F, Module.finrank ℚ L = 2) ∨
      b ∉ ({2,3,4,6,10,12} : Finset ℕ))
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
      rate (excess F F a b u) x < ε) ∧
    IsGreatest (upperLimits F a b C) (constant F a b) ∧
    Reciprocal.Admissible C Binomial.multiplier ∧
    Tendsto (rate (rowBad F a b Binomial.multiplier)) atTop (𝓝 (constant F a b)) := by
  have he : ComparisonField F F a b := hs.elim
    (comparison_of_no_quadratic F a b) (comparison_of_ordinary F a)
  exact ⟨comparison F F he ha hb hC, extremal F he ha hb hC⟩

/-- Every denominator outside the six listed values has the sharp
binomial leading constant over every number field. -/
theorem extremal_ordinary (ho : b ∉ ({2,3,4,6,10,12} : Finset ℕ))
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    IsGreatest (upperLimits F a b C) (constant F a b) :=
  (same_field_conclusions F (Or.inr ho) ha hb hC).2.1

/-- No denominator restriction is needed when the field has no
quadratic subfield. This includes fields of even degree with this property. -/
theorem extremal_no_quadratic
    (hq : ¬∃ L : IntermediateField ℚ F, Module.finrank ℚ L = 2)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    IsGreatest (upperLimits F a b C) (constant F a b) :=
  (same_field_conclusions F (Or.inl hq) ha hb hC).2.1

/-- A comparison field always exists, and needs at most one quadratic
adjunction. It is a concrete intermediate field of the algebraic closure. -/
theorem exists_comparison_extension (a : ℤ) (b : ℕ) :
    ∃ L : IntermediateField F (AlgebraicClosure F), NumberField L ∧
      Module.finrank F L ≤ 2 ∧ ComparisonField F L a b := by
  classical
  by_cases h : ∃ d, NeedsRoot F a b d
  · obtain ⟨d,hd⟩ := h
    obtain ⟨x,_,hN,hdeg,he⟩ := comparison_of_root F hd
    exact ⟨IntermediateField.adjoin F {x},hN,hdeg,he⟩
  · have he := comparison_of_no_root F h
    let L : IntermediateField F (AlgebraicClosure F) := ⊥
    refine ⟨L,NumberField.of_module_finite F L,?_,?_⟩
    · simp [L,IntermediateField.finrank_bot]
    · constructor
      · intro δ hδ
        obtain ⟨x,hx⟩ := he.1 δ hδ
        exact ⟨algebraMap F L x,by rw [← map_mul,← hx,map_intCast]⟩
      · intro δ hδ hne d hd hlo
        obtain ⟨x,hx⟩ := he.2 δ hδ hne d hd hlo
        exact ⟨algebraMap F L x,by rw [← map_mul,← hx,map_intCast]⟩

/-- Over every number field the uniform comparison holds after at
most a quadratic extension on the binomial side alone. -/
theorem comparison_at_most_quadratic
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    ∃ L : IntermediateField F (AlgebraicClosure F), NumberField L ∧
      Module.finrank F L ≤ 2 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ u, Reciprocal.Admissible C u →
        rate (excess F L a b u) x < ε := by
  obtain ⟨L,hL,hdeg,he⟩ := exists_comparison_extension F a b
  let : NumberField L := hL
  exact ⟨L,hL,hdeg,comparison F L he ha hb hC⟩

end TaylorGalois.Extremal
