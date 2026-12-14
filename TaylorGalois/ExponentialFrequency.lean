import TaylorGalois.ExponentialField
import TaylorGalois.ExponentialResidues

/-!
# The three exponential-section frequencies over a number field

There are no unspecified arithmetic or convergence inputs here. A finite
ramification cutoff gives the exact periodic labels, and the density theorem
counts their residue classes. The order of the limiting triple is symmetric,
alternating, other, with the manuscript's convention of starting at degree three.
-/

noncomputable section
namespace TaylorGalois.Exponential
open Filter Topology Frequency
open scoped Classical

variable (F : Type*) [Field F] [NumberField F]

theorem witness_density_one :
    Tendsto (proportion (Means.B (sectionPoly F))) atTop (𝓝 1) := by
  apply proportion_tendsto_of_eventually_iff (D := Set.univ) ?_ proportion_univ_tendsto
  filter_upwards [eventually_ge_atTop (fieldBound F)] with n hn
  simp [Means.B, order_witness F hn]

theorem square_witness_density :
    Tendsto (proportion (Means.B (sectionPoly F) ∩ Means.D (sectionPoly F)))
      atTop (𝓝 (alternatingDensity F)) := by
  apply proportion_tendsto_of_eventually_iff
    (D := alternatingDegrees F) ?_ (alternatingDegrees_density F)
  filter_upwards [eventually_ge_atTop (fieldBound F)] with n hn
  change (Means.witness (sectionPoly F n) ∧ IsSquare (sectionPoly F n).discr) ↔
    n ∈ alternatingDegrees F
  simp only [order_witness F hn, true_and, mem_alternatingDegrees,
    discriminant_square_iff F hn]

/-- All three limiting frequencies for every number field. -/
theorem frequencies :
    Tendsto (triple (Means.S (sectionPoly F)) (Means.A (sectionPoly F))
      (Means.O (sectionPoly F))) atTop
      (𝓝 (1-alternatingDensity F, alternatingDensity F, 0)) := by
  have hd : ∀ᶠ n in atTop, 8 ≤ (sectionPoly F n).natDegree := by
    filter_upwards [eventually_ge_atTop 8] with n hn
    simpa using hn
  simpa only [sub_self] using Means.limits (sectionPoly F) hd
    (witness_density_one F) (square_witness_density F)

/-- If the field contains a square root of minus one, the two groups each have density one half. -/
theorem frequencies_of_square_neg_one (hs : IsSquare (-1 : F)) :
    Tendsto (triple (Means.S (sectionPoly F)) (Means.A (sectionPoly F))
      (Means.O (sectionPoly F))) atTop (𝓝 (1/2, 1/2, 0)) := by
  have h := frequencies F
  norm_num [alternatingDensity, hs] at h
  exact h

/-- Otherwise the symmetric and alternating densities are three quarters and one quarter. -/
theorem frequencies_of_nonsquare_neg_one (hs : ¬ IsSquare (-1 : F)) :
    Tendsto (triple (Means.S (sectionPoly F)) (Means.A (sectionPoly F))
      (Means.O (sectionPoly F))) atTop (𝓝 (3/4, 1/4, 0)) := by
  have h := frequencies F
  norm_num [alternatingDensity, hs] at h
  exact h

theorem other_frequency_zero :
    Tendsto (freq (Means.O (sectionPoly F))) atTop (𝓝 0) :=
  (frequencies F).snd_nhds.snd_nhds

/-- The rational exponential sections have frequencies `(3/4,1/4,0)`. -/
theorem frequencies_rational :
    Tendsto (triple (Means.S sectionQ) (Means.A sectionQ) (Means.O sectionQ))
      atTop (𝓝 (3/4,1/4,0)) := by
  have hs : ¬ IsSquare (-1 : ℚ) := by
    rintro ⟨q,hq⟩
    nlinarith [sq_nonneg q]
  have he : sectionPoly ℚ = sectionQ := by
    funext n
    ext j
    simp only [sectionPoly_coeff, sectionQ_coeff]
  simpa only [he] using frequencies_of_nonsquare_neg_one ℚ hs

/-- The exponential family is eventually irreducible over every number field,
with the complete field-dependent frequency formula. -/
theorem manuscript_exponential :
    (∀ᶠ n in atTop, Irreducible (sectionPoly F n)) ∧
    Tendsto (triple (Means.S (sectionPoly F)) (Means.A (sectionPoly F))
      (Means.O (sectionPoly F))) atTop
      (𝓝 (if IsSquare (-1 : F) then (1/2,1/2,0) else (3/4,1/4,0))) := by
  constructor
  · filter_upwards [eventually_ge_atTop (fieldBound F)] with n hn
    exact (order_witness F hn).1
  · by_cases h : IsSquare (-1 : F)
    · simpa only [if_pos h] using frequencies_of_square_neg_one F h
    · simpa only [if_neg h] using frequencies_of_nonsquare_neg_one F h

end TaylorGalois.Exponential
