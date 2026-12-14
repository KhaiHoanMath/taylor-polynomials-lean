import TaylorGalois.FactorialShiftSquareDiscriminantDensity
import TaylorGalois.FactorialShiftGaloisThreeQuarters

/-!
# Full symmetric frequency for every positive factorial shift

Every fixed positive shift of the exponential coefficients has rational
Galois frequency triple `(1,0,0)`. The even-shift proof combines the
square-discriminant density theorem in degree zero modulo four with
the existing irreducibility and alternating-containment theorems.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

theorem shifted_nonsymmetric_frequency_zero_of_even {s : ℕ}
    (hs : 0 < s) (hseven : Even s) :
    Tendsto (freq {n | ¬Means.symmetric (shiftedExpSection s n)}) atTop (𝓝 0) := by
  let R : Set ℕ := {n | ¬Irreducible (shiftedExpSection s n)}
  let D : Set ℕ := {n | n%4=0 ∧ IsSquare (shiftedExpSection s n).discr}
  apply DensityTools.frequency_zero_of_eventually_subset (T := R ∪ D) ?_
    (DensityTools.frequency_union_zero (shifted_reducible_frequency_zero s)
      (shifted_square_discriminant_zero_four_frequency_zero hs hseven))
  filter_upwards [shifted_eventually_symmetric_of_nonzero_mod_four hs,
    shifted_eventually_alternating_of_irreducible hs,eventually_ge_atTop 8]
    with n hsym halt hn8 hbad
  by_cases hi : Irreducible (shiftedExpSection s n)
  · right
    have hzero : n%4=0 := by
      by_contra hnonzero
      exact hbad (hsym hnonzero hi)
    refine ⟨hzero,?_⟩
    by_contra hD
    let f := shiftedExpSection s n
    have hd : f.natDegree=n := sectionPoly_degree_of_top (by norm_num)
    let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
      ⟨SplittingField.splits f⟩
    exact hbad ⟨hi.separable,
      (Sign.galois_image_of_alternating_containment (E := f.SplittingField)
        f hi.separable (by omega) (halt hi)).2 hD⟩
  · exact Or.inl hi

/-- The exceptional nonsymmetric degrees have density zero for every
fixed positive factorial shift. -/
theorem shifted_nonsymmetric_frequency_zero {s : ℕ} (hs : 0 < s) :
    Tendsto (freq {n | ¬Means.symmetric (shiftedExpSection s n)}) atTop (𝓝 0) := by
  rcases Nat.even_or_odd s with heven | hodd
  · exact shifted_nonsymmetric_frequency_zero_of_even hs heven
  · exact shifted_nonsymmetric_frequency_zero_of_odd hodd

/-- Full symmetric Galois group in a density-one set of degrees, for
every fixed positive shift of the factorial denominator. -/
theorem shifted_symmetric_frequency_one {s : ℕ} (hs : 0 < s) :
    Tendsto (freq (Means.S (shiftedExpSection s))) atTop (𝓝 1) :=
  DensityTools.frequency_one_of_complement_zero (shifted_nonsymmetric_frequency_zero hs)

theorem shifted_alternating_frequency_zero {s : ℕ} (hs : 0 < s) :
    Tendsto (freq (Means.A (shiftedExpSection s))) atTop (𝓝 0) := by
  apply DensityTools.frequency_zero_of_eventually_subset
    (T := {n | ¬Means.symmetric (shiftedExpSection s n)}) ?_
    (shifted_nonsymmetric_frequency_zero hs)
  filter_upwards [eventually_ge_atTop 8] with n hn ha hsym
  have hd : (shiftedExpSection s n).natDegree=n :=
    sectionPoly_degree_of_top (by norm_num)
  have H := Means.labels (shiftedExpSection s n) (by omega)
  exact (H.1.mp hsym).2 (H.2.mp ha).2

/-- The complete rational Galois-group frequency triple for every
fixed positive shift, including all positive even shifts. -/
theorem shifted_symmetric_frequencies {s : ℕ} (hs : 0 < s) :
    Tendsto (triple (Means.S (shiftedExpSection s))
      (Means.A (shiftedExpSection s)) (Means.O (shiftedExpSection s)))
      atTop (𝓝 (1,0,0)) :=
  (shifted_symmetric_frequency_one hs).prodMk_nhds
    ((shifted_alternating_frequency_zero hs).prodMk_nhds
      (shifted_other_frequency_zero hs))

end TaylorGalois.Mittag
