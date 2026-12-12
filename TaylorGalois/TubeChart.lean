import TaylorGalois.TubeGrid

/-!
# Compact radial parametrization of the fundamental cone

The radial variable in the usual logarithmic coordinates runs to minus
infinity. Replacing it by its exponential gives a compact cube and a smooth
parametrization even at the apex. Points on the frontier can come only
from faces of this cube.
-/

namespace TaylorGalois.Tube
open Set Metric MeasureTheory NumberField InfinitePlace mixedEmbedding
  fundamentalCone NumberField.Units dirichletUnitTheorem
open scoped NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def chart (u : realSpace K) : realSpace K :=
  u w₀ • expMapBasis (fun i => if i = w₀ then 0 else u i)

theorem smooth_chart : ContDiff ℝ 1 (chart (K := K)) := by
  let g : realSpace K → realSpace K := fun u i => if i = w₀ then 0 else u i
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_pi.mpr (fun i => ?_)
    by_cases h : i = w₀
    · simp only [g, h, if_true]
      exact contDiff_const
    · simp only [g, h, if_false]
      exact contDiff_apply ℝ ℝ i
  have he : ContDiff ℝ 1 (fun x : realSpace K => expMapBasis x) := by
    apply contDiff_pi.mpr
    intro w
    simp_rw [expMapBasis_apply,expMap_apply]
    have h := (completeBasis K).equivFun.symm.toContinuousLinearEquiv.contDiff (n := 1)
    exact (contDiff_const.mul ((contDiff_apply ℝ ℝ w).comp h)).exp
  exact (contDiff_apply ℝ ℝ w₀).smul (he.comp hg)

theorem chart_lipschitz :
    ∃ L : ℝ≥0, LipschitzOnWith L (chart (K := K)) (Icc 0 1) :=
  smooth_chart.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

theorem faces {x : mixedSpace K} (hx : x ∈ frontier (normLeOne K)) :
    normAtAllPlaces x ∈ chart '' shell (InfinitePlace K) := by
  obtain ⟨hc,ho⟩ := hx
  have he : normAtAllPlaces x ∈ compactSet K := closure_normLeOne_subset K hc
  rw [compactSet_eq_union] at he
  rcases he with ⟨y,hy,hy'⟩|hz
  · rw [closure_paramSet, mem_univ_pi] at hy
    let u := fun i : InfinitePlace K => if i = w₀ then Real.exp (y w₀) else y i
    have hi (i : InfinitePlace K) : 0 ≤ u i ∧ u i ≤ 1 := by
      by_cases h : i = w₀
      · simp only [u, h, if_true]
        exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by simpa using hy w₀)⟩
      · simpa [u,h] using hy i
    refine ⟨u, ⟨⟨fun i => (hi i).1,fun i => (hi i).2⟩,?_⟩,?_⟩
    · by_contra! h
      apply ho
      refine subset_interior_normLeOne K (show normAtAllPlaces x ∈
        expMapBasis '' interior (paramSet K) from ⟨y,?_,hy'⟩)
      rw [interior_paramSet, mem_univ_pi]
      intro i
      obtain ⟨h₁,h₂⟩ := hi i
      have h₃ := lt_of_le_of_ne h₁ (h i).1.symm
      have h₄ := lt_of_le_of_ne h₂ (h i).2
      split
      · rename_i he'
        subst i
        simpa [u,Real.exp_lt_one_iff] using h₄
      · rename_i he'
        simpa [u,he'] using And.intro h₃ h₄
    · rw [← hy',expMapBasis_apply'' y,chart,show u w₀ = Real.exp (y w₀) by simp [u]]
      congr 2
      funext i
      by_cases hi : i = w₀ <;> simp [hi,u]
  · rw [show normAtAllPlaces x = 0 from hz]
    exact ⟨0,⟨⟨le_rfl,zero_le_one⟩,w₀,Or.inl rfl⟩,by simp [chart]⟩

theorem dist_normAtAllPlaces (x y : mixedSpace K) :
    dist (normAtAllPlaces x) (normAtAllPlaces y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun w => ?_
  rw [normAtAllPlaces_apply,normAtAllPlaces_apply,Prod.dist_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [normAtPlace_apply_of_isReal hw,normAtPlace_apply_of_isReal hw]
    refine (dist_norm_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)
  · rw [normAtPlace_apply_of_isComplex hw,normAtPlace_apply_of_isComplex hw]
    refine (dist_norm_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist _ _ _).trans (le_max_right _ _)

end
end TaylorGalois.Tube
