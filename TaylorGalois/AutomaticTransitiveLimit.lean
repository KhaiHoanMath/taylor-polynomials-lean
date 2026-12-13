import TaylorGalois.AutomaticTransitive
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence of stochastic powers with transitive positive support

The strict contraction on coboundaries is uniform by compactness of the
unit sphere in their finite-dimensional image.  Successive differences
of matrix powers are therefore summable geometric sequences.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem exists_coboundary_contraction {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (htr : TransitiveSupport M) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ h : σ → ℝ,
      ‖M *ᵥ ((1 - M) *ᵥ h)‖ ≤ r * ‖(1 - M) *ᵥ h‖ := by
  let E : Submodule ℝ (σ → ℝ) := LinearMap.range (Matrix.mulVecLin (1 - M))
  let S : Set (σ → ℝ) := (E : Set (σ → ℝ)) ∩ Metric.sphere 0 1
  let f : (σ → ℝ) → ℝ := fun v => ‖M *ᵥ v‖
  have hcompact : IsCompact S :=
    (isCompact_sphere (0 : σ → ℝ) 1).inter_left E.closed_of_finiteDimensional
  have hcontinuous : Continuous f := (Matrix.mulVecLin M).continuous_of_finiteDimensional.norm
  have hnormalize (v : σ → ℝ) (hv : v ∈ E) (hv' : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨E.smul_mem _ hv, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀, hmax⟩ := hcompact.exists_isMaxOn hS hcontinuous.continuousOn
    have hv₀norm : ‖v₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv₀.2
    have hv₀ne : v₀ ≠ 0 := by intro hz; simp [hz] at hv₀norm
    obtain ⟨h₀, hh₀⟩ := hv₀.1
    have hr : f v₀ < 1 := by
      simpa only [f, hv₀norm] using norm_mulVec_lt_on_coboundary hM htr hh₀ hv₀ne
    refine ⟨f v₀, norm_nonneg _, hr, ?_⟩
    intro h
    let v := (1 - M) *ᵥ h
    by_cases hv : v = 0
    · change ‖M *ᵥ v‖ ≤ f v₀ * ‖v‖
      simp [hv]
    have hvE : v ∈ E := ⟨h, rfl⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hb := hmax (hnormalize v hvE hv)
    change ‖M *ᵥ (‖v‖⁻¹ • v)‖ ≤ f v₀ at hb
    rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul] at hb
    exact (div_le_iff₀ hn).mp hb
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro h
    have hv : (1 - M) *ᵥ h = 0 := by
      by_contra hn
      exact hS ⟨_, hnormalize _ ⟨h, rfl⟩ hn⟩
    simp [hv]

theorem pow_mulVec_coboundary_comm (M : Matrix σ σ ℝ) (h : σ → ℝ) (n : ℕ) :
    M ^ n *ᵥ ((1 - M) *ᵥ h) = (1 - M) *ᵥ (M ^ n *ᵥ h) := by
  rw [pow_mulVec_coboundary, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, ← pow_succ']

/-- The uniform contraction iterates on the invariant coboundary image. -/
theorem coboundary_geometric_bound {M : Matrix σ σ ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ h : σ → ℝ, ‖M *ᵥ ((1 - M) *ᵥ h)‖ ≤ r * ‖(1 - M) *ᵥ h‖)
    (h : σ → ℝ) (n : ℕ) :
    ‖M ^ n *ᵥ ((1 - M) *ᵥ h)‖ ≤ r ^ n * ‖(1 - M) *ᵥ h‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hc' := hc (M ^ n *ᵥ h)
    rw [← pow_mulVec_coboundary_comm] at hc'
    calc
      _ ≤ r * ‖M ^ n *ᵥ ((1 - M) *ᵥ h)‖ := hc'
      _ ≤ r * (r ^ n * ‖(1 - M) *ᵥ h‖) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (n+1) * ‖(1 - M) *ᵥ h‖ := by ring

/-- Every stochastic matrix with transitive positive support has a limit
of its powers, including reducible matrices and several recurrent classes. -/
theorem exists_limit_of_transitive_support {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (htr : TransitiveSupport M) :
    ∃ L : Matrix σ σ ℝ, ∀ i j,
      Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (L i j)) := by
  obtain ⟨r, hr, hr', hc⟩ := exists_coboundary_contraction hM htr
  have he (i j : σ) : ∃ l : ℝ, Tendsto (fun n => (M ^ n) i j) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric r ‖(1 - M) *ᵥ Pi.single j 1‖ hr'
    intro n
    have hb := (norm_le_pi_norm (M ^ n *ᵥ ((1 - M) *ᵥ Pi.single j 1)) i).trans
      (coboundary_geometric_bound hr hc (Pi.single j 1) n)
    rw [pow_mulVec_coboundary, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hb
    simpa only [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply, Matrix.col_apply,
      mul_comm] using hb
  choose L hL using he
  exact ⟨L, hL⟩

end TaylorGalois.Automatic
