import TaylorGalois.AutomaticRationalCertificate
import TaylorGalois.AutomaticMixing
import TaylorGalois.AutomaticEndpointRational

/-!
# Certified limits of automatic output frequencies

These results replace the earlier assumed limiting matrix by finite exact
rational certificates.  A second theorem constructs a limit without a
projection certificate when a block power has a common positive column.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

/-- The matrix criterion with its limiting matrix supplied by an exact
finite rational certificate, rather than a convergence hypothesis. -/
theorem projection_certificate_criterion (hq : 1 < q)
    {d : ℕ} {L : Matrix σ σ ℚ} {r : ℚ}
    (h : ProjectionCertificate D.transitionQ d L r) {t : ℝ} :
    Tendsto (mean D.stream) atTop (𝓝 t) ↔
      ∀ i, (realMatrix L *ᵥ D.output) i = t := by
  have hk : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h.1) tendsto_id
  apply D.matrix_limit_criterion hq hk
  intro i j
  have he : realMatrix D.transitionQ = D.transition := D.transitionQ_cast
  simpa only [he, realMatrix_apply] using h.tendsto i j

theorem rational_output_column (L : Matrix σ σ ℚ) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) (i : σ) :
    (realMatrix L *ᵥ D.output) i = ((L *ᵥ v) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct, realMatrix_apply, hv, Rat.cast_sum, Rat.cast_mul]

/-- The frequency limit is the indicated rational number exactly when all
certified limiting output rows equal that rational number. -/
theorem rational_projection_criterion (hq : 1 < q)
    {d : ℕ} {L : Matrix σ σ ℚ} {r : ℚ}
    (h : ProjectionCertificate D.transitionQ d L r) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) (t : ℚ) :
    Tendsto (mean D.stream) atTop (𝓝 (t : ℝ)) ↔ ∀ i, (L *ᵥ v) i = t := by
  rw [D.projection_certificate_criterion hq h]
  simp only [D.rational_output_column L v hv, Rat.cast_inj]

/-- Once the rational power-limit certificate has been checked, convergence
itself is a finite equality test on rational output columns. -/
theorem converges_iff_rational_columns (hq : 1 < q)
    {d : ℕ} {L : Matrix σ σ ℚ} {r : ℚ}
    (h : ProjectionCertificate D.transitionQ d L r) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    (∃ t : ℝ, Tendsto (mean D.stream) atTop (𝓝 t)) ↔
      ∀ i, (L *ᵥ v) i = (L *ᵥ v) (D.read 0) := by
  constructor
  · rintro ⟨t, ht⟩
    have hc := (D.projection_certificate_criterion hq h).mp ht
    intro i
    apply Rat.cast_injective (α := ℝ)
    rw [← D.rational_output_column L v hv i,
      ← D.rational_output_column L v hv (D.read 0), hc i, hc (D.read 0)]
  · intro hc
    exact ⟨_, (D.rational_projection_criterion hq h v hv _).mpr hc⟩

/-- Any existing limit in the certified case is rational, with its exact
value provided by one rational matrix-vector product. -/
theorem limit_eq_rational_column (hq : 1 < q)
    {d : ℕ} {L : Matrix σ σ ℚ} {r : ℚ}
    (h : ProjectionCertificate D.transitionQ d L r) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) {t : ℝ}
    (ht : Tendsto (mean D.stream) atTop (𝓝 t)) :
    t = ((L *ᵥ v) (D.read 0) : ℝ) := by
  have hc := (D.projection_certificate_criterion hq h).mp ht (D.read 0)
  rw [D.rational_output_column L v hv] at hc
  exact hc.symm

/-- A concrete positive-column condition on a block power proves convergence
of the automatic output mean, constructing the needed stationary row. -/
theorem mean_converges_of_common_column (hq : 1 < q)
    {d : ℕ} (hd : 0 < d) (j₀ : σ) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ i, δ ≤ (D.transition ^ d) i j₀) :
    ∃ π : σ → ℝ, (∀ j, 0 ≤ π j) ∧ (∑ j, π j = 1) ∧
      Tendsto (mean D.stream) atTop (𝓝 (∑ j, π j * D.output j)) := by
  obtain ⟨π, hnonneg, hmass, _, hlim⟩ :=
    exists_limit_of_common_column ((D.transition_stochastic (by omega)).pow d) j₀ hδ hcol
  refine ⟨π, hnonneg, hmass, ?_⟩
  have hk : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
  apply (D.matrix_limit_criterion hq hk (fun _ j => π j) ?_).mpr
  · intro i
    rfl
  · intro i j
    simpa only [pow_mul] using hlim i j

end TaylorGalois.Frequency.DigitSystem
