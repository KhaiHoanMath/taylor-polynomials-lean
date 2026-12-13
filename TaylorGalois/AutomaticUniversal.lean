import TaylorGalois.AutomaticPeriodicLimit
import TaylorGalois.AutomaticDigitLimits

/-!
# Unconditional rational matrix criteria for automatic frequencies

The finite-state stochastic theorem constructs a rational periodic limiting
projection for every digit system.  No convergence certificate is assumed.
The entire frequency criterion is therefore reduced to a finite exact
rational matrix-vector calculation.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

/-- Every digit transition matrix admits a finite exact periodic projection
certificate.  The positive period is constructed, rather than prescribed. -/
theorem exists_rational_projection (hq : 0 < q) :
    ∃ c : ℕ × Matrix σ σ ℚ, ProjectionCertificate D.transitionQ c.1 c.2 (1/2) := by
  apply exists_projection_certificate
  have he : realMatrix D.transitionQ = D.transition := D.transitionQ_cast
  rw [he]
  exact D.transition_stochastic hq

/-- Full automatic frequency criterion with a constructed rational limiting
matrix and geometric convergence on a positive power subsequence. -/
theorem automatic_frequency_criterion (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    ∃ d : ℕ, 0 < d ∧ ∃ L : Matrix σ σ ℚ,
      (∀ i j, Tendsto (fun n => (D.transition ^ (d*n)) i j) atTop (𝓝 (L i j : ℝ))) ∧
      (∀ t : ℚ, Tendsto (mean D.stream) atTop (𝓝 (t : ℝ)) ↔ ∀ i, (L *ᵥ v) i = t) ∧
      ((∃ t : ℝ, Tendsto (mean D.stream) atTop (𝓝 t)) ↔
        ∀ i, (L *ᵥ v) i = (L *ᵥ v) (D.read 0)) := by
  obtain ⟨⟨d, L⟩, hc⟩ := D.exists_rational_projection (by omega)
  refine ⟨d, hc.1, L, ?_, ?_, ?_⟩
  · intro i j
    have he : realMatrix D.transitionQ = D.transition := D.transitionQ_cast
    simpa only [he] using hc.tendsto i j
  · exact D.rational_projection_criterion hq hc v hv
  · exact D.converges_iff_rational_columns hq hc v hv

/-- An existing frequency of a finite digit system with rational output
must be rational, without assumptions about irreducibility or aperiodicity. -/
theorem frequency_limit_rational (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) {t : ℝ}
    (ht : Tendsto (mean D.stream) atTop (𝓝 t)) : ∃ r : ℚ, t = (r : ℝ) := by
  obtain ⟨⟨d, L⟩, hc⟩ := D.exists_rational_projection (by omega)
  exact ⟨(L *ᵥ v) (D.read 0), D.limit_eq_rational_column hq hc v hv ht⟩

end TaylorGalois.Frequency.DigitSystem
