import TaylorGalois.AutomaticAperiodicLimit
import TaylorGalois.AutomaticShortPaths
import TaylorGalois.AutomaticDigitGraph

/-!
# The manuscript's canonical period for automatic frequencies

For `s` states, the powers at indices `lcm(1,...,s) * n` converge. Their
limit is rational for rational transition matrices. The automatic mean
criterion therefore holds with exactly the period specified in the paper,
and the endpoint criterion is expressed by the digit transition graph.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The least common multiple of the integers up to the state count is a
valid power-limit period for every finite stochastic matrix. -/
theorem exists_canonical_power_limit {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∃ L : Matrix σ σ ℝ, PowerLimit (P ^ canonicalPeriod σ) L := by
  apply exists_powerLimit_of_recurrent_diagonal (hP.pow _)
  intro i hi
  exact canonicalPeriod_recurrent_diagonal hP hi

/-- Rationality for the limiting matrix at the specified canonical period. -/
theorem exists_rational_canonical_power_limit (P : Matrix σ σ ℚ)
    (hP : Stochastic (realMatrix P)) :
    ∃ L : Matrix σ σ ℚ,
      PowerLimit (realMatrix (P ^ canonicalPeriod σ)) (realMatrix L) := by
  obtain ⟨L, hL⟩ := exists_canonical_power_limit hP
  have hL' : PowerLimit (realMatrix (P ^ canonicalPeriod σ)) L := by
    simpa only [map_pow] using hL
  obtain ⟨G, hG⟩ := hL'.rational
  exact ⟨G, hG.symm ▸ hL'⟩

end TaylorGalois.Automatic

namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

theorem exists_canonical_rational_limit (hq : 0 < q) :
    ∃ L : Matrix σ σ ℚ, ∀ i j,
      Tendsto (fun n => (D.transition ^ (canonicalPeriod σ * n)) i j)
        atTop (𝓝 (L i j : ℝ)) := by
  have he : realMatrix D.transitionQ = D.transition := D.transitionQ_cast
  obtain ⟨L, hL⟩ := exists_rational_canonical_power_limit D.transitionQ
    (he.symm ▸ D.transition_stochastic hq)
  refine ⟨L, fun i j => ?_⟩
  simpa only [map_pow, he, ← pow_mul, realMatrix_apply] using hL i j

/-- The full finite-state frequency criterion with the paper's exact
least-common-multiple period and a constructed rational limiting matrix. -/
theorem automatic_frequency_criterion_canonical (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    ∃ L : Matrix σ σ ℚ,
      (∀ i j, Tendsto (fun n => (D.transition ^ (canonicalPeriod σ * n)) i j)
        atTop (𝓝 (L i j : ℝ))) ∧
      (∀ t : ℝ, Tendsto (mean D.stream) atTop (𝓝 t) ↔
        ∀ i, ((L *ᵥ v) i : ℝ) = t) ∧
      ((∃ t : ℝ, Tendsto (mean D.stream) atTop (𝓝 t)) ↔
        ∀ i, (L *ᵥ v) i = (L *ᵥ v) (D.read 0)) := by
  obtain ⟨L, hL⟩ := D.exists_canonical_rational_limit (by omega)
  have hcofinal : Tendsto (fun n : ℕ => canonicalPeriod σ * n) atTop atTop :=
    tendsto_id.const_mul_atTop' canonicalPeriod_pos
  have hcast (i : σ) : (realMatrix L *ᵥ D.output) i = ((L *ᵥ v) i : ℝ) := by
    simp [Matrix.mulVec, dotProduct, realMatrix_apply, hv, Rat.cast_sum, Rat.cast_mul]
  have hcrit (t : ℝ) : Tendsto (mean D.stream) atTop (𝓝 t) ↔
      ∀ i, ((L *ᵥ v) i : ℝ) = t := by
    rw [D.matrix_limit_criterion hq hcofinal (realMatrix L) hL]
    simp only [hcast]
  refine ⟨L, hL, hcrit, ?_⟩
  constructor
  · rintro ⟨t, ht⟩ i
    have hh := (hcrit t).mp ht
    apply Rat.cast_injective (α := ℝ)
    exact (hh i).trans (hh (D.read 0)).symm
  · intro hh
    refine ⟨((L *ᵥ v) (D.read 0) : ℝ), (hcrit _).mpr ?_⟩
    intro i
    exact congrArg (fun r : ℚ => (r : ℝ)) (hh i)

/-- One endpoint packages the canonical-period limit, the general
convergence criterion, and both recurrent-state graph endpoint tests. -/
theorem manuscript_automatic (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    (∃ L : Matrix σ σ ℚ,
      (∀ i j, Tendsto (fun n => (D.transition ^ (canonicalPeriod σ * n)) i j)
        atTop (𝓝 (L i j : ℝ))) ∧
      (∀ t : ℝ, Tendsto (mean D.stream) atTop (𝓝 t) ↔
        ∀ i, ((L *ᵥ v) i : ℝ) = t)) ∧
    (Tendsto (mean D.stream) atTop (𝓝 0) ↔
      ∀ i, D.GraphRecurrent i → D.output i = 0) ∧
    (Tendsto (mean D.stream) atTop (𝓝 1) ↔
      ∀ i, D.GraphRecurrent i → D.output i = 1) := by
  obtain ⟨L, hL, hc, _⟩ := D.automatic_frequency_criterion_canonical hq v hv
  exact ⟨⟨L, hL, hc⟩, D.mean_zero_iff_graph_recurrent hq, D.mean_one_iff_graph_recurrent hq⟩

end TaylorGalois.Frequency.DigitSystem
