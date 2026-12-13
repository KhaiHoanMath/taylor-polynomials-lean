import TaylorGalois.AutomaticMixing
import TaylorGalois.AutomaticRationalCertificate
import TaylorGalois.AutomaticEndpointRational

/-!
# Rationality of the constructed stochastic limit

Rational linear equations admit rational solutions whenever they admit
real solutions.  A common-column mixing bound makes the stationary row
of mass one unique, so the limit constructed in `AutomaticMixing` is
rational.  Positivity is deduced from the limit rather than imposed on
the rational linear-system solver.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- If all matrix rows have a common limit, a stationary row of mass one
is uniquely determined, even without a nonnegativity assumption on it. -/
theorem stationary_eq_of_limit {M : Matrix σ σ ℝ} {π ρ : σ → ℝ}
    (hlim : ∀ i j, Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (π j)))
    (hmass : ∑ i, ρ i = 1) (hstationary : ρ ᵥ* M = ρ) : ρ = π := by
  have hp (n : ℕ) : ρ ᵥ* M ^ n = ρ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstationary]
  ext j
  have ht := tendsto_finsetSum univ (fun i _ => (hlim i j).const_mul (ρ i))
  have he : (∑ i, ρ i * π j) = π j := by rw [← sum_mul, hmass, one_mul]
  have hf : (fun n => ∑ i, ρ i * (M ^ n) i j) = fun _ : ℕ => ρ j := by
    funext n
    exact congrFun (hp n) j
  rw [hf, he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Rationality of the stationary equations, including the mass constraint. -/
theorem rational_stationary_exists (P : Matrix σ σ ℚ) (π : σ → ℝ)
    (hmass : ∑ i, π i = 1) (hstationary : π ᵥ* realMatrix P = π) :
    ∃ ρ : σ → ℚ, (∑ i, ρ i = 1) ∧ ρ ᵥ* P = ρ := by
  let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective f))
  have hgq (q : ℚ) : g (q : ℝ) = q := DFunLike.congr_fun hg q
  refine ⟨fun i => g (π i), ?_, ?_⟩
  · calc
      ∑ i, g (π i) = g (∑ i, π i) := (map_sum g _ _).symm
      _ = 1 := by rw [hmass, ← Rat.cast_one, hgq]
  · ext j
    change (∑ i, g (π i) * P i j) = g (π j)
    calc
      _ = ∑ i, g ((P i j : ℝ) * π i) := by
        apply sum_congr rfl
        intro i _
        calc
          g (π i) * P i j = P i j * g (π i) := mul_comm _ _
          _ = g ((P i j : ℝ) * π i) := (g.map_smul (P i j) (π i)).symm
      _ = g (∑ i, π i * (P i j : ℝ)) := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_comm]
      _ = g (π j) := congrArg g (congrFun hstationary j)

/-- A rational matrix with a common positive column has an actual rational
limiting probability row.  No stationary row or convergence is an input. -/
theorem exists_rational_limit_of_common_column (P : Matrix σ σ ℚ)
    (hP : Stochastic (realMatrix P)) (j₀ : σ) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ i, δ ≤ realMatrix P i j₀) :
    ∃ ρ : σ → ℚ, (∀ j, 0 ≤ ρ j) ∧ (∑ j, ρ j = 1) ∧
      ρ ᵥ* P = ρ ∧
      ∀ i j, Tendsto (fun n => ((realMatrix P) ^ n) i j) atTop (𝓝 (ρ j : ℝ)) := by
  obtain ⟨π, hnonneg, hmass, hstat, hlim⟩ :=
    exists_limit_of_common_column hP j₀ hδ hcol
  obtain ⟨ρ, hρmass, hρstat⟩ := rational_stationary_exists P π hmass hstat
  have hmassR : ∑ i, (ρ i : ℝ) = 1 := by exact_mod_cast hρmass
  have hstatR : (fun i => (ρ i : ℝ)) ᵥ* realMatrix P = fun i => (ρ i : ℝ) := by
    ext j
    have he := congrFun hρstat j
    simp only [Matrix.vecMul, dotProduct] at he
    simp only [Matrix.vecMul, dotProduct, realMatrix_apply]
    exact_mod_cast he
  have he : (fun i => (ρ i : ℝ)) = π := stationary_eq_of_limit hlim hmassR hstatR
  refine ⟨ρ, ?_, hρmass, hρstat, ?_⟩
  · intro j
    have hj : (ρ j : ℝ) = π j := congrFun he j
    exact_mod_cast hj ▸ hnonneg j
  · intro i j
    rw [congrFun he j]
    exact hlim i j

end TaylorGalois.Automatic
