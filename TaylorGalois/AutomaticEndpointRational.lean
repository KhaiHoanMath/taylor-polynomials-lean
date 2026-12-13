import TaylorGalois.AutomaticEndpoint

/-!
# Rational endpoint certificates for every finite digit system

Both endpoint tests reduce exactly to rational linear equations. These
statements apply to all reachable digit systems, with no mixing or
convergence certificate supplied as a hypothesis.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {ι κ : Type*} [Fintype κ]

/-- A rational linear system has a rational solution if and only if its
scalar extension to the reals has a solution. -/
theorem rational_mulVec_solvable_iff (A : Matrix ι κ ℚ) (b : ι → ℚ) :
    (∃ x : κ → ℝ, A.map (Rat.castHom ℝ) *ᵥ x = fun i => (b i : ℝ)) ↔
      ∃ x : κ → ℚ, A *ᵥ x = b := by
  constructor
  · rintro ⟨x, hx⟩
    let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective f))
    have hgq (q : ℚ) : g (q : ℝ) = q := DFunLike.congr_fun hg q
    refine ⟨fun i => g (x i), ?_⟩
    funext i
    have he := congrArg g (congrFun hx i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at he ⊢
    rw [map_sum, hgq] at he
    calc
      (∑ j, A i j * g (x j)) = ∑ j, g ((A i j : ℝ) * x j) := by
        apply sum_congr rfl
        intro j _
        exact (g.map_smul (A i j) (x j)).symm
      _ = b i := he
  · rintro ⟨x, hx⟩
    refine ⟨fun i => (x i : ℝ), ?_⟩
    funext i
    have := congrArg (fun q : ℚ => (q : ℝ)) (congrFun hx i)
    simpa [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] using this

end TaylorGalois.Automatic

namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

/-- The transition matrix has rational entries by construction. -/
def transitionQ : Matrix σ σ ℚ :=
  fun i j => (q : ℚ)⁻¹ * ∑ d ∈ range q, if D.step i d = j then 1 else 0

theorem transitionQ_cast : D.transitionQ.map (Rat.castHom ℝ) = D.transition := by
  ext i j
  simp [transitionQ, transition, mean, Rat.cast_sum]

theorem transition_stochastic (hq : 0 < q) : Stochastic D.transition := by
  constructor
  · intro i j
    change 0 ≤ (q : ℝ)⁻¹ * ∑ d ∈ range q, if D.step i d = j then 1 else 0
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun d _ => by split_ifs <;> norm_num
  · intro i
    have he := D.transition_apply (fun _ => 1) i
    simpa [Matrix.mulVec, dotProduct, mean_const _ hq] using he

/-- The zero-frequency test for an arbitrary bounded finite digit output. -/
theorem mean_zero_iff_coboundary (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 0) ↔
      ∃ h : σ → ℝ, (1 - D.transition) *ᵥ h = D.output := by
  rw [D.matrix_criterion hq tendsto_id]
  exact tendsto_zero_iff_coboundary (D.transition_stochastic (by omega))
    (fun i => (D.bounded i).1)

/-- Complement the output while retaining the same finite state system. -/
def complement : DigitSystem q σ where
  read := D.read
  step := D.step
  output i := 1 - D.output i
  reachable := D.reachable
  append := D.append
  bounded i := by
    obtain ⟨hl, hu⟩ := D.bounded i
    constructor <;> linarith

theorem complement_transition : D.complement.transition = D.transition := rfl

theorem complement_mean {n : ℕ} (hn : 0 < n) :
    mean D.complement.stream n = 1 - mean D.stream n := by
  change mean (fun i => 1 - D.stream i) n = _
  rw [mean_sub, mean_const _ hn]

theorem mean_one_iff_coboundary (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 1) ↔
      ∃ h : σ → ℝ, (1 - D.transition) *ᵥ h = fun i => 1 - D.output i := by
  have hc : Tendsto (mean D.stream) atTop (𝓝 1) ↔
      Tendsto (mean D.complement.stream) atTop (𝓝 0) := by
    constructor
    · intro h
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rw [sub_self] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (D.complement_mean hn).symm
    · intro h
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rw [sub_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [D.complement_mean hn, sub_sub_cancel]
  rw [hc, D.complement.mean_zero_iff_coboundary hq]
  rfl

/-- Rational linear-system characterization of zero density. -/
theorem mean_zero_iff_rational_coboundary (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    Tendsto (mean D.stream) atTop (𝓝 0) ↔
      ∃ h : σ → ℚ, (1 - D.transitionQ) *ᵥ h = v := by
  rw [D.mean_zero_iff_coboundary hq]
  have he : (1 - D.transitionQ).map (Rat.castHom ℝ) = 1 - D.transition := by
    rw [Matrix.map_sub, Matrix.map_one, D.transitionQ_cast] <;> simp
  have ho : D.output = fun i => (v i : ℝ) := funext hv
  rw [ho, ← he]
  exact rational_mulVec_solvable_iff _ _

/-- Rational linear-system characterization of density one. -/
theorem mean_one_iff_rational_coboundary (hq : 1 < q) (v : σ → ℚ)
    (hv : ∀ i, D.output i = (v i : ℝ)) :
    Tendsto (mean D.stream) atTop (𝓝 1) ↔
      ∃ h : σ → ℚ, (1 - D.transitionQ) *ᵥ h = fun i => 1 - v i := by
  rw [D.mean_one_iff_coboundary hq]
  have he : (1 - D.transitionQ).map (Rat.castHom ℝ) = 1 - D.transition := by
    rw [Matrix.map_sub, Matrix.map_one, D.transitionQ_cast] <;> simp
  have ho : (fun i => 1 - D.output i) = fun i => ((1 - v i : ℚ) : ℝ) := by
    funext i
    simp [hv i]
  rw [ho, ← he]
  exact rational_mulVec_solvable_iff _ _

end TaylorGalois.Frequency.DigitSystem
