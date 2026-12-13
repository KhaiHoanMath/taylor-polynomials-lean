import TaylorGalois.AutomaticStochastic

/-!
# Existence of stochastic limits from a positive column

The limiting probability row is constructed from completeness of the real
numbers and the explicit geometric contraction.  It is not supplied as
part of the hypotheses.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def unitRow (i : σ) : σ → ℝ := fun j => if i = j then 1 else 0

theorem unitRow_mass (i : σ) : ∑ j, unitRow i j = 1 := by simp [unitRow]

theorem unitRow_vecMul (i : σ) (M : Matrix σ σ ℝ) : unitRow i ᵥ* M = M i := by
  ext j
  simp [unitRow, Matrix.vecMul, dotProduct]

theorem unitRow_variation (i : σ) : variation (unitRow i) = 1 := by
  simp only [variation, unitRow, abs_ite, abs_one, abs_zero]
  simp

theorem variation_sub_le (v w : σ → ℝ) : variation (v - w) ≤ variation v + variation w := by
  unfold variation
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le (v i) 0 (w i) |>.trans_eq (by simp)

theorem Stochastic.row_variation {M : Matrix σ σ ℝ} (hM : Stochastic M) (i : σ) :
    variation (M i) = 1 := by
  simp only [variation, abs_of_nonneg (hM.1 i _), hM.2]

theorem row_difference_bound {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (j₀ : σ) {δ : ℝ} (hδ : 0 ≤ δ) (hcol : ∀ i, δ ≤ M i j₀)
    (n : ℕ) (i k j : σ) : |(M ^ n) i j - (M ^ n) k j| ≤ 2 * (1 - δ) ^ n := by
  have hv : ∑ a, (unitRow i - unitRow k) a = 0 := by
    simp [sum_sub_distrib, unitRow_mass]
  have hb := variation_vecMul_pow_le hM j₀ hδ hcol hv n
  have he : (unitRow i - unitRow k) ᵥ* M ^ n = (M ^ n) i - (M ^ n) k := by
    rw [Matrix.sub_vecMul, unitRow_vecMul, unitRow_vecMul]
  rw [he] at hb
  calc
    _ ≤ variation ((M ^ n) i - (M ^ n) k) := abs_le_variation _ j
    _ ≤ (1 - δ) ^ n * variation (unitRow i - unitRow k) := hb
    _ ≤ (1 - δ) ^ n * 2 := by
      apply mul_le_mul_of_nonneg_left _
        (pow_nonneg (sub_nonneg.mpr ((hcol j₀).trans (hM.entry_le_one j₀ j₀))) _)
      simpa only [unitRow_variation, one_add_one_eq_two] using
        variation_sub_le (unitRow i) (unitRow k)
    _ = _ := mul_comm _ _

theorem row_increment_bound {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (j₀ : σ) {δ : ℝ} (hδ : 0 ≤ δ) (hcol : ∀ i, δ ≤ M i j₀)
    (n : ℕ) (i j : σ) : |(M ^ (n + 1)) i j - (M ^ n) i j| ≤ 2 * (1 - δ) ^ n := by
  have hv : ∑ a, (M i - unitRow i) a = 0 := by
    simp [sum_sub_distrib, hM.2, unitRow_mass]
  have hb := variation_vecMul_pow_le hM j₀ hδ hcol hv n
  have he : (M i - unitRow i) ᵥ* M ^ n = (M ^ (n+1)) i - (M ^ n) i := by
    rw [Matrix.sub_vecMul, unitRow_vecMul, pow_succ']
    rfl
  rw [he] at hb
  calc
    _ ≤ variation ((M ^ (n+1)) i - (M ^ n) i) := abs_le_variation _ j
    _ ≤ (1 - δ) ^ n * variation (M i - unitRow i) := hb
    _ ≤ (1 - δ) ^ n * 2 := by
      apply mul_le_mul_of_nonneg_left _
        (pow_nonneg (sub_nonneg.mpr ((hcol j₀).trans (hM.entry_le_one j₀ j₀))) _)
      simpa only [hM.row_variation, unitRow_variation, one_add_one_eq_two] using
        variation_sub_le (M i) (unitRow i)
    _ = _ := mul_comm _ _

/-- A common positive column forces all rows to converge to one stationary
probability row.  Both its existence and its stationarity are proved. -/
theorem exists_limit_of_common_column {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (j₀ : σ) {δ : ℝ} (hδ : 0 < δ) (hcol : ∀ i, δ ≤ M i j₀) :
    ∃ π : σ → ℝ, (∀ j, 0 ≤ π j) ∧ (∑ j, π j = 1) ∧
      π ᵥ* M = π ∧ ∀ i j, Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (π j)) := by
  have hr : 0 ≤ 1 - δ := sub_nonneg.mpr ((hcol j₀).trans (hM.entry_le_one j₀ j₀))
  have hr' : 1 - δ < 1 := by linarith
  have hc (j : σ) : CauchySeq (fun n => (M ^ n) j₀ j) := by
    apply cauchySeq_of_le_geometric (1 - δ) 2 hr'
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    exact row_increment_bound hM j₀ hδ.le hcol n j₀ j
  choose π hπ using fun j => cauchySeq_tendsto_of_complete (hc j)
  have hlim (i j : σ) : Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (π j)) := by
    apply Frequency.tendsto_of_error (y := fun n => (M ^ n) j₀ j) _ (hπ j)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hdec : Tendsto (fun n : ℕ => 2 * (1 - δ) ^ n) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul 2
    filter_upwards [hdec.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact (row_difference_bound hM j₀ hδ.le hcol n i j₀ j).trans_lt hn
  have hnonneg (j : σ) : 0 ≤ π j :=
    ge_of_tendsto (hπ j) (Eventually.of_forall fun n => (hM.pow n).1 j₀ j)
  have hmass : ∑ j, π j = 1 := by
    have hs := tendsto_finsetSum univ (fun j _ => hπ j)
    have he : (fun n => ∑ j, (M ^ n) j₀ j) = fun _ : ℕ => (1 : ℝ) := by
      funext n
      exact (hM.pow n).2 j₀
    rw [he] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  have hstationary : π ᵥ* M = π := by
    ext j
    have hs := tendsto_finsetSum univ (fun k _ => (hπ k).mul_const (M k j))
    have ht := (hπ j).comp (tendsto_add_atTop_nat 1)
    have he : (fun n => ∑ k, (M ^ n) j₀ k * M k j) =
        fun n => (M ^ (n+1)) j₀ j := by
      funext n
      rw [pow_succ, Matrix.mul_apply]
    rw [he] at hs
    exact tendsto_nhds_unique hs ht
  exact ⟨π, hnonneg, hmass, hstationary, hlim⟩

end TaylorGalois.Automatic
